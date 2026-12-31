/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Germ

/-!
# From local estimates near the boundary to the interior

A pair which satisfies the local estimates in a neighborhood of the boundary, and has given values
on the boundary, is the input for `exists_core`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Extension of a Lipschitz function. -/
lemma exists_lip_ext {s : Set ℝ²} {f : ℝ² → ℝ} {K : ℝ≥0}
    (h : ∀ q ∈ s, ∀ q' ∈ s, |f q - f q'| ≤ K * ‖q - q'‖) :
    ∃ f' : ℝ² → ℝ, LipschitzWith K f' ∧ EqOn f f' s :=
  LipschitzOnWith.extend_real (LipschitzOnWith.of_dist_le_mul fun q hq q' hq' ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact h q hq q' hq')

section

variable {E : Type*} [NormedAddCommGroup E] {Ω : Set ℝ²}

/-- The estimate for one function. -/
lemma lip_near_boundary (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hc : (Ωᶜ).Nonempty) {σ K : ℝ}
    (hK : 0 ≤ K) {f fb : ℝ² → E} (hf : ∀ y ∈ Ω, bd Ω y < 2 * σ → Lp K f y)
    (ht : ∀ p ∈ frontier Ω, Tendsto f (𝓝[Ω] p) (𝓝 (fb p)))
    (hb : ∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω, ‖fb p - fb p'‖ ≤ K * ‖p - p'‖)
    {F : ℝ² → E} (hF : ∀ y ∈ Ω, F y = f y) (hF' : ∀ y ∈ frontier Ω, F y = fb y) :
    ∀ q ∈ {y ∈ Ω | bd Ω y < σ} ∪ frontier Ω, ∀ q' ∈ {y ∈ Ω | bd Ω y < σ} ∪ frontier Ω,
      ‖F q - F q'‖ ≤ 5 * K * ‖q - q'‖ := by
  have hpos : ∀ y ∈ Ω, 0 < bd Ω y := fun y hy ↦
    (hΩ.isClosed_compl.notMem_iff_infDist_pos hc).1 (by simpa using hy)
  -- the nearest point
  have proj : ∀ q ∈ Ω, bd Ω q < σ → ∃ p ∈ frontier Ω, ‖q - p‖ = bd Ω q ∧
      ‖f q - fb p‖ ≤ K * bd Ω q := fun q hq hqσ ↦ by
    obtain ⟨p, hp, hqp⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist hc q
    have h1 : ‖q - p‖ = bd Ω q := by rw [← dist_eq_norm, ← hqp, bd]
    have hpf : p ∈ frontier Ω := by
      rw [hΩ.frontier_eq]
      refine ⟨closure_mono (ball_bd_subset Ω q) ?_, hp⟩
      rw [closure_ball q (hpos q hq).ne', mem_closedBall, dist_comm, ← hqp, bd]
    refine ⟨p, hpf, h1, ?_⟩
    set l : ℝ → ℝ² := fun t ↦ p + t • (q - p) with hl
    have hlb : ∀ t ∈ Ioc (0 : ℝ) 1, l t ∈ Ω := fun t ht ↦ ball_bd_subset Ω q (by
      rw [mem_ball_iff_norm]
      have : l t - q = (1 - t) • (p - q) := by simp only [hl]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]), norm_sub_rev, h1]
      nlinarith [ht.1, hpos q hq])
    have hl0 : Tendsto l (𝓝[>] 0) (𝓝[Ω] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous l := by fun_prop
        have h2 := this.tendsto 0
        rw [show l 0 = p by simp [hl]] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using hlb t ht
    have hlim : Tendsto (fun t ↦ ‖f q - f (l t)‖) (𝓝[>] 0) (𝓝 ‖f q - fb p‖) :=
      (tendsto_const_nhds.sub ((ht p hpf).comp hl0)).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have h2 : ‖q - l t‖ ≤ bd Ω q := by
      have : q - l t = (1 - t) • (q - p) := by simp only [hl]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]), h1]
      nlinarith [ht.1, hpos q hq]
    have h4 : ‖f q - f (l t)‖ ≤ K * ‖q - l t‖ := by
      refine lp_segment fun z hz ↦ ?_
      have hzΩ := hconv.segment_subset (hlb t ht) hq hz
      refine hf z hzΩ ?_
      have h5 : ‖z - q‖ ≤ ‖l t - q‖ := mem_closedBall_iff_norm.1
        ((convex_closedBall q ‖l t - q‖).segment_subset (mem_closedBall_iff_norm.2 le_rfl)
          (mem_closedBall_self (norm_nonneg _)) hz)
      rw [norm_sub_rev (l t) q] at h5
      have := (abs_le.1 (bd_lip Ω z q)).2
      linarith
    exact h4.trans (by gcongr)
  have mixed : ∀ q ∈ Ω, bd Ω q < σ → ∀ p' ∈ frontier Ω, ‖f q - fb p'‖ ≤ 5 * K * ‖q - p'‖ :=
    fun q hq hqσ p' hp' ↦ by
      obtain ⟨p, hp, h1, h2⟩ := proj q hq hqσ
      have h3 : bd Ω q ≤ ‖q - p'‖ := by
        rw [← dist_eq_norm]
        refine infDist_le_dist_of_mem ?_
        rw [hΩ.frontier_eq] at hp'
        exact hp'.2
      have h4 : ‖p - p'‖ ≤ 2 * ‖q - p'‖ := by
        have : p - p' = (q - p') - (q - p) := by abel
        rw [this]
        exact (norm_sub_le _ _).trans (by linarith)
      have h5 : f q - fb p' = (f q - fb p) + (fb p - fb p') := by abel
      rw [h5]
      refine (norm_add_le _ _).trans ?_
      have h6 := hb p hp p' hp'
      have h7 := mul_le_mul_of_nonneg_left h3 hK
      have h8 := mul_le_mul_of_nonneg_left h4 hK
      have h9 : 0 ≤ K * ‖q - p'‖ := by positivity
      linarith
  rintro q (⟨hq, hqσ⟩ | hq) q' (⟨hq', hqσ'⟩ | hq')
  · rw [hF q hq, hF q' hq']
    rcases lt_or_ge ‖q - q'‖ σ with hn | hn
    · have h1 : ‖f q - f q'‖ ≤ K * ‖q - q'‖ := by
        refine lp_segment fun z hz ↦ hf z (hconv.segment_subset hq' hq hz) ?_
        have h5 : ‖z - q‖ ≤ ‖q' - q‖ := mem_closedBall_iff_norm.1
          ((convex_closedBall q ‖q' - q‖).segment_subset (mem_closedBall_iff_norm.2 le_rfl)
            (mem_closedBall_self (norm_nonneg _)) hz)
        rw [norm_sub_rev q' q] at h5
        have := (abs_le.1 (bd_lip Ω z q)).2
        linarith
      have : 0 ≤ K * ‖q - q'‖ := by positivity
      linarith
    · obtain ⟨p, hp, h1, h2⟩ := proj q hq hqσ
      obtain ⟨p', hp', h1', h2'⟩ := proj q' hq' hqσ'
      have h4 : ‖p - p'‖ ≤ ‖q - q'‖ + bd Ω q + bd Ω q' := by
        have : p - p' = ((q - q') - (q - p)) + (q' - p') := by abel
        rw [this, ← h1, ← h1']
        exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      have h5 : f q - f q' = ((f q - fb p) + (fb p - fb p')) - (f q' - fb p') := by abel
      rw [h5]
      refine (norm_sub_le _ _).trans ?_
      have h6 := norm_add_le (f q - fb p) (fb p - fb p')
      have h7 := hb p hp p' hp'
      have h8 : ‖p - p'‖ ≤ 3 * ‖q - q'‖ := by linarith
      have h9 := mul_le_mul_of_nonneg_left h8 hK
      have h10 : K * bd Ω q ≤ K * ‖q - q'‖ := by gcongr; linarith
      have h11 : K * bd Ω q' ≤ K * ‖q - q'‖ := by gcongr; linarith
      linarith
  · rw [hF q hq, hF' q' hq']
    exact mixed q hq hqσ q' hq'
  · rw [hF' q hq, hF q' hq', norm_sub_rev, norm_sub_rev q]
    exact mixed q' hq' hqσ' q hq
  · rw [hF' q hq, hF' q' hq']
    refine (hb q hq q' hq').trans ?_
    have : 0 ≤ K * ‖q - q'‖ := by positivity
    linarith

/-- **From local estimates to the interior.** -/
theorem exists_fill {c C D m₀ σ A K : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hm₀ : 0 < m₀) (hσ : 0 < σ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 < K) :
    ∃ (s : ℝ) (K' : ℝ≥0) (A' c' C' : ℝ), 0 < s ∧ s ≤ σ / 2 ∧ 0 < c' ∧
    ∀ (G Gb : ℝ² → ℝ) (V Vb : ℝ² → ℝ²) (h : ℝ² → ℝ) (Ω : Set ℝ²), IsOpen Ω → Convex ℝ Ω →
      (∀ q ∈ closure Ω, ∀ q' ∈ closure Ω, ‖q - q'‖ ≤ D) → (∀ y ∈ Ω, bd Ω y ≤ h y ∧ h y ≤ D) →
      (∀ y ∈ Ω, bd Ω y < 2 * σ → Germ c C K A (h y) G V y) →
      (∀ p ∈ frontier Ω, Tendsto G (𝓝[Ω] p) (𝓝 (Gb p)) ∧ Tendsto V (𝓝[Ω] p) (𝓝 (Vb p))) →
      (∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω, |Gb p - Gb p'| ≤ K * ‖p - p'‖ ∧
        ‖Vb p - Vb p'‖ ≤ K * ‖p - p'‖) →
      (∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω, σ / 8 ≤ ‖p - p'‖ → m₀ ≤ Gam Gb (comps Vb) p p') →
      ∃ (G' : ℝ² → ℝ) (V' : ℝ² → ℝ²), LipschitzWith K' G' ∧ LipschitzWith K' V' ∧
        (∀ p ∈ frontier Ω, G' p = Gb p ∧ V' p = Vb p) ∧
        (∀ y ∈ Ω, bd Ω y ≤ s → G' y = G y ∧ V' y = V y) ∧
        (∀ y ∈ Ω, DifferentiableAt ℝ G' y) ∧
        (∀ q q', segment ℝ q q' ⊆ Ω → ‖fderiv ℝ G' q - fderiv ℝ G' q'‖ ≤ A' * ‖q - q'‖) ∧
        ∀ᵐ y, y ∈ Ω → ∀ d : ℝ², c' * h y ^ 2 * ‖d‖ ^ 2 ≤ qs G' (comps V') y d ∧
          qs G' (comps V') y d ≤ C' * h y ^ 2 * ‖d‖ ^ 2 := by
  set K₀ : ℝ≥0 := ⟨10 * K, by positivity⟩ with hK₀
  set K₁ : ℝ≥0 := 2 * K₀ with hK₁
  obtain ⟨s, K', A', c', C', hs, hsσ, hc', hcore⟩ :=
    exists_core (K := K₁) hc hD hm₀ hσ hA hC
  refine ⟨min s (σ / 2), K', A', c', C', by positivity, min_le_right _ _, hc',
    fun G Gb V Vb h Ω hΩ hconv hdiam hh hgerm htr hlip hch ↦ ?_⟩
  classical
  have hcne : (Ωᶜ).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hn
    have h1 := hdiam ((|D| + 1) • e 0) (subset_closure (hn ▸ mem_univ _)) 0
      (subset_closure (hn ▸ mem_univ _))
    have h2 : ‖(e 0 : ℝ²)‖ = 1 := by simp [e]
    rw [sub_zero, norm_smul, h2, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
    linarith [le_abs_self D]
  have hfr : ∀ p ∈ frontier Ω, p ∉ Ω := fun p hp ↦ by rw [hΩ.frontier_eq] at hp; exact hp.2
  set FG : ℝ² → ℝ := fun y ↦ if y ∈ Ω then G y else Gb y with hFG
  set FV : ℝ² → ℝ² := fun y ↦ if y ∈ Ω then V y else Vb y with hFV
  have lG :=
    lip_near_boundary hΩ hconv hcne (K := 2 * K) (by positivity) (f := G) (fb := Gb) (F := FG)
      (fun y hy hb ↦ ((hgerm y hy hb).jet.lp hK).mono (by linarith)) (fun p hp ↦ (htr p hp).1)
      (fun p hp p' hp' ↦ ((hlip p hp p' hp').1).trans (by gcongr; linarith))
      (fun y hy ↦ ite_eq_left hy) (fun y hy ↦ ite_eq_right (hfr y hy))
  have lV := lip_near_boundary hΩ hconv hcne (K := 2 * K) (by positivity) (f := V) (fb := Vb)
    (F := FV) (fun y hy hb ↦ (hgerm y hy hb).lV.mono (by linarith)) (fun p hp ↦ (htr p hp).2)
    (fun p hp p' hp' ↦ ((hlip p hp p' hp').2).trans (by gcongr; linarith))
    (fun y hy ↦ ite_eq_left hy) (fun y hy ↦ ite_eq_right (hfr y hy))
  set T := {y ∈ Ω | bd Ω y < σ} ∪ frontier Ω with hT
  have hcoe : ((K₀ : ℝ≥0) : ℝ) = 5 * (2 * K) := by change 10 * K = _; ring
  obtain ⟨G₁, hG₁, hGe⟩ := exists_lip_ext (s := T) (f := FG) (K := K₀) (by rw [hcoe]; exact lG)
  have hcomp : ∀ j, ∃ f' : ℝ² → ℝ, LipschitzWith K₀ f' ∧ EqOn (fun q ↦ FV q j) f' T := fun j ↦ by
    refine exists_lip_ext fun q hq q' hq' ↦ ?_
    rw [hcoe]
    refine le_trans ?_ (lV q hq q' hq')
    simpa using PiLp.norm_apply_le (FV q - FV q') j
  choose v hv hve using hcomp
  set V₁ : ℝ² → ℝ² := fun q ↦ !₂[v 0 q, v 1 q] with hV₁
  have hVT : ∀ q ∈ T, V₁ q = FV q := fun q hq ↦ by
    ext j
    fin_cases j
    exacts [(hve 0 hq).symm, (hve 1 hq).symm]
  have hTin : ∀ y ∈ Ω, bd Ω y < σ → G₁ y = G y ∧ V₁ y = V y := fun y hy hb ↦ by
    have hyT : y ∈ T := .inl ⟨hy, hb⟩
    rw [hVT y hyT, ← hGe hyT]
    exact ⟨ite_eq_left hy, ite_eq_left hy⟩
  have hTb : ∀ p ∈ frontier Ω, G₁ p = Gb p ∧ V₁ p = Vb p := fun p hp ↦ by
    have hpT : p ∈ T := .inr hp
    rw [hVT p hpT, ← hGe hpT]
    exact ⟨ite_eq_right (hfr p hp), ite_eq_right (hfr p hp)⟩
  have hopen : ∀ y ∈ Ω, bd Ω y < σ → ∀ᶠ z in 𝓝 y, z ∈ Ω ∧ bd Ω z < σ :=
    fun y hy hb ↦ Filter.Eventually.and (hΩ.mem_nhds hy)
      ((continuous_bd Ω).continuousAt.eventually_lt continuousAt_const hb)
  have germ₁ : ∀ y ∈ Ω, bd Ω y < σ → Germ c C K A (h y) G₁ V₁ y := fun y hy hb ↦
    (hgerm y hy (by linarith)).congr
      ((hopen y hy hb).mono fun z hz ↦ (hTin z hz.1 hz.2).1)
      ((hopen y hy hb).mono fun z hz ↦ (hTin z hz.1 hz.2).2)
  have hle : (K₀ : ℝ) ≤ K₁ := by rw [hK₁]; push_cast; linarith [K₀.2]
  have lV₁ : LipschitzWith K₁ V₁ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (vec_norm_le _).trans ?_
    have h0 : |(V₁ x - V₁ y) 0| ≤ K₀ * ‖x - y‖ := by simpa [hV₁] using lip_abs (hv 0) x y
    have h1 : |(V₁ x - V₁ y) 1| ≤ K₀ * ‖x - y‖ := by simpa [hV₁] using lip_abs (hv 1) x y
    rw [hK₁]
    push_cast
    linarith
  obtain ⟨G', V', hG', hV', heq, hd', hh', hdef⟩ := hcore G₁ V₁ h Ω
    { isOpen := hΩ
      convex := hconv
      diam := hdiam
      lip_G := hG₁.weaken (NNReal.coe_le_coe.1 hle)
      lip_V := lV₁
      le_h := fun y hy ↦ (hh y hy).1
      h_le := fun y hy ↦ (hh y hy).2
      diff := fun y hy hb ↦ (germ₁ y hy hb).jet.diff
      hess := fun q q' hqq ↦ lp_segment fun z hz ↦ by
        rw [segment_symm] at hz
        exact (germ₁ z (hqq hz).1 (hqq hz).2).jet.d2
      defect := by
        filter_upwards [lV₁.ae_differentiableAt] with y hy hyΩ hb
        exact (germ₁ y hyΩ hb).df hy
      chord := fun p hp p' hp' hpp ↦ by
        have := hch p hp p' hp' hpp
        simpa only [Gam, comps, (hTb p hp).1, (hTb p hp).2, (hTb p' hp').1, (hTb p' hp').2]
          using this }
  refine ⟨G', V', hG', hV', fun p hp ↦ ?_, fun y hy hb ↦ ?_, hd', hh', hdef⟩
  · have h1 := heq p (by rw [bd_of_notMem (hfr p hp)]; exact hs.le)
    rw [h1.1, h1.2]
    exact hTb p hp
  · have h1 := heq y (hb.trans (min_le_left _ _))
    rw [h1.1, h1.2]
    exact hTin y hy (by linarith [hb.trans (min_le_right _ _)])

end

end Confinement
