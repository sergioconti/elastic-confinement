/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Collar
import Confinement.Filling.Blend

/-!
# Filling the interior

[CM], proof of Lemma 5.1, "Extension". A pair which is given in a neighborhood of the boundary of a
convex set, and has strictly short chords, extends to the interior. This uses Kirszbraun's theorem.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section

variable {c C D m₀ σ A : ℝ} {K : ℝ≥0} {G : ℝ² → ℝ} {V : ℝ² → ℝ²} {h : ℝ² → ℝ} {Ω : Set ℝ²}

/-- On each level set of the distance there are points close to a given one. -/
lemma Collar.exists_level (H : Collar c C D m₀ σ A K G V h Ω) {s : ℝ} (hs : 0 < s) {q : ℝ²}
    (hq : s ≤ bd Ω q) : ∃ p, bd Ω p = s ∧ ‖q - p‖ ≤ D := by
  have hq0 := hs.trans_le hq
  obtain ⟨P, hP, hqP⟩ := H.exists_proj hq0
  have hqΩ := mem_of_bd_pos hq0
  have hP0 : bd Ω P = 0 := bd_of_notMem (by rw [H.isOpen.frontier_eq] at hP; exact hP.2)
  have hc : ContinuousOn (fun t : ℝ ↦ bd Ω (P + t • (q - P))) (Icc 0 1) :=
    ((continuous_bd Ω).comp (by fun_prop)).continuousOn
  have h1 := intermediate_value_Icc zero_le_one hc
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, hP0] at h1
  obtain ⟨t, ht, hts⟩ := h1 ⟨hs.le, hq⟩
  refine ⟨_, hts, ?_⟩
  have h2 : q - (P + t • (q - P)) = (1 - t) • (q - P) := by module
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
  have h3 := (H.le_h q hqΩ).trans (H.h_le q hqΩ)
  have h4 : (1 - t) * ‖q - P‖ ≤ 1 * ‖q - P‖ := by
    gcongr
    linarith [ht.1]
  linarith

/-- **Filling the interior.** All constants depend only on those in the assumptions. -/
theorem exists_core (hc : 0 < c) (hD : 0 < D) (hm₀ : 0 < m₀) (hσ : 0 < σ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) : ∃ (s : ℝ) (K' : ℝ≥0) (A' c' C' : ℝ), 0 < s ∧ s ≤ σ ∧ 0 < c' ∧
    ∀ (G : ℝ² → ℝ) (V : ℝ² → ℝ²) (h : ℝ² → ℝ) (Ω : Set ℝ²), Collar c C D m₀ σ A K G V h Ω →
      ∃ (G' : ℝ² → ℝ) (V' : ℝ² → ℝ²), LipschitzWith K' G' ∧ LipschitzWith K' V' ∧
        (∀ y, bd Ω y ≤ s → G' y = G y ∧ V' y = V y) ∧
        (∀ y ∈ Ω, DifferentiableAt ℝ G' y) ∧
        (∀ q q', segment ℝ q q' ⊆ Ω → ‖fderiv ℝ G' q - fderiv ℝ G' q'‖ ≤ A' * ‖q - q'‖) ∧
        ∀ᵐ y, y ∈ Ω → ∀ d : ℝ², c' * h y ^ 2 * ‖d‖ ^ 2 ≤ qs G' (comps V') y d ∧
          qs G' (comps V') y d ≤ C' * h y ^ 2 * ‖d‖ ^ 2 := by
  obtain ⟨Cη, hCη, hcut⟩ := exists_cutoff
  obtain ⟨Ch, hCh, hhess⟩ := exists_conv_hess
  have hK0 : (0 : ℝ) ≤ K := K.2
  -- the width of the transition region
  set Q₀ := 24 * (K * (1 + K) * D) + 1 with hQ₀
  have hQ₀0 : 0 < Q₀ := by positivity
  set s := min (σ / 48) (m₀ / Q₀) with hs
  have hs0 : 0 < s := by positivity
  have hsσ : 48 * s ≤ σ := by
    have := min_le_left (σ / 48) (m₀ / Q₀)
    linarith
  have hsm : 24 * (K * (1 + K) * D) * s ≤ m₀ := by
    have h1 : s ≤ m₀ / Q₀ := min_le_right _ _
    rw [le_div_iff₀ hQ₀0] at h1
    nlinarith
  set c₁ := min (c * (s / 2) ^ 2) (m₀ / (2 * D ^ 2)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨c₂, K₂, hc₂, hext⟩ := exists_extend hc₁0 hK0
  have hK₂0 : (0 : ℝ) ≤ K₂ := K₂.2
  set N := Cη / s with hN
  have hN0 : 0 ≤ N := by positivity
  set K₁ : ℝ := K + K₂ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set m := min (c * s ^ 2) c₂ with hm
  have hm0 : 0 < m := by positivity
  -- the scale of the mollification
  set Q := (1 + K₂) * (1 + N) with hQ
  have hQ0 : 0 < Q := by positivity
  set w := min 1 (m / (2 * (3 + 2 * K₁))) with hw
  have hw0 : 0 < w := by positivity
  set ε := min (s / 8) (w / Q) with hε
  have hε0 : 0 < ε := by positivity
  have hεs : ε ≤ s / 8 := min_le_left _ _
  have hεN : K₂ * ε * N ≤ w := by
    have h1 : ε ≤ w / Q := min_le_right _ _
    rw [le_div_iff₀ hQ0] at h1
    have h2 : ε * (K₂ * N) ≤ ε * Q := by
      gcongr
      rw [hQ]
      nlinarith [mul_nonneg hK₂0 hN0]
    linarith
  have hε1 : K₂ * ε * N ≤ 1 := hεN.trans (min_le_left _ _)
  have hε2 : K₂ * ε * N * (3 + 2 * K₁) ≤ m / 2 := by
    have h1 : w ≤ m / (2 * (3 + 2 * K₁)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : K₂ * ε * N * (3 + 2 * K₁) ≤ w * (3 + 2 * K₁) := by gcongr
    linarith
  set K' := 3 * K₁ + N * (K₂ * ε + 2 * K₁ * D) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set A₁ := Ch * K₂ / ε with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  refine ⟨s, ⟨2 * K', by positivity⟩,
    2 * A + A₁ + 4 * N * K₁ + K₂ * ε * (Cη / s ^ 2) + 32 * K' / s,
    min c (m / (2 * D ^ 2)), max C (4 * K' / s ^ 2), hs0,
    by linarith, by positivity, fun G V h Ω H ↦ ?_⟩
  obtain ⟨η, hη, h01, hη0, hη1, hηd, hηd2⟩ := hcut (bd Ω) s hs0 (bd_lip Ω)
  -- the extension
  obtain ⟨G₂, V₂, hG₂, hV₂, heq, hΓ⟩ := hext {q | s ≤ bd Ω q ∧ bd Ω q ≤ 3 * s} G V
    (fun q _ q' _ ↦ by
      have := H.lip_V.dist_le_mul q q'
      rwa [dist_eq_norm, dist_eq_norm] at this)
    fun q hq q' hq' ↦ H.chords hc hD hs0 hsσ hsm hm₀ hq hq'
  have join : ∀ {g g₂ : ℝ² → ℝ}, LipschitzWith K g → LipschitzWith K₂ g₂ →
      (∀ q, s ≤ bd Ω q ∧ bd Ω q ≤ 3 * s → g₂ q = g q) →
      Join s N (Cη / s ^ 2) D K₁ (K₂ * ε) (bd Ω) η g (conv g₂ (kε ε)) :=
    fun {g g₂} hg hg₂ he ↦
    { s_pos := hs0
      N_nonneg := hN0
      N₂_nonneg := by positivity
      D_nonneg := hD.le
      K_nonneg := hK₁0
      u_nonneg := by positivity
      b_lip := bd_lip Ω
      smooth := hη
      mem01 := h01
      zero := hη0
      one := hη1
      d1 := hηd
      d2 := hηd2
      proj := fun q hq ↦ H.exists_level hs0 hq
      lip_g := fun x y ↦ (lip_abs hg x y).trans (by gcongr; linarith)
      lip_f := fun x y ↦ (lip_abs (lip_conv hg₂ hε0) x y).trans (by gcongr; linarith)
      close := fun y h1 h2 ↦ by
        rw [← he y ⟨h1, h2⟩]
        exact abs_conv_sub_le hg₂ hε0 y }
  have JG := join H.lip_G hG₂ fun q hq ↦ (heq q hq).1
  have JV : ∀ j, Join s N (Cη / s ^ 2) D K₁ (K₂ * ε) (bd Ω) η (comps V j)
      (conv (comps V₂ j) (kε ε)) := fun j ↦
    join (lip_comps H.lip_V j) (lip_comps hV₂ j) fun q hq ↦ by simp [comps, (heq q hq).2]
  have hsmooth : ∀ {g₂ : ℝ² → ℝ}, LipschitzWith K₂ g₂ → Differentiable ℝ (conv g₂ (kε ε)) :=
    fun hg₂ ↦ (contDiff_conv (locInt_of_lip hg₂) (kε_smooth ε) (kε_compact hε0)).differentiable
      (by simp)
  set G' := bl η G (conv G₂ (kε ε)) with hG'
  set Z' : Fin 2 → ℝ² → ℝ := fun j ↦ bl η (comps V j) (conv (comps V₂ j) (kε ε)) with hZ'
  set V' : ℝ² → ℝ² := fun y ↦ !₂[Z' 0 y, Z' 1 y] with hV'
  have hcV : comps V' = Z' := by
    funext j y
    fin_cases j <;> simp [comps, hV']
  have hZlip : ∀ j, LipschitzWith ⟨2 * K', by positivity⟩ (Z' j) := fun j ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      refine ((JV j).lip x y).trans ?_
      change K' * ‖x - y‖ ≤ 2 * K' * ‖x - y‖
      gcongr
      linarith
  obtain ⟨hdiff, hhe⟩ := JG.hess hA hA₁0 (hsmooth hG₂) (hhess G₂ K₂ ε hG₂ hε0) (Ω := Ω)
    (fun y hy hy3 ↦ H.diff y hy (by linarith))
    fun q q' hqq ↦ H.hess q q' (hqq.trans fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩)
  refine ⟨G', V', ?_, ?_, fun y hy ↦ ?_, hdiff, hhe, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    refine (JG.lip x y).trans ?_
    change K' * ‖x - y‖ ≤ 2 * K' * ‖x - y‖
    gcongr
    linarith
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (vec_norm_le _).trans ?_
    have h0 : |(V' x - V' y) 0| ≤ K' * ‖x - y‖ := by simpa [hV'] using (JV 0).lip x y
    have h1 : |(V' x - V' y) 1| ≤ K' * ‖x - y‖ := by simpa [hV'] using (JV 1).lip x y
    change _ ≤ 2 * K' * ‖x - y‖
    linarith
  · have hy' : bd Ω y ≤ 17 / 8 * s := by linarith
    refine ⟨JG.eq_g hy', ?_⟩
    ext j
    exact (congrFun (congrFun hcV j) y).trans ((JV j).eq_g hy')
  -- the defect
  rw [hcV]
  have hr : ∀ {g : ℝ² → ℝ} {L : ℝ≥0}, LipschitzWith L g → ∀ᵐ y, DifferentiableAt ℝ g y :=
    fun hg ↦ hg.ae_differentiableAt
  have hcore : ∀ᵐ y, ∀ d : ℝ², c₂ * ‖d‖ ^ 2 ≤ qs G₂ (comps V₂) y d := by
    filter_upwards [hr hG₂, hr (lip_comps hV₂ 0), hr (lip_comps hV₂ 1)] with y h1 h2 h3 d
    refine qs_ge_of_gam h1 (fun j ↦ ?_) (fun q ↦ hΓ q y) d
    fin_cases j
    exacts [h2, h3]
  filter_upwards [H.defect, hr H.lip_G, hr (lip_comps H.lip_V 0), hr (lip_comps H.lip_V 1)] with
    y hy hyG hyV0 hyV1 hyΩ d
  have hh1 := H.le_h y hyΩ
  have hh2 := H.h_le y hyΩ
  have hd0 : 0 ≤ ‖d‖ ^ 2 := sq_nonneg _
  rcases lt_or_ge (bd Ω y) (17 / 8 * s) with hb | hb
  · have e : qs G' Z' y d = qs G (comps V) y d := by
      rw [qs, qs, (JG.ev_g hb).fderiv_eq, ((JV 0).ev_g hb).fderiv_eq, ((JV 1).ev_g hb).fderiv_eq]
    obtain ⟨h1, h2⟩ := hy hyΩ (by linarith) d
    rw [e]
    exact ⟨le_trans (by gcongr; exact min_le_left _ _) h1,
      h2.trans (by gcongr; exact le_max_left _ _)⟩
  have hhs : s ≤ h y := by linarith
  have hh0 : 0 < h y := hs0.trans_le hhs
  have hF : m * ‖d‖ ^ 2 ≤ qs (conv G₂ (kε ε)) (fun j ↦ conv (comps V₂ j) (kε ε)) y d := by
    refine qs_conv_ge hG₂ (lip_comps hV₂) hε0 (hcore.mono fun z hz _ ↦ ?_)
    refine le_trans ?_ (hz d)
    gcongr
    exact min_le_right _ _
  have hlow : m / 2 * ‖d‖ ^ 2 ≤ qs G' Z' y d := by
    rcases le_or_gt (bd Ω y) (21 / 8 * s) with hb' | hb'
    · have h1 := (hy hyΩ (by linarith) d).1
      have h2 : m * ‖d‖ ^ 2 ≤ qs G (comps V) y d := by
        refine le_trans ?_ h1
        gcongr
        exact (min_le_left _ _).trans (by gcongr)
      have dn : ∀ {g : ℝ² → ℝ} {L : ℝ≥0}, LipschitzWith L g → (L : ℝ) ≤ K₁ →
          ‖fderiv ℝ g y‖ ≤ K₁ := fun hg hL ↦ (norm_fderiv_le_of_lipschitz ℝ hg).trans hL
      have h3 := qs_bl_ge (hη.differentiable (by simp) y) (h01 y) hyG (hsmooth hG₂ y)
        (Z := comps V) (W := fun j ↦ conv (comps V₂ j) (kε ε))
        (fun j ↦ by fin_cases j; exacts [hyV0, hyV1]) (fun j ↦ hsmooth (lip_comps hV₂ j) y)
        hK₁0 hN0 JG.u_nonneg hε1 (dn H.lip_G (by linarith)) (dn (lip_conv hG₂ hε0) (by linarith))
        (hηd y) (JG.close y (by linarith) (by linarith))
        (fun j ↦ (JV j).close y (by linarith) (by linarith)) h2 hF
      refine le_trans ?_ h3
      gcongr
      linarith
    · have e : qs G' Z' y d = qs (conv G₂ (kε ε)) (fun j ↦ conv (comps V₂ j) (kε ε)) y d := by
        rw [qs, qs, (JG.ev_f hb').fderiv_eq, ((JV 0).ev_f hb').fderiv_eq,
          ((JV 1).ev_f hb').fderiv_eq]
      rw [e]
      refine le_trans ?_ hF
      gcongr
      linarith
  constructor
  · refine le_trans ?_ hlow
    calc _ ≤ m / (2 * D ^ 2) * D ^ 2 * ‖d‖ ^ 2 := by
          gcongr
          exact min_le_right _ _
      _ = _ := by field_simp
  · refine (qs_le_of_lip hZlip y d).trans ?_
    change 2 * (2 * K') * ‖d‖ ^ 2 ≤ _
    calc _ = 4 * K' / s ^ 2 * s ^ 2 * ‖d‖ ^ 2 := by field_simp; ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _

end

end Confinement
