/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Iteration.Step

/-!
# The iteration on a bounded set: the limit

[CM], Section 3.1. An admissible pair on a bounded open set can be changed inside the set to an
exact pair.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma exists_seq {α : Type*} {P : ℕ → α → Prop} {Q : ℕ → α → α → Prop} {a : α}
    (h0 : P 0 a) (h : ∀ n a, P n a → ∃ b, P (n + 1) b ∧ Q n a b) :
    ∃ s : ℕ → α, s 0 = a ∧ (∀ n, P n (s n)) ∧ ∀ n, Q n (s n) (s (n + 1)) := by
  choose! g hg using h
  let s : ℕ → α := fun n ↦ Nat.rec a (fun n b ↦ g n b) n
  have hs : ∀ n, P n (s n) := fun n ↦ by
    induction n with
    | zero => exact h0
    | succ n ih => exact (hg n _ ih).1
  exact ⟨s, rfl, hs, fun n ↦ (hg n _ (hs n)).2⟩

lemma hasSum_hp : HasSum hp 2 := hasSum_geometric_two

lemma tsum_ofReal_hp : ∑' n, ENNReal.ofReal (hp n) = 2 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hp_pos n).le) hasSum_hp.summable,
    hasSum_hp.tsum_eq]
  simp

lemma tendsto_hp : Tendsto hp atTop (𝓝 0) := hasSum_hp.summable.tendsto_atTop_zero

lemma hp_add (n m : ℕ) : hp (n + m) = hp n * hp m := pow_add _ _ _

/-- The limit of a sequence of maps whose increments have the Lipschitz constants `a 2⁻ⁿ`. -/
private lemma exists_lim {G : Type*} [NormedAddCommGroup G] [CompleteSpace G] {f : ℕ → ℝ² → G}
    {a : ℝ} (ha : 0 ≤ a) (hf : ∀ n, LipschitzWith (a * hp n).toNNReal fun q ↦ f (n + 1) q - f n q)
    {p : ℝ²} (h0 : ∀ n, f n p = f 0 p) :
    ∃ g : ℝ² → G, (∀ n, LipschitzWith (2 * a * hp n).toNNReal fun q ↦ g q - f n q) ∧
      ∀ q, (∀ n, f n q = f 0 q) → g q = f 0 q := by
  have hb : ∀ n q q', ‖(f (n + 1) q - f n q) - (f (n + 1) q' - f n q')‖ ≤ a * dist q q' * hp n := by
    intro n q q'
    have h1 := (hf n).dist_le_mul q q'
    rw [Real.coe_toNNReal _ (mul_nonneg ha (hp_pos n).le), dist_eq_norm] at h1
    linarith
  have hs : ∀ q, Summable fun n ↦ f (n + 1) q - f n q := fun q ↦ by
    refine Summable.of_norm_bounded (hasSum_hp.summable.mul_left (a * dist q p)) fun n ↦ ?_
    have h1 := hb n q p
    rwa [h0 (n + 1), h0 n, sub_self, sub_zero] at h1
  have hg : ∀ n q, f 0 q + ∑' k, (f (k + 1) q - f k q) - f n q =
      ∑' k, (f (k + n + 1) q - f (k + n) q) := by
    intro n q
    rw [← (hs q).sum_add_tsum_nat_add n, Finset.sum_range_sub (fun k ↦ f k q)]
    abel
  refine ⟨fun q ↦ f 0 q + ∑' k, (f (k + 1) q - f k q), fun n ↦ ?_, fun q hq ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun q q' ↦ ?_
    simp only [hg]
    rw [Real.coe_toNNReal _ (by have := hp_pos n; positivity), dist_eq_norm,
      ← ((summable_nat_add_iff n).2 (hs q)).tsum_sub ((summable_nat_add_iff n).2 (hs q'))]
    refine tsum_of_norm_bounded (g := fun k ↦ a * dist q q' * hp n * hp k) ?_ fun k ↦ ?_
    · convert hasSum_hp.mul_left (a * dist q q' * hp n) using 1
      ring
    · refine (hb (k + n) q q').trans (le_of_eq ?_)
      rw [hp_add]
      ring
  · simp [hq]

/-- The result of the iteration on a bounded set. -/
structure IsCorrection (C Cρ M B : ℝ) (K₁ : ℝ≥0∞) (F₀ : ℝ² → ℝ) (V₀ : ℝ² → ℝ²) (R₀ : Region)
    (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (h : Fin 2 → Fin 2 → ℝ² → ℝ) : Prop where
  lip_F : LipschitzWith (4 * C * B).toNNReal fun q ↦ F q - F₀ q
  lip_V : LipschitzWith (4 * C * B * (M + 4 * C * B + B)).toNNReal fun q ↦ V q - V₀ q
  off : ∀ q ∉ R₀.Ω, F q = F₀ q ∧ V q = V₀ q ∧ ∀ i j, h i j q = 0
  exact : ∀ᵐ q, q ∈ R₀.Ω → ∀ i j, defect F V q i j = 0
  meas : ∀ i j, AEStronglyMeasurable (h i j)
  h_int : ∀ i j, ∫⁻ q, ‖h i j q‖ₑ ≤ K₁ * (2 * (R₀.P + volume R₀.Ω))
  h_weak : ∀ i j, HasWeakPartialDeriv j (h i j)
    (fun q ↦ fderiv ℝ (fun x ↦ F x - F₀ x) q (e i)) univ
  weak : ∀ σ : ℝ, 0 < σ → ENNReal.ofReal (σ ^ 2) *
    volume {q | q ∈ R₀.Ω ∧ σ < frob fun i j ↦ hess F₀ q i j + h i j q} ≤
      ENNReal.ofReal Cρ * (2 * R₀.P)

private lemma tendsto_clm_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℕ → ℝ² →L[ℝ] G} {T₀ : ℝ² →L[ℝ] G} (h : Tendsto T atTop (𝓝 T₀)) (d : ℝ²) :
    Tendsto (fun n ↦ T n d) atTop (𝓝 (T₀ d)) :=
  ((ContinuousLinearMap.apply ℝ G d).continuous.tendsto T₀).comp h

/-- The derivatives converge almost everywhere. -/
private lemma ae_tendsto_fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {f : ℕ → ℝ² → G} {g : ℝ² → G} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ n, ∃ K, LipschitzWith K (f n))
    (hg : ∀ n, LipschitzWith (a * hp n).toNNReal fun q ↦ g q - f n q) :
    ∀ᵐ q, DifferentiableAt ℝ g q ∧ (∀ n, DifferentiableAt ℝ (f n) q) ∧
      Tendsto (fun n ↦ fderiv ℝ (f n) q) atTop (𝓝 (fderiv ℝ g q)) := by
  have h1 : ∀ᵐ q, ∀ n, DifferentiableAt ℝ (f n) q := ae_all_iff.2 fun n ↦ by
    obtain ⟨K, hK⟩ := hf n
    exact hK.ae_differentiableAt
  have h2 : ∀ᵐ q, ∀ n, DifferentiableAt ℝ (fun q ↦ g q - f n q) q :=
    ae_all_iff.2 fun n ↦ (hg n).ae_differentiableAt
  filter_upwards [h1, h2] with q h1 h2
  have h3 : DifferentiableAt ℝ g q := by
    refine ((h2 0).add (h1 0)).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    simp
  refine ⟨h3, h1, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using tendsto_hp.const_mul a)
  have h4 := norm_fderiv_le_of_lipschitz ℝ (hg n) (x₀ := q)
  rw [fderiv_fun_sub h3 (h1 n), Real.coe_toNNReal _ (mul_nonneg ha (hp_pos n).le)] at h4
  rwa [norm_sub_rev]

theorem exists_correction {δ Cδ C α α' Cρ M B : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hα : α ≤ 1 / 2)
    (hα' : α' ≤ 1 / 2) (hM : 0 ≤ M) (hB : 0 ≤ B) (hstep : LocalStep δ Cδ C α α' Cρ)
    {F₀ : ℝ² → ℝ} {V₀ : ℝ² → ℝ²} {R₀ : Region} (hF₀ : LipschitzWith M.toNNReal F₀)
    (hV₀ : ∃ K, LipschitzWith K V₀) (hb : Bornology.IsBounded R₀.Ω)
    (hR₀ : Admissible δ Cδ F₀ V₀ R₀) (hβ : ∀ q, R₀.β q ≤ B) :
    ∃ F V h, IsCorrection C Cρ M B (ENNReal.ofReal Cρ + ENNReal.ofReal α + 2) F₀ V₀ R₀ F V h := by
  have hvol : volume R₀.Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hfin : R₀.P ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol
  set K₁ := ENNReal.ofReal Cρ + ENNReal.ofReal α + 2 with hK₁
  have hK₁' : K₁ ≠ ⊤ := by simp [hK₁]
  have hp0 : hp 0 = 1 := by simp [hp]
  -- the initial data
  let s₀ : St := ⟨F₀, V₀, fun _ _ _ ↦ 0, fun m ↦ if m = 0 then R₀ else Region.empty⟩
  have hR : ∀ g : Region → ℝ≥0∞, g Region.empty = 0 → ∑' m, g (s₀.R m) = g R₀ := by
    intro g hg
    rw [tsum_eq_single 0 fun m hm ↦ by simp [s₀, hm, hg]]
    simp [s₀]
  have hs₀ : Inv δ Cδ C M B F₀ V₀ R₀ 0 s₀ := by
    refine ⟨by simpa [hp0] using hF₀, hV₀, fun q _ ↦ ⟨rfl, rfl⟩, fun m ↦ ?_, fun m ↦ ?_,
      fun m ↦ ?_, fun m q ↦ ?_, fun m m' hm ↦ ?_, .of_forall fun q hq hq' ↦ ?_, ?_, ?_,
      fun m q hq i j ↦ by simp [s₀]⟩
    · by_cases hm : m = 0
      · simpa [s₀, hm] using hR₀
      · simpa [s₀, hm] using admissible_empty
    · by_cases hm : m = 0
      · simpa [s₀, hm] using hb
      · simp [s₀, hm, Region.empty]
    · by_cases hm : m = 0
      · simp [s₀, hm]
      · simp [s₀, hm, Region.empty]
    · by_cases hm : m = 0
      · simpa [s₀, hm, hp0] using hβ q
      · simpa [s₀, hm, Region.empty, hp0] using hB
    · by_cases h1 : m = 0
      · have h2 : m' ≠ 0 := fun h ↦ hm (h1.trans h.symm)
        simp [s₀, h2, Region.empty]
      · simp [s₀, h1, Region.empty]
    · exact absurd (by simpa [s₀] using hq) (hq' 0)
    · rw [hR Region.P (by simp [Region.P, Region.empty]), hp0]
      simp
    · rw [hR (fun R ↦ volume R.Ω) (by simp [Region.empty]), hp0]
      simp
  obtain ⟨s, hs0, hs, hr⟩ := exists_seq hs₀ fun n t ht ↦
    exists_next hC hα hα' hM hB hstep hfin hvol ht
  have hF0 : (s 0).F = F₀ := by rw [hs0]
  have hV0 : (s 0).V = V₀ := by rw [hs0]
  have hh0 : ∀ i j q, (s 0).h i j q = 0 := by simp [hs0, s₀]
  -- the limit pair
  obtain ⟨p, hp⟩ : ∃ p, p ∉ R₀.Ω := by
    by_contra h
    push Not at h
    exact (NormedSpace.unbounded_univ ℝ ℝ²) (by rwa [eq_univ_of_forall h] at hb)
  have hCB : 0 ≤ C * B := by positivity
  have hKV : 0 ≤ 2 * C * B * (M + 4 * C * B + B) := by positivity
  obtain ⟨F, hF, hFo⟩ := exists_lim (f := fun n ↦ (s n).F) (a := 2 * C * B) (by linarith)
    (fun n ↦ (hr n).lip_F) (p := p) fun n ↦ by
      rw [((hs n).off p hp).1, ((hs 0).off p hp).1]
  obtain ⟨V, hV, hVo⟩ := exists_lim (f := fun n ↦ (s n).V) (a := 2 * C * B * (M + 4 * C * B + B))
    hKV (fun n ↦ (hr n).lip_V) (p := p) fun n ↦ by
      rw [((hs n).off p hp).2, ((hs 0).off p hp).2]
  have hdF := ae_tendsto_fderiv (f := fun n ↦ (s n).F) (by linarith) (fun n ↦ ⟨_, (hs n).lip_F⟩) hF
  have hdV := ae_tendsto_fderiv (f := fun n ↦ (s n).V) (by linarith) (fun n ↦ (hs n).lip_V) hV
  let Δ : ℕ → Fin 2 → Fin 2 → ℝ² → ℝ := fun n i j q ↦ (s (n + 1)).h i j q - (s n).h i j q
  -- the sets are decreasing
  have hdec : ∀ q n, (∀ m, q ∉ ((s n).R m).Ω) → ∀ l, n ≤ l → ∀ m, q ∉ ((s l).R m).Ω := by
    intro q n hn l hl
    induction l, hl using Nat.le_induction with
    | base => exact hn
    | succ l _ ih =>
      intro m hm
      obtain ⟨m', hm'⟩ := (hr l).subset m
      exact ih m' (hm' hm)
  have hΔ : ∀ q n, (∀ m, q ∉ ((s n).R m).Ω) → ∀ l, n ≤ l → ∀ i j, Δ l i j q = 0 :=
    fun q n hn l hl ↦ (hr l).h_eq q (hdec q n hn l hl)
  have hsumΔ : ∀ q n, (∀ m, q ∉ ((s n).R m).Ω) → ∀ i j,
      HasSum (fun l ↦ Δ l i j q) ((s n).h i j q) := by
    intro q n hn i j
    have h1 : (s n).h i j q = ∑ l ∈ Finset.range n, Δ l i j q := by
      rw [Finset.sum_range_sub (fun l ↦ (s l).h i j q), hh0, sub_zero]
    rw [h1]
    exact hasSum_sum_of_ne_finset_zero fun l hl ↦ hΔ q n hn l (by simpa using hl) i j
  -- almost every point is outside of the sets, after some steps
  have hnull : ∀ᵐ q, ∃ n, ∀ m, q ∉ ((s n).R m).Ω := by
    rw [ae_iff]
    have h1 : ∀ n, volume {q | ¬∃ n, ∀ m, q ∉ ((s n).R m).Ω} ≤
        ENNReal.ofReal (Confinement.hp n) * volume R₀.Ω := by
      intro n
      refine (measure_mono fun q hq ↦ ?_).trans
        ((measure_iUnion_le fun m ↦ ((s n).R m).Ω).trans (hs n).sum_volume)
      simp only [mem_ofPred_eq, not_exists, not_forall, not_not] at hq
      exact mem_iUnion.2 (hq n)
    have h2 : Tendsto (fun n ↦ ENNReal.ofReal (Confinement.hp n) * volume R₀.Ω) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal tendsto_hp) (.inr hvol)
      simpa using this
    exact le_antisymm (ge_of_tendsto' h2 h1) zero_le
  have hmΔ : ∀ n i j, AEStronglyMeasurable (Δ n i j) := fun n ↦ (hr n).meas
  have hint : ∀ i j, ∑' n, ∫⁻ q, ‖Δ n i j q‖ₑ ≤ K₁ * (2 * (R₀.P + volume R₀.Ω)) := by
    intro i j
    refine (tsum_le_tsum fun n ↦ (hr n).h_int i j).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_ofReal_hp]
  have hint' : K₁ * (2 * (R₀.P + volume R₀.Ω)) ≠ ⊤ :=
    ENNReal.mul_ne_top hK₁' (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hfin, hvol⟩))
  refine ⟨F, V, fun i j q ↦ ∑' n, Δ n i j q, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := hF 0
    rw [hp0, hF0] at this
    convert this using 2
    ring
  · have := hV 0
    rw [hp0, hV0] at this
    convert this using 2
    ring
  · intro q hq
    have h1 : ∀ m, q ∉ ((s 0).R m).Ω := fun m hm ↦ hq ((hs 0).subset m hm)
    refine ⟨?_, ?_, fun i j ↦ ?_⟩
    · rw [hFo q fun n ↦ by rw [((hs n).off q hq).1, ((hs 0).off q hq).1], hF0]
    · rw [hVo q fun n ↦ by rw [((hs n).off q hq).2, ((hs 0).off q hq).2], hV0]
    · rw [(hsumΔ q 0 h1 i j).tsum_eq, hh0]
  · -- the limit is exact
    filter_upwards [hdF, hdV, ae_all_iff.2 fun n ↦ (hs n).exact] with q h1 h2 h3 hq i j
    have h4 : Tendsto (fun n ↦ defect (s n).F (s n).V q i j) atTop (𝓝 (defect F V q i j)) := by
      have a1 := tendsto_clm_apply h1.2.2
      have a2 : ∀ d (k : Fin 2), Tendsto (fun n ↦ fderiv ℝ (s n).V q d k) atTop
          (𝓝 (fderiv ℝ V q d k)) := fun d k ↦
        ((EuclideanSpace.proj k : ℝ² →L[ℝ] ℝ).continuous.tendsto _).comp
          (tendsto_clm_apply h2.2.2 d)
      exact (((a2 (e i) j).add (a2 (e j) i)).div_const 2).sub ((a1 (e i)).mul (a1 (e j)))
    refine tendsto_nhds_unique h4 (squeeze_zero_norm (a := fun n ↦
      (δ + 1) * (B * Confinement.hp n) ^ 2) (fun n ↦ ?_) ?_)
    · by_cases hc : ∃ m, q ∈ ((s n).R m).Ω
      · obtain ⟨m, hm⟩ := hc
        have b1 := (abs_le_frob _ i j).trans (((hs n).admissible m).defect_le q hm)
        have b2 := ((hs n).admissible m).β_pos q hm
        have b3 := pow_le_pow_left₀ b2.le ((hs n).β_le m q) 2
        have b4 : |if i = j then ((s n).R m).β q ^ 2 else 0| ≤ ((s n).R m).β q ^ 2 := by
          split_ifs <;> simp [sq_nonneg]
        have b5 := abs_add_le (defect (s n).F (s n).V q i j -
          if i = j then ((s n).R m).β q ^ 2 else 0) (if i = j then ((s n).R m).β q ^ 2 else 0)
        rw [sub_add_cancel] at b5
        rw [Real.norm_eq_abs]
        calc _ ≤ (δ + 1) * ((s n).R m).β q ^ 2 := by linarith
          _ ≤ _ := by gcongr
      · push Not at hc
        rw [h3 n hq hc i j, norm_zero]
        positivity
    · have := ((tendsto_hp.const_mul B).pow 2).const_mul (δ + 1)
      simpa using this
  · intro i j
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) q ↦ ∑ l ∈ Finset.range n, Δ l i j q) (fun n ↦ ?_) ?_
    · have := (Finset.range n).aestronglyMeasurable_sum (f := fun l ↦ Δ l i j)
        fun l _ ↦ hmΔ l i j
      convert this using 1
      ext q
      simp
    · filter_upwards [hnull] with q hq
      obtain ⟨n, hn⟩ := hq
      rw [(hsumΔ q n hn i j).tsum_eq]
      exact (hsumΔ q n hn i j).tendsto_sum_nat
  · intro i j
    refine le_trans ?_ (hint i j)
    rw [← lintegral_tsum fun n ↦ (hmΔ n i j).eNorm]
    exact lintegral_mono fun q ↦ eNorm_tsum_le_tsum_eNorm
  · intro i j
    refine hasWeakPartialDeriv_tsum (fun n ↦ (hr n).h_weak i j) (fun n ↦ hmΔ n i j)
      (fun n ↦ (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable)
      (fun r ↦ ne_top_of_le_ne_top hint'
        ((tsum_le_tsum fun n ↦ setLIntegral_le_lintegral _ _).trans (hint i j)))
      (fun r ↦ ?_) (.of_forall fun q ↦ rfl) ?_
    · have h1 : ∀ n, ∫⁻ x in Metric.closedBall 0 r,
          ‖fderiv ℝ (fun x ↦ (s (n + 1)).F x - (s n).F x) x (e i)‖ₑ ≤
          ENNReal.ofReal (2 * C * B) * ENNReal.ofReal (Confinement.hp n) *
            volume (Metric.closedBall (0 : ℝ²) r) := by
        intro n
        rw [← setLIntegral_const]
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_mul (by linarith), ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        have := norm_fderiv_le_of_lipschitz ℝ (hr n).lip_F (x₀ := x)
        rw [Real.coe_toNNReal _ (mul_nonneg (by linarith) (hp_pos n).le)] at this
        simpa [e] using this
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h1)
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, tsum_ofReal_hp]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
        measure_closedBall_lt_top.ne
    · filter_upwards [hdF] with q h1
      have h2 : ∀ n, fderiv ℝ (fun x ↦ (s (n + 1)).F x - (s n).F x) q (e i) =
          fderiv ℝ (s (n + 1)).F q (e i) - fderiv ℝ (s n).F q (e i) := fun n ↦ by
        rw [fderiv_fun_sub (h1.2.1 _) (h1.2.1 _)]
        rfl
      have h3 : Summable fun n ↦ fderiv ℝ (fun x ↦ (s (n + 1)).F x - (s n).F x) q (e i) := by
        refine Summable.of_norm_bounded (hasSum_hp.summable.mul_left (2 * C * B)) fun n ↦ ?_
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have := norm_fderiv_le_of_lipschitz ℝ (hr n).lip_F (x₀ := q)
        rw [Real.coe_toNNReal _ (mul_nonneg (by linarith) (hp_pos n).le)] at this
        simpa [e] using this
      refine tendsto_nhds_unique ?_ h3.hasSum.tendsto_sum_nat
      simp only [h2, Finset.sum_range_sub (fun n ↦ fderiv ℝ (s n).F q (e i))]
      have h4 : fderiv ℝ (fun x ↦ F x - F₀ x) q (e i) =
          fderiv ℝ F q (e i) - fderiv ℝ (s 0).F q (e i) := by
        rw [← hF0, fderiv_fun_sub h1.1 (h1.2.1 0)]
        rfl
      rw [h4]
      exact (tendsto_clm_apply h1.2.2 (e i)).sub_const _
  · -- the weak estimate
    intro σ hσ
    have h1 : {q | q ∈ R₀.Ω ∧ σ < frob fun i j ↦ hess F₀ q i j + ∑' n, Δ n i j q} ⊆
        {q | ¬∃ n, ∀ m, q ∉ ((s n).R m).Ω} ∪ ⋃ n, {q | (∃ m, q ∈ ((s n).R m).Ω) ∧
          (∀ m, q ∉ ((s (n + 1)).R m).Ω) ∧
          σ < frob fun i j ↦ hess F₀ q i j + (s (n + 1)).h i j q} := by
      classical
      rintro q ⟨hq, hqσ⟩
      by_cases hc : ∃ n, ∀ m, q ∉ ((s n).R m).Ω
      · right
        have h2 := Nat.find_spec hc
        have h3 := fun n ↦ Nat.find_min hc (m := n)
        obtain ⟨n, hn⟩ : ∃ n, Nat.find hc = n + 1 := by
          refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
          rw [h0, hs0] at h2
          exact h2 0 (by simpa [s₀] using hq)
        rw [hn] at h2 h3
        refine mem_iUnion.2 ⟨n, by simpa using h3 n n.lt_succ_self, h2, ?_⟩
        simpa only [(hsumΔ q (n + 1) h2 _ _).tsum_eq] using hqσ
      · exact Or.inl hc
    have h2 := ae_iff.1 hnull
    calc _ ≤ ENNReal.ofReal (σ ^ 2) * ∑' n, volume {q | (∃ m, q ∈ ((s n).R m).Ω) ∧
          (∀ m, q ∉ ((s (n + 1)).R m).Ω) ∧
          σ < frob fun i j ↦ hess F₀ q i j + (s (n + 1)).h i j q} := by
          gcongr
          refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
          rw [h2, zero_add]
          exact measure_iUnion_le _
      _ ≤ ∑' n, ENNReal.ofReal Cρ * (ENNReal.ofReal (Confinement.hp n) * R₀.P) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_le_tsum fun n ↦ (hr n).weak σ hσ
      _ = _ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_ofReal_hp]

end Confinement
