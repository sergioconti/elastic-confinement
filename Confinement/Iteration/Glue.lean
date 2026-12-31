/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Propositions

/-!
# Gluing countably many corrections

Tools for [CM], Section 3.1: sums of Lipschitz functions which vanish outside disjoint sets, their
derivatives, and countable sums of weak derivatives.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The derivative of a Lipschitz map vanishes almost everywhere on a set where the map vanishes. -/
theorem ae_fderiv_eq_zero_vec {f : ℝ² → ℝ²} {K : ℝ≥0} (hf : LipschitzWith K f) {s : Set ℝ²}
    (hs : MeasurableSet s) (h0 : ∀ x ∈ s, f x = 0) : ∀ᵐ x, x ∈ s → fderiv ℝ f x = 0 := by
  have hd := hf.ae_differentiableAt (μ := (volume : Measure ℝ²))
  set s' := s ∩ {x | DifferentiableAt ℝ f x}
  have hs' : MeasurableSet s' := hs.inter (measurableSet_of_differentiableAt ℝ f)
  have h1 : ApproximatesLinearOn f (0 : ℝ² →L[ℝ] ℝ²) s' 0 := fun x hx y hy ↦ by
    simp [h0 x hx.1, h0 y hy.1]
  have h2 := h1.norm_fderiv_sub_le volume hs' (fderiv ℝ f)
    fun x hx ↦ hx.2.hasFDerivAt.hasFDerivWithinAt
  rw [ae_restrict_iff' hs'] at h2
  filter_upwards [hd, h2] with x hx h3 hxs
  simpa using h3 ⟨hxs, hx⟩

theorem ae_fderiv_eq_zero {f : ℝ² → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {s : Set ℝ²}
    (hs : MeasurableSet s) (h0 : ∀ x ∈ s, f x = 0) : ∀ᵐ x, x ∈ s → fderiv ℝ f x = 0 := by
  have h1 : LipschitzWith K fun x ↦ f x • (e 0 : ℝ²) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
    simpa [e] using hf.dist_le_mul x y
  filter_upwards [ae_fderiv_eq_zero_vec h1 hs fun x hx ↦ by simp [h0 x hx],
    hf.ae_differentiableAt (μ := (volume : Measure ℝ²))] with x h2 hx hxs
  have h3 := h2 hxs
  rw [(hx.hasFDerivAt.smul_const (e 0 : ℝ²)).fderiv] at h3
  ext d
  have h4 := congrArg (fun T : ℝ² →L[ℝ] ℝ² ↦ T d 0) h3
  simpa [e] using h4

section Glue

variable {ι G : Type*} [NormedAddCommGroup G] {U : ι → Set ℝ²} {Φ : ι → ℝ² → G}

lemma glue_eq (hU : Pairwise fun i j ↦ Disjoint (U i) (U j)) (h0 : ∀ i, ∀ q ∉ U i, Φ i q = 0)
    {i : ι} {q : ℝ²} (hq : q ∈ U i) : ∑' j, Φ j q = Φ i q :=
  tsum_eq_single i fun j hj ↦ h0 j q fun hqj ↦ (hU hj).le_bot ⟨hqj, hq⟩

lemma glue_zero (h0 : ∀ i, ∀ q ∉ U i, Φ i q = 0) {q : ℝ²} (hq : ∀ i, q ∉ U i) :
    ∑' j, Φ j q = 0 := by
  simp [fun j ↦ h0 j q (hq j)]

/-- The sum is Lipschitz, with twice the constant. -/
lemma lipschitz_glue (hU : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (h0 : ∀ i, ∀ q ∉ U i, Φ i q = 0) {K : ℝ≥0} (hK : ∀ i, LipschitzWith K (Φ i)) :
    LipschitzWith (2 * K) fun q ↦ ∑' j, Φ j q := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hd : 0 ≤ (K : ℝ) * dist x y := by positivity
  push_cast
  have key : ∀ i, dist (Φ i x) (Φ i y) ≤ K * dist x y := fun i ↦ (hK i).dist_le_mul x y
  by_cases hx : ∃ i, x ∈ U i <;> by_cases hy : ∃ j, y ∈ U j
  · obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    rw [glue_eq hU h0 hi, glue_eq hU h0 hj]
    by_cases hij : i = j
    · subst hij
      linarith [key i]
    · have h1 := key i
      have h2 := key j
      rw [h0 i y fun h ↦ (hU hij).le_bot ⟨h, hj⟩] at h1
      rw [h0 j x fun h ↦ (hU hij).le_bot ⟨hi, h⟩] at h2
      linarith [dist_triangle (Φ i x) 0 (Φ j y)]
  · obtain ⟨i, hi⟩ := hx
    push Not at hy
    rw [glue_eq hU h0 hi, glue_zero h0 hy, ← h0 i y (hy i)]
    linarith [key i]
  · obtain ⟨j, hj⟩ := hy
    push Not at hx
    rw [glue_eq hU h0 hj, glue_zero h0 hx, ← h0 j x (hx j)]
    linarith [key j]
  · push Not at hx hy
    rw [glue_zero h0 hx, glue_zero h0 hy, dist_self]
    linarith

end Glue

/-- Countable sums of weak derivatives. -/
theorem hasWeakPartialDeriv_tsum {ι : Type*} [Countable ι] {j : Fin 2} {g f : ι → ℝ² → ℝ}
    {g' f' : ℝ² → ℝ} (h : ∀ n, HasWeakPartialDeriv j (g n) (f n) univ)
    (hg : ∀ n, AEStronglyMeasurable (g n)) (hf : ∀ n, AEStronglyMeasurable (f n))
    (hgs : ∀ r : ℝ, ∑' n, ∫⁻ x in Metric.closedBall 0 r, ‖g n x‖ₑ ≠ ⊤)
    (hfs : ∀ r : ℝ, ∑' n, ∫⁻ x in Metric.closedBall 0 r, ‖f n x‖ₑ ≠ ⊤)
    (hg' : ∀ᵐ x, g' x = ∑' n, g n x) (hf' : ∀ᵐ x, f' x = ∑' n, f n x) :
    HasWeakPartialDeriv j g' f' univ := by
  -- the integral of the sum against a bounded function with compact support
  have key : ∀ (u : ι → ℝ² → ℝ) (u' ψ : ℝ² → ℝ), (∀ n, AEStronglyMeasurable (u n)) →
      (∀ r : ℝ, ∑' n, ∫⁻ x in Metric.closedBall 0 r, ‖u n x‖ₑ ≠ ⊤) →
      (∀ᵐ x, u' x = ∑' n, u n x) → Continuous ψ → HasCompactSupport ψ →
      ∫ x, u' x * ψ x = ∑' n, ∫ x, u n x * ψ x := by
    intro u u' ψ hu hus hu' hψ hc
    obtain ⟨c, hc1⟩ := hc.exists_bound_of_continuous hψ
    obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ²)
    have h1 : ∀ n, ∫⁻ x, ‖u n x * ψ x‖ₑ ≤
        ENNReal.ofReal c * ∫⁻ x in Metric.closedBall 0 r, ‖u n x‖ₑ := by
      intro n
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ Metric.closedBall (0 : ℝ²) r
      · rw [indicator_of_mem hx, eNorm_mul, mul_comm]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hc1 x)
      · have : ψ x = 0 := by
          by_contra h
          exact hx (hr (subset_tsupport _ h))
        simp [this]
    rw [← integral_tsum (f := fun n x ↦ u n x * ψ x)
      (fun n ↦ (hu n).mul hψ.aestronglyMeasurable)]
    · refine integral_congr_ae ?_
      filter_upwards [hu'] with x hx
      rw [hx, tsum_mul_right]
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) (hus r)) ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum h1
  intro φ hφ hc hs
  have h1 := key f f' (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)) hf hfs hf'
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply (𝕜 := ℝ) _)
  have h2 := key g g' φ hg hgs hg' hφ.continuous hc
  simp only [Measure.restrict_univ]
  rw [h1, h2, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  simpa using h n φ hφ hc hs

/-- **Gluing.** The pairs `(Fⱼ,Vⱼ)` agree with `(F,V)` outside the disjoint open sets `Uⱼ`, and
`hⱼ` is the distributional Hessian of `Fⱼ - F`. -/
theorem exists_glue {ι : Type*} [Countable ι] {U : ι → Set ℝ²} (hUo : ∀ n, IsOpen (U n))
    (hU : Pairwise fun i j ↦ Disjoint (U i) (U j)) {F : ℝ² → ℝ} {V : ℝ² → ℝ²}
    {Fn : ι → ℝ² → ℝ} {Vn : ι → ℝ² → ℝ²} {hn : ι → Fin 2 → Fin 2 → ℝ² → ℝ} {K K' : ℝ≥0}
    (hF : ∀ n, LipschitzWith K fun q ↦ Fn n q - F q)
    (hV : ∀ n, LipschitzWith K' fun q ↦ Vn n q - V q)
    (hoff : ∀ n, ∀ q ∉ U n, Fn n q = F q ∧ Vn n q = V q ∧ ∀ i j, hn n i j q = 0)
    (hm : ∀ n i j, AEStronglyMeasurable (hn n i j))
    (hint : ∀ i j (r : ℝ), ∑' n, ∫⁻ x in Metric.closedBall 0 r, ‖hn n i j x‖ₑ ≠ ⊤)
    (hw : ∀ n i j, HasWeakPartialDeriv j (hn n i j)
      (fun q ↦ fderiv ℝ (fun x ↦ Fn n x - F x) q (e i)) univ) :
    ∃ (F' : ℝ² → ℝ) (V' : ℝ² → ℝ²) (h' : Fin 2 → Fin 2 → ℝ² → ℝ),
      LipschitzWith (2 * K) (fun q ↦ F' q - F q) ∧ LipschitzWith (2 * K') (fun q ↦ V' q - V q) ∧
      (∀ n, ∀ q ∈ U n, F' q = Fn n q ∧ V' q = Vn n q ∧ ∀ i j, h' i j q = hn n i j q) ∧
      (∀ q, (∀ n, q ∉ U n) → F' q = F q ∧ V' q = V q ∧ ∀ i j, h' i j q = 0) ∧
      (∀ i j, HasWeakPartialDeriv j (h' i j)
        (fun q ↦ fderiv ℝ (fun x ↦ F' x - F x) q (e i)) univ) ∧
      (∀ i j, h' i j = fun q ↦ ∑' n, hn n i j q) := by
  have zF : ∀ n, ∀ q ∉ U n, Fn n q - F q = 0 := fun n q hq ↦ sub_eq_zero.2 (hoff n q hq).1
  have zV : ∀ n, ∀ q ∉ U n, Vn n q - V q = 0 := fun n q hq ↦ sub_eq_zero.2 (hoff n q hq).2.1
  have zh : ∀ i j n, ∀ q ∉ U n, hn n i j q = 0 := fun i j n q hq ↦ (hoff n q hq).2.2 i j
  have lF := lipschitz_glue hU zF hF
  have hon : ∀ n, ∀ q ∈ U n, F q + ∑' m, (Fn m q - F q) = Fn n q := fun n q hq ↦ by
    rw [glue_eq (Φ := fun m q ↦ Fn m q - F q) hU zF hq]
    ring
  have hoff' : ∀ q, (∀ n, q ∉ U n) → F q + ∑' m, (Fn m q - F q) = F q := fun q hq ↦ by
    rw [glue_zero (Φ := fun m q ↦ Fn m q - F q) zF hq, add_zero]
  refine ⟨fun q ↦ F q + ∑' n, (Fn n q - F q), fun q ↦ V q + ∑' n, (Vn n q - V q),
    fun i j q ↦ ∑' n, hn n i j q, by simpa using lF, by simpa using lipschitz_glue hU zV hV,
    fun n q hq ↦ ⟨hon n q hq, ?_, fun i j ↦ glue_eq hU (zh i j) hq⟩,
    fun q hq ↦ ⟨hoff' q hq, ?_, fun i j ↦ glue_zero (zh i j) hq⟩, fun i j ↦ ?_, fun i j ↦ rfl⟩
  · simp only
    rw [glue_eq (Φ := fun m q ↦ Vn m q - V q) hU zV hq]
    abel
  · simp only
    rw [glue_zero (Φ := fun m q ↦ Vn m q - V q) zV hq, add_zero]
  · have hz : ∀ᵐ q, ∀ n, q ∉ U n → fderiv ℝ (fun x ↦ Fn n x - F x) q = 0 :=
      ae_all_iff.2 fun n ↦ ae_fderiv_eq_zero (hF n) (hUo n).measurableSet.compl (zF n)
    refine hasWeakPartialDeriv_tsum (fun n ↦ hw n i j) (fun n ↦ hm n i j)
      (fun n ↦ (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable) (hint i j) (fun r ↦ ?_)
      (.of_forall fun q ↦ rfl) ?_
    · have h1 : ∀ n, ∫⁻ x in Metric.closedBall 0 r, ‖fderiv ℝ (fun x ↦ Fn n x - F x) x (e i)‖ₑ ≤
          K * volume (U n ∩ Metric.closedBall 0 r) := by
        intro n
        rw [← Measure.restrict_apply (hUo n).measurableSet, ← setLIntegral_const,
          ← lintegral_indicator (hUo n).measurableSet]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_all_iff.1 hz n)] with q hq
        by_cases hqU : q ∈ U n
        · rw [indicator_of_mem hqU, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
          simpa [e] using norm_fderiv_le_of_lipschitz ℝ (hF n) (x₀ := q)
        · simp [hq hqU]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h1)
      rw [ENNReal.tsum_mul_left]
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top
        (measure_closedBall_lt_top (x := (0 : ℝ²)) (r := r) (μ := volume)).ne ?_)
      rw [← measure_iUnion (fun a b hab ↦ (hU hab).mono inter_subset_left inter_subset_left)
        fun n ↦ (hUo n).measurableSet.inter Metric.isClosed_closedBall.measurableSet]
      exact measure_mono (iUnion_subset fun n ↦ inter_subset_right)
    · have hz' := ae_fderiv_eq_zero (s := (⋃ n, U n)ᶜ) lF
        (MeasurableSet.iUnion fun n ↦ (hUo n).measurableSet).compl
        fun q hq ↦ glue_zero zF (by simpa using hq)
      filter_upwards [hz, hz'] with q h1 h2
      simp only [add_sub_cancel_left]
      by_cases hq : ∃ n, q ∈ U n
      · obtain ⟨n, hn⟩ := hq
        have h3 : (fun x ↦ ∑' m, (Fn m x - F x)) =ᶠ[𝓝 q] fun x ↦ Fn n x - F x := by
          filter_upwards [(hUo n).mem_nhds hn] with x hx
          exact glue_eq (Φ := fun m q ↦ Fn m q - F q) hU zF hx
        rw [h3.fderiv_eq, tsum_eq_single n fun m hm ↦ by
          rw [h1 m fun hqm ↦ (hU hm).le_bot ⟨hqm, hn⟩]
          simp]
      · push Not at hq
        rw [h2 (by simpa using hq)]
        simp [fun n ↦ h1 n (hq n)]

/-- If two Lipschitz pairs agree on a measurable set, so do their defects, almost everywhere. -/
theorem ae_defect_congr {F F' : ℝ² → ℝ} {V V' : ℝ² → ℝ²} {K₁ K₂ K₃ K₄ : ℝ≥0}
    (hF : LipschitzWith K₁ F) (hF' : LipschitzWith K₂ fun q ↦ F' q - F q)
    (hV : LipschitzWith K₃ V) (hV' : LipschitzWith K₄ fun q ↦ V' q - V q) {s : Set ℝ²}
    (hs : MeasurableSet s) (h : ∀ q ∈ s, F' q = F q ∧ V' q = V q) :
    ∀ᵐ q, q ∈ s → ∀ i j, defect F' V' q i j = defect F V q i j := by
  filter_upwards [ae_fderiv_eq_zero hF' hs fun q hq ↦ sub_eq_zero.2 (h q hq).1,
    ae_fderiv_eq_zero_vec hV' hs fun q hq ↦ sub_eq_zero.2 (h q hq).2,
    hF.ae_differentiableAt (μ := (volume : Measure ℝ²)),
    hV.ae_differentiableAt (μ := (volume : Measure ℝ²)),
    hF'.ae_differentiableAt (μ := (volume : Measure ℝ²)),
    hV'.ae_differentiableAt (μ := (volume : Measure ℝ²))] with q h1 h2 h3 h4 h5 h6 hq i j
  have e1 : fderiv ℝ F' q = fderiv ℝ F q := by
    have := fderiv_fun_add h5 h3
    simpa [h1 hq] using this
  have e2 : fderiv ℝ V' q = fderiv ℝ V q := by
    have := fderiv_fun_add h6 h4
    simpa [h2 hq] using this
  simp only [defect, e1, e2]

end Confinement
