/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Iteration.Glue

/-!
# Admissible pairs: elementary properties
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma frob_nonneg (H : Fin 2 → Fin 2 → ℝ) : 0 ≤ frob H := Real.sqrt_nonneg _

lemma abs_le_frob (H : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : |H i j| ≤ frob H := by
  refine Real.abs_le_sqrt ?_
  exact (Finset.single_le_sum (f := fun j ↦ H i j ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, H i j ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

lemma hess_congr {F F' : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U) (h : ∀ q ∈ U, F' q = F q) :
    ∀ q ∈ U, hess F' q = hess F q := by
  intro q hq
  have h1 : ∀ x ∈ U, fderiv ℝ F' x = fderiv ℝ F x := fun x hx ↦
    Filter.EventuallyEq.fderiv_eq (by filter_upwards [hU.mem_nhds hx] with y hy using h y hy)
  ext i j
  have h2 : (fun x ↦ fderiv ℝ F' x (e i)) =ᶠ[𝓝 q] fun x ↦ fderiv ℝ F x (e i) := by
    filter_upwards [hU.mem_nhds hq] with x hx
    rw [h1 x hx]
  rw [hess, hess, h2.fderiv_eq]

lemma defect_congr {F F' : ℝ² → ℝ} {V V' : ℝ² → ℝ²} {U : Set ℝ²} (hU : IsOpen U)
    (h : ∀ q ∈ U, F' q = F q ∧ V' q = V q) :
    ∀ q ∈ U, ∀ i j, defect F' V' q i j = defect F V q i j := by
  intro q hq i j
  have h1 : fderiv ℝ F' q = fderiv ℝ F q :=
    Filter.EventuallyEq.fderiv_eq (by filter_upwards [hU.mem_nhds hq] with y hy using (h y hy).1)
  have h2 : fderiv ℝ V' q = fderiv ℝ V q :=
    Filter.EventuallyEq.fderiv_eq (by filter_upwards [hU.mem_nhds hq] with y hy using (h y hy).2)
  rw [defect, defect, h1, h2]

/-- Admissibility depends only on the values in `Ω`. -/
lemma Admissible.congr {δ Cδ : ℝ} {F F' : ℝ² → ℝ} {V V' : ℝ² → ℝ²} {R : Region}
    (hR : Admissible δ Cδ F V R) (h : ∀ q ∈ R.Ω, F' q = F q ∧ V' q = V q) :
    Admissible δ Cδ F' V' R := by
  have hd := defect_congr hR.isOpen h
  refine { hR with
    smooth_F := hR.smooth_F.congr fun q hq ↦ (h q hq).1
    smooth_V := hR.smooth_V.congr fun q hq ↦ (h q hq).2
    hess_le := fun q hq ↦ ?_
    defect_le := fun q hq ↦ ?_
    fderiv_defect_le := fun q hq i j ↦ ?_ }
  · rw [hess_congr hR.isOpen (fun q hq ↦ (h q hq).1) q hq]
    exact hR.hess_le q hq
  · simp only [hd q hq]
    exact hR.defect_le q hq
  · have h2 : (fun x ↦ defect F' V' x i j) =ᶠ[𝓝 q] fun x ↦ defect F V x i j := by
      filter_upwards [hR.isOpen.mem_nhds hq] with x hx using hd x hx i j
    rw [h2.fderiv_eq]
    exact hR.fderiv_defect_le q hq i j

/-- The empty region. -/
def Region.empty : Region := ⟨∅, fun _ ↦ 0, 1⟩

lemma admissible_empty {δ Cδ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} :
    Admissible δ Cδ F V Region.empty where
  isOpen := isOpen_empty
  smooth_F := by simp [Region.empty]
  smooth_V := by simp [Region.empty]
  A_pos := one_pos
  β_pos := by simp [Region.empty]
  β_zero := by simp [Region.empty]
  β_lip := by simp [Region.empty]
  hess_le := by simp [Region.empty]
  defect_le := by simp [Region.empty]
  fderiv_defect_le := by simp [Region.empty]

lemma Admissible.continuousOn_hess {δ Cδ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region}
    (hR : Admissible δ Cδ F V R) (i j : Fin 2) : ContinuousOn (fun q ↦ hess F q i j) R.Ω := by
  have h1 : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ F x (e i)) R.Ω :=
    ((hR.smooth_F.fderiv_of_isOpen hR.isOpen (m := 1) (by simp)).clm_apply contDiffOn_const)
  exact (h1.continuousOn_fderiv_of_isOpen hR.isOpen (by simp)).clm_apply continuousOn_const

/-- A function in weak `L²` is integrable on sets of finite measure. -/
theorem lintegral_le_of_weak {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : AEMeasurable g μ) (h0 : ∀ x, 0 ≤ g x) {W : ℝ≥0∞}
    (hW : ∀ s : ℝ, 0 < s → ENNReal.ofReal (s ^ 2) * μ {x | s < g x} ≤ W) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ μ univ + W := by
  rw [lintegral_eq_lintegral_meas_lt μ (.of_forall h0) hg]
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hu]
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
  · refine (setLIntegral_mono' measurableSet_Ioc fun s _ ↦ measure_mono (subset_univ _)).trans ?_
    simp
  · have h1 : ∀ s ∈ Ioi (1 : ℝ), μ {x | s < g x} ≤ W * ENNReal.ofReal (s ^ (-2 : ℝ)) := by
      intro s hs
      have hs0 : 0 < s := zero_lt_one.trans hs
      have h2 : ENNReal.ofReal (s ^ (-2 : ℝ)) * ENNReal.ofReal (s ^ 2) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hs0.le]
        norm_cast
        rw [inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
      calc _ = ENNReal.ofReal (s ^ (-2 : ℝ)) * (ENNReal.ofReal (s ^ 2) * μ {x | s < g x}) := by
            rw [← mul_assoc, h2, one_mul]
        _ ≤ _ := by
            rw [mul_comm W]
            gcongr
            exact hW s hs0
    refine (setLIntegral_mono' measurableSet_Ioi h1).trans ?_
    rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
        Real.rpow_nonneg (zero_le_one.trans (le_of_lt hs)) _),
      integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num

/-- `P(Ω) = A² |Ω|`. The factor `a₀⁻²` in [CM], (3.2) is not needed here. -/
noncomputable def Region.P (R : Region) : ℝ≥0∞ := ENNReal.ofReal (R.A ^ 2) * volume R.Ω

/-- The step on bounded sets, the first part of `OneStep`. -/
def LocalStep (δ Cδ C α α' Cρ : ℝ) : Prop :=
  ∀ (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) (M B : ℝ), 0 ≤ M → LipschitzWith M.toNNReal F →
    (∃ K, LipschitzWith K V) → Bornology.IsBounded R.Ω → Admissible δ Cδ F V R →
    (∀ q, R.β q ≤ B) → ∃ F₁ V₁ h R', StepResult δ Cδ C α α' Cρ M B (fun _ : Unit ↦ 0) R.Ω F V R
      F₁ V₁ h R'

/-- The bound in weak `L²` on all of `Ω`. -/
lemma StepResult.weak_all {δ Cδ C α α' Cρ M B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region}
    {F₁ : ℝ² → ℝ} {V₁ : ℝ² → ℝ²} {h : Fin 2 → Fin 2 → ℝ² → ℝ} {R' : ℕ → Region}
    (H : StepResult δ Cδ C α α' Cρ M B (fun _ : Unit ↦ 0) R.Ω F V R F₁ V₁ h R') {s : ℝ}
    (hs : 0 < s) :
    ENNReal.ofReal (s ^ 2) * volume {q | q ∈ R.Ω ∧ s < frob fun i j ↦ hess F q i j + h i j q} ≤
      (ENNReal.ofReal Cρ + ENNReal.ofReal α) * R.P := by
  have h1 : {q | q ∈ R.Ω ∧ s < frob fun i j ↦ hess F q i j + h i j q} ⊆
      {q | q ∈ R.Ω ∧ (∀ n, ∀ _ : Unit, q - 0 ∉ (R' n).Ω) ∧
        s < frob fun i j ↦ hess F q i j + h i j q} ∪
      ⋃ n, {q | q ∈ (R' n).Ω ∧ s < (R' n).A} := by
    rintro q ⟨hq, hqs⟩
    by_cases hc : ∃ n, q ∈ (R' n).Ω
    · obtain ⟨n, hn⟩ := hc
      refine Or.inr (mem_iUnion.2 ⟨n, hn, hqs.trans_le ?_⟩)
      have h2 : (fun i j ↦ hess F q i j + h i j q) = hess F₁ q := by
        ext i j
        exact H.h_eq n q hn i j
      rw [h2]
      exact (H.admissible n).hess_le q hn
    · push Not at hc
      exact Or.inl ⟨hq, fun n _ ↦ by simpa using hc n, hqs⟩
  have h2 : ∀ n, ENNReal.ofReal (s ^ 2) * volume {q | q ∈ (R' n).Ω ∧ s < (R' n).A} ≤ (R' n).P := by
    intro n
    rw [Region.P]
    by_cases hA : s < (R' n).A
    · have h3 : {q | q ∈ (R' n).Ω ∧ s < (R' n).A} = (R' n).Ω := by
        ext q
        simp [hA]
      rw [h3]
      gcongr
    · have h3 : {q | q ∈ (R' n).Ω ∧ s < (R' n).A} = ∅ := by
        ext q
        simp [hA]
      simp [h3]
  calc _ ≤ ENNReal.ofReal (s ^ 2) * (volume {q | q ∈ R.Ω ∧ (∀ n, ∀ _ : Unit, q - 0 ∉ (R' n).Ω) ∧
        s < frob fun i j ↦ hess F q i j + h i j q} +
        ∑' n, volume {q | q ∈ (R' n).Ω ∧ s < (R' n).A}) := by
        gcongr
        exact (measure_mono h1).trans ((measure_union_le _ _).trans
          (add_le_add_right (measure_iUnion_le _) _))
    _ ≤ _ := by
        rw [mul_add, add_mul, ← ENNReal.tsum_mul_left]
        exact add_le_add (H.weak s hs) ((tsum_le_tsum h2).trans H.sum_P)

/-- The bound of the second derivatives in `L¹`. -/
lemma StepResult.lintegral_le {δ Cδ C α α' Cρ M B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region}
    {F₁ : ℝ² → ℝ} {V₁ : ℝ² → ℝ²} {h : Fin 2 → Fin 2 → ℝ² → ℝ} {R' : ℕ → Region}
    (hR : Admissible δ Cδ F V R)
    (H : StepResult δ Cδ C α α' Cρ M B (fun _ : Unit ↦ 0) R.Ω F V R F₁ V₁ h R') (i j : Fin 2) :
    ∫⁻ q, ‖h i j q‖ₑ ≤
      (ENNReal.ofReal Cρ + ENNReal.ofReal α + 2) * (R.P + volume R.Ω) := by
  have hm := hR.isOpen.measurableSet
  have h1 : AEMeasurable (fun q ↦ frob fun i j ↦ hess F q i j + h i j q)
      (volume.restrict R.Ω) := by
    have h2 : ∀ i j, AEMeasurable (fun q ↦ hess F q i j + h i j q) (volume.restrict R.Ω) :=
      fun i j ↦ ((hR.continuousOn_hess i j).aemeasurable hm).add
        (H.h_int i j).aestronglyMeasurable.aemeasurable.restrict
    unfold frob
    fun_prop
  have h2 := lintegral_le_of_weak h1 (fun q ↦ frob_nonneg _)
    (W := (ENNReal.ofReal Cρ + ENNReal.ofReal α) * R.P) fun s hs ↦ by
      refine le_trans ?_ (H.weak_all hs)
      rw [Measure.restrict_apply' hm]
      gcongr
      exact fun q hq ↦ ⟨hq.2, hq.1⟩
  have h3 : ∫⁻ q, ‖h i j q‖ₑ = ∫⁻ q in R.Ω, ‖h i j q‖ₑ := by
    rw [← lintegral_indicator hm]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ R.Ω
    · rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hq, H.h_off q hq, eNorm_zero]
  have hA : ENNReal.ofReal R.A * volume R.Ω ≤ R.P + volume R.Ω := by
    rw [Region.P, ← add_one_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity)
      zero_le_one]
    gcongr
    nlinarith [sq_nonneg (R.A - 1), sq_nonneg R.A]
  calc _ ≤ ∫⁻ q in R.Ω, (ENNReal.ofReal (frob fun i j ↦ hess F q i j + h i j q) +
        ENNReal.ofReal R.A) := by
        rw [h3]
        refine setLIntegral_mono' hm fun q hq ↦ ?_
        rw [← ENNReal.ofReal_add (frob_nonneg _) hR.A_pos.le, ← ofReal_norm, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 := abs_le_frob (fun i j ↦ hess F q i j + h i j q) i j
        have h5 := (abs_le_frob (hess F q) i j).trans (hR.hess_le q hq)
        have h6 := abs_sub (hess F q i j + h i j q) (hess F q i j)
        rw [add_sub_cancel_left] at h6
        linarith
    _ = (∫⁻ q in R.Ω, ENNReal.ofReal (frob fun i j ↦ hess F q i j + h i j q)) +
        ENNReal.ofReal R.A * volume R.Ω := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ (volume R.Ω + (ENNReal.ofReal Cρ + ENNReal.ofReal α) * R.P) + (R.P + volume R.Ω) := by
        gcongr
        simpa using h2
    _ ≤ (ENNReal.ofReal Cρ + ENNReal.ofReal α) * (R.P + volume R.Ω) +
        2 * (R.P + volume R.Ω) := by
        have : (ENNReal.ofReal Cρ + ENNReal.ofReal α) * R.P ≤
          (ENNReal.ofReal Cρ + ENNReal.ofReal α) * (R.P + volume R.Ω) := by
            gcongr
            exact le_self_add
        calc _ ≤ (volume R.Ω + (ENNReal.ofReal Cρ + ENNReal.ofReal α) * (R.P + volume R.Ω)) +
              (R.P + volume R.Ω) := by gcongr
          _ ≤ (R.P + volume R.Ω + (ENNReal.ofReal Cρ + ENNReal.ofReal α) *
              (R.P + volume R.Ω)) + (R.P + volume R.Ω) := by
              gcongr
              exact le_add_self
          _ = _ := by ring
    _ = _ := by ring

end Confinement
