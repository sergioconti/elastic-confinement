/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.SmoothPair
import Confinement.Reduction.Scale

/-!
# The von Kármán energy of a rescaled periodic pair

Tools for the proof of `VonKarmanCompression` (not in [CM]) from Theorem 1.3.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### The pair on the unit disk -/

private lemma fderiv_add_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ² → E}
    {z : ℝ²} {c : E} (h : ∀ q, g (q + z) = g q + c) (q : ℝ²) :
    fderiv ℝ g (q + z) = fderiv ℝ g q := by
  rw [← fderiv_comp_add_right, funext h, fderiv_add_const]

namespace IsSmoothPair

variable {C σ α : ℝ} {f : ℝ² → ℝ} {v : ℝ² → ℝ²}

lemma continuous_defect (h : IsSmoothPair C σ α f v) (i j : Fin 2) :
    Continuous fun q ↦ defect f v q i j := by
  have h1 := h.smooth_f.continuous_fderiv (by simp)
  have h2 := h.smooth_v.continuous_fderiv (by simp)
  unfold defect
  fun_prop

lemma continuous_hessSq (h : IsSmoothPair C σ α f v) : Continuous (hessSq f v) := by
  have h1 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (h.smooth_f.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ v)) :=
    (h.smooth_v.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
  unfold hessSq
  fun_prop

lemma defect_periodic (h : IsSmoothPair C σ α f v) (k : Fin 2) (q : ℝ²) (i j : Fin 2) :
    defect f v (q + e k) i j = defect f v q i j := by
  rw [defect, defect, fderiv_add_period (g := f) (c := 0) (fun q ↦ by rw [h.per_f, add_zero]),
    fderiv_add_period (g := v) fun q ↦ h.per_v q k]

lemma hessSq_periodic (h : IsSmoothPair C σ α f v) (k : Fin 2) (q : ℝ²) :
    hessSq f v (q + e k) = hessSq f v q := by
  have h1 := fderiv_add_period (g := fderiv ℝ f) (z := e k) (c := 0) (fun q ↦ by
    rw [fderiv_add_period (g := f) (c := 0) (fun q ↦ by rw [h.per_f, add_zero]), add_zero]) q
  have h2 := fderiv_add_period (g := fderiv ℝ v) (z := e k) (c := 0) (fun q ↦ by
    rw [fderiv_add_period (g := v) fun q ↦ h.per_v q k, add_zero]) q
  rw [hessSq, hessSq, h1, h2]

lemma hessSq_nonneg (f : ℝ² → ℝ) (v : ℝ² → ℝ²) (q : ℝ²) : 0 ≤ hessSq f v q := by
  unfold hessSq
  positivity

end IsSmoothPair

/-- The defect and the second derivatives of a rescaled pair, integrated over the unit disk. -/
theorem exists_lintegral_pair_le (L : ℝ² →L[ℝ] ℝ²) (hL : L.det ≠ 0) (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ l : ℝ, 0 < σ → σ ≤ 1 → 0 < l → l ≤ 1 → ∀ f v, IsSmoothPair C σ 1 f v →
      ∫⁻ x in ball (0 : ℝ²) 1, ENNReal.ofReal
        ((∑ i, ∑ j, defect f v (l⁻¹ • L x) i j ^ 2) + σ ^ 2 * hessSq f v (l⁻¹ • L x)) ≤
      ENNReal.ofReal (c * (σ ^ 2 * (1 + Real.log (1 / σ)))) := by
  obtain ⟨c, hc, h1⟩ := exists_lintegral_ball_le L hL
  refine ⟨c.toReal * (2 * C) + 1, by positivity, fun σ l hσ hσ1 hl hl1 f v h ↦ ?_⟩
  have hd := h.continuous_defect
  have hh := h.continuous_hessSq
  have hlog : 0 ≤ Real.log (1 / σ) := Real.log_nonneg (one_le_one_div hσ hσ1)
  have h2 := h1 l hl hl1 (fun q ↦ ENNReal.ofReal
      ((∑ i, ∑ j, defect f v q i j ^ 2) + σ ^ 2 * hessSq f v q))
    (by have := hh.measurable; have := fun i j ↦ (hd i j).measurable; fun_prop) fun k q ↦ by
      have e1 := h.defect_periodic k q
      have e2 := h.hessSq_periodic k q
      simp only [e] at e1 e2
      simp only [e1, e2]
  refine h2.trans ?_
  have h3 : ∫⁻ q in cell, ENNReal.ofReal
      ((∑ i, ∑ j, defect f v q i j ^ 2) + σ ^ 2 * hessSq f v q) ≤
      ENNReal.ofReal (2 * C * (σ ^ 2 * (1 + Real.log (1 / σ)))) := by
    calc _ ≤ ∫⁻ q in cell, (ENNReal.ofReal (∑ i, ∑ j, defect f v q i j ^ 2) +
          ENNReal.ofReal (σ ^ 2) * ENNReal.ofReal (hessSq f v q)) := by
          refine lintegral_mono fun q ↦ ENNReal.ofReal_add_le.trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (C * σ ^ 2) +
          ENNReal.ofReal (σ ^ 2) * ENNReal.ofReal (C * (1 + Real.log (1 / σ))) := by
          rw [lintegral_add_right _ (hh.measurable.ennreal_ofReal.const_mul _),
            lintegral_const_mul _ hh.measurable.ennreal_ofReal]
          gcongr
          · exact h.defect_le
          · exact h.hess_le
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ C * σ ^ 2 * Real.log (1 / σ) := by positivity
          linarith
  calc _ ≤ ENNReal.ofReal c.toReal * ENNReal.ofReal (2 * C * (σ ^ 2 * (1 + Real.log (1 / σ)))) := by
        rw [ENNReal.ofReal_toReal hc]
        gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ σ ^ 2 * (1 + Real.log (1 / σ)) := by positivity
        linarith

/-! ### Changes of variables -/

/-- Derivatives of `l g(L x / l)`. -/
lemma fderiv_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ² → E}
    (hg : Differentiable ℝ g) (L : ℝ² →L[ℝ] ℝ²) {l : ℝ} (hl : l ≠ 0) (x : ℝ²) :
    fderiv ℝ (fun x ↦ l • g (l⁻¹ • L x)) x = (fderiv ℝ g (l⁻¹ • L x)).comp L := by
  have h1 : HasFDerivAt (fun x ↦ l⁻¹ • L x) (l⁻¹ • L) x := L.hasFDerivAt.const_smul l⁻¹
  have h2 := (((hg (l⁻¹ • L x)).hasFDerivAt).comp x h1).const_smul l
  refine h2.fderiv.trans ?_
  ext z
  simp [smul_smul, hl]

lemma fderiv_fderiv_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ² → E}
    (hg : ContDiff ℝ ∞ g) (L : ℝ² →L[ℝ] ℝ²) {l : ℝ} (hl : l ≠ 0) (x a b : ℝ²) :
    fderiv ℝ (fderiv ℝ fun x ↦ l • g (l⁻¹ • L x)) x a b =
      l⁻¹ • fderiv ℝ (fderiv ℝ g) (l⁻¹ • L x) (L a) (L b) := by
  rw [funext fun x ↦ fderiv_rescale (hg.differentiable (by simp)) L hl x]
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h1 : HasFDerivAt (fun x ↦ l⁻¹ • L x) (l⁻¹ • L) x := L.hasFDerivAt.const_smul l⁻¹
  have h2 := ((hd (l⁻¹ • L x)).hasFDerivAt).comp x h1
  have h3 := h2.clm_comp (hasFDerivAt_const L x)
  have h4 := congrArg (fun T ↦ T a b) h3.fderiv
  refine h4.trans ?_
  simp

/-- The Cauchy-Schwarz inequality for a bilinear form. -/
lemma sq_bilin_le (a b : ℝ²) (D : Fin 2 → Fin 2 → ℝ) :
    (∑ k, ∑ l, a k * b l * D k l) ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 * ∑ k, ∑ l, D k l ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  calc _ = (∑ k, a k * ∑ l, b l * D k l) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ ≤ (∑ k, a k ^ 2) * ∑ k, (∑ l, b l * D k l) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ k, a k ^ 2) * ∑ k, ((∑ l, b l ^ 2) * ∑ l, D k l ^ 2) := by
        gcongr with k
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [← Finset.mul_sum]; ring

lemma clm_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ² →L[ℝ] E) (a : ℝ²) :
    T a = a 0 • T (e 0) + a 1 • T (e 1) := by
  have ha : a = a 0 • e 0 + a 1 • e 1 := by ext i; fin_cases i <;> simp [e]
  conv_lhs => rw [ha, map_add, map_smul, map_smul]

lemma bilin_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ² →L[ℝ] ℝ² →L[ℝ] E)
    (a b : ℝ²) : T a b = ∑ k, ∑ m, (a k * b m) • T (e k) (e m) := by
  rw [clm_basis T a]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Fin.sum_univ_two]
  rw [clm_basis (T (e 0)) b, clm_basis (T (e 1)) b]
  module

end Confinement
