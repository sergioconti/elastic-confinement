/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.Isometry

/-!
# The map `U = Y ∘ X⁻¹`

Bounds for `g[U] - Id` and `D²U` on the unit cell; see `Confinement/Reduction/Isometry.lean`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma abs_det_le (T : ℝ² →L[ℝ] ℝ²) {K : ℝ} (hK : ‖T‖ ≤ K) : |T.det| ≤ 2 * K ^ 2 := by
  have h1 : T.det = T (e 0) 0 * T (e 1) 1 - T (e 1) 0 * T (e 0) 1 := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, e]
  have h2 : ∀ i j : Fin 2, |T (e i) j| ≤ K := fun i j ↦ by
    refine (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (T (e i)) j).trans ((T.le_opNorm _).trans ?_)
    simpa [e] using hK
  have h0 : 0 ≤ K := (abs_nonneg _).trans (h2 0 0)
  rw [h1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h3 := mul_le_mul (h2 0 0) (h2 1 1) (abs_nonneg _) h0
  have h4 := mul_le_mul (h2 1 0) (h2 0 1) (abs_nonneg _) h0
  linarith

namespace IsSmoothPair

variable {C σ α : ℝ} {f : ℝ² → ℝ} {v : ℝ² → ℝ²} {Z : ℝ² → ℝ²}

/-- The change of variables in integrals over a set `s`, if `X⁻¹(s)` is contained in the square
`[-n, n)²`. -/
lemma setLIntegral_comp_Z_le (h : IsSmoothPair C σ α f v) (hZX : ∀ q, Z (chX v q) = q)
    (hXZ : ∀ x, chX v (Z x) = x) {n : ℕ} {s : Set ℝ²} (hs : MeasurableSet s)
    (hn : ∀ q, chX v q ∈ s → ∀ i, q i ∈ Ico (-n : ℝ) n) {G : ℝ² → ℝ≥0∞}
    (hper : ∀ (i : Fin 2) x, G (x + EuclideanSpace.single i 1) = G x) :
    ∫⁻ x in s, G (Z x) ≤
      ENNReal.ofReal (2 * (1 + C) ^ 2) * ((2 * n) ^ 2 * ∫⁻ q in cell, G q) := by
  have hXd := h.smooth_X.differentiable (by simp)
  have himg : chX v '' (chX v ⁻¹' s) = s :=
    image_preimage_eq _ fun x ↦ ⟨Z x, hXZ x⟩
  have hinj : InjOn (chX v) (chX v ⁻¹' s) := fun a _ b _ hab ↦ by
    rw [← hZX a, ← hZX b, hab]
  have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (hs.preimage h.smooth_X.continuous.measurable)
    (fun q _ ↦ (hXd q).hasFDerivAt.hasFDerivWithinAt) hinj fun x ↦ G (Z x)
  rw [himg] at h1
  rw [h1]
  calc _ ≤ ∫⁻ q in chX v ⁻¹' s, ENNReal.ofReal (2 * (1 + C) ^ 2) * G q := by
        refine lintegral_mono fun q ↦ ?_
        simp only [hZX]
        gcongr
        exact abs_det_le _ (h.norm_fderiv_X q)
    _ = ENNReal.ofReal (2 * (1 + C) ^ 2) * ∫⁻ q in chX v ⁻¹' s, G q :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact (lintegral_mono_set (fun q hq ↦ hn q hq)).trans
          (setLIntegral_box_le (fun i ↦ .of_forall (hper i)) n)

/-- The change of variables in integrals over the cell. -/
lemma lintegral_comp_Z_le (h : IsSmoothPair C σ 1 f v) (hZX : ∀ q, Z (chX v q) = q)
    (hXZ : ∀ x, chX v (Z x) = x) {n : ℕ} (hn : 1 + C ≤ n) {G : ℝ² → ℝ≥0∞}
    (hper : ∀ (i : Fin 2) x, G (x + EuclideanSpace.single i 1) = G x) :
    ∫⁻ x in cell, G (Z x) ≤
      ENNReal.ofReal (2 * (1 + C) ^ 2) * ((2 * n) ^ 2 * ∫⁻ q in cell, G q) := by
  refine h.setLIntegral_comp_Z_le hZX hXZ measurableSet_cell (fun q hq i ↦ ?_) hper
  have h2 : chX v q i ∈ Ioo (0 : ℝ) 1 := hq i
  have h0 := h.bdd_v q
  rw [one_smul] at h0
  have h3 := abs_le.1 ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v q - q) i).trans h0)
  have h4 : chX v q i = 1 / 2 * (q i + v q i) := by
    simp [chX]
    ring
  rw [h4] at h2
  simp only [PiLp.sub_apply] at h3
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

lemma X_DZ (h : IsSmoothPair C σ α f v) (hZ : ContDiff ℝ ∞ Z) (hXZ : ∀ x, chX v (Z x) = x)
    (x b : ℝ²) : fderiv ℝ (chX v) (Z x) (fderiv ℝ Z x b) = b := by
  have h1 := ((h.smooth_X.differentiable (by simp) (Z x)).hasFDerivAt.comp x
    (hZ.differentiable (by simp) x).hasFDerivAt).fderiv
  have h2 : chX v ∘ Z = id := funext hXZ
  rw [h2, fderiv_id] at h1
  exact (congrArg (fun T ↦ T b) h1).symm

lemma norm_DZ_le (h : IsSmoothPair C σ α f v) (hZ : ContDiff ℝ ∞ Z) (hXZ : ∀ x, chX v (Z x) = x)
    (x : ℝ²) (i : Fin 2) : ‖fderiv ℝ Z x (e i)‖ ≤ 2 := by
  have h1 := (h.mono_X (Z x) (fderiv ℝ Z x (e i))).trans (real_inner_le_norm _ _)
  rw [h.X_DZ hZ hXZ] at h1
  have h2 : ‖(e i : ℝ²)‖ = 1 := by simp [e]
  rw [h2] at h1
  rcases eq_or_lt_of_le (norm_nonneg (fderiv ℝ Z x (e i))) with h0 | h0
  · rw [← h0]; norm_num
  · nlinarith

lemma fderiv_U (h : IsSmoothPair C σ α f v) (hZ : ContDiff ℝ ∞ Z) (x b : ℝ²) :
    fderiv ℝ (fun x ↦ chY f v (Z x)) x b = fderiv ℝ (chY f v) (Z x) (fderiv ℝ Z x b) := by
  have h1 := ((h.smooth_Y.differentiable (by simp) (Z x)).hasFDerivAt.comp x
    (hZ.differentiable (by simp) x).hasFDerivAt).fderiv
  exact congrArg (fun T ↦ T b) h1

/-- The metric of `U`. -/
lemma stretch_le (h : IsSmoothPair C σ α f v) (hZ : ContDiff ℝ ∞ Z) (hXZ : ∀ x, chX v (Z x) = x)
    (x : ℝ²) :
    ∑ i : Fin 2, ∑ j : Fin 2, ((∑ α, fderiv ℝ (fun x ↦ chY f v (Z x)) x (e i) α *
      fderiv ℝ (fun x ↦ chY f v (Z x)) x (e j) α) - if i = j then 1 else 0) ^ 2 ≤
    64 * ∑ i, ∑ j, defect f v (Z x) i j ^ 2 := by
  have h1 : ∀ i j : Fin 2, ((∑ α, fderiv ℝ (fun x ↦ chY f v (Z x)) x (e i) α *
      fderiv ℝ (fun x ↦ chY f v (Z x)) x (e j) α) - if i = j then 1 else 0) ^ 2 ≤
      16 * ∑ i, ∑ j, defect f v (Z x) i j ^ 2 := by
    intro i j
    have h2 := h.inner_XY (Z x) (fderiv ℝ Z x (e i)) (fderiv ℝ Z x (e j))
    rw [h.X_DZ hZ hXZ, h.X_DZ hZ hXZ, ← h.fderiv_U hZ, ← h.fderiv_U hZ] at h2
    have h3 : ⟪(e i : ℝ²), e j⟫ = if i = j then 1 else 0 := by
      rw [e, e, EuclideanSpace.inner_single_left]
      fin_cases i <;> fin_cases j <;> simp
    have h4 : ∑ α, fderiv ℝ (fun x ↦ chY f v (Z x)) x (e i) α *
        fderiv ℝ (fun x ↦ chY f v (Z x)) x (e j) α =
        ⟪fderiv ℝ (fun x ↦ chY f v (Z x)) x (e i), fderiv ℝ (fun x ↦ chY f v (Z x)) x (e j)⟫ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun α _ ↦ by simp [mul_comm]
    rw [h4, ← h3, ← neg_sq, neg_sub, h2]
    refine (sq_bilin_le _ _ _).trans ?_
    gcongr
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_DZ_le hZ hXZ x i) 2
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_DZ_le hZ hXZ x j) 2
    calc _ ≤ (2 : ℝ) ^ 2 * 2 ^ 2 := by gcongr
      _ = 16 := by norm_num
  have a := h1 0 0
  have b := h1 0 1
  have c := h1 1 0
  have d := h1 1 1
  simp only [Fin.sum_univ_two (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ((∑ α, _) - _) ^ 2)]
  rw [Fin.sum_univ_two (f := fun j : Fin 2 ↦ ((∑ α, fderiv ℝ (fun x ↦ chY f v (Z x)) x (e 0) α *
      fderiv ℝ (fun x ↦ chY f v (Z x)) x (e j) α) - if (0 : Fin 2) = j then 1 else 0) ^ 2),
    Fin.sum_univ_two (f := fun j : Fin 2 ↦ ((∑ α, fderiv ℝ (fun x ↦ chY f v (Z x)) x (e 1) α *
      fderiv ℝ (fun x ↦ chY f v (Z x)) x (e j) α) - if (1 : Fin 2) = j then 1 else 0) ^ 2)]
  linarith

/-- The second derivatives of `U`. -/
lemma hess_U_le (h : IsSmoothPair C σ α f v) (hZ : ContDiff ℝ ∞ Z) (hZX : ∀ q, Z (chX v q) = q)
    (hXZ : ∀ x, chX v (Z x) = x) (x : ℝ²) (i j : Fin 2) :
    ‖fderiv ℝ (fderiv ℝ fun x ↦ chY f v (Z x)) x (e i) (e j)‖ ^ 2 ≤ 32 * hessSq f v (Z x) := by
  set U : ℝ² → ℝ³ := fun x ↦ chY f v (Z x) with hUdef
  have hU : ContDiff ℝ ∞ U := h.smooth_Y.comp hZ
  set q := Z x with hq
  set a := fderiv ℝ Z x (e i)
  set b := fderiv ℝ Z x (e j)
  have hXq : chX v q = x := hXZ x
  have hYU : chY f v = fun y ↦ U (chX v y) := funext fun y ↦ by simp only [hUdef, hZX]
  have hUd := hU.differentiable (by simp)
  have hXd := h.smooth_X.differentiable (by simp)
  have hUd2 : Differentiable ℝ (fderiv ℝ U) :=
    (hU.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have e1 : ∀ y, fderiv ℝ (chY f v) y b = fderiv ℝ U (chX v y) (fderiv ℝ (chX v) y b) := by
    intro y
    have h1 := ((hUd (chX v y)).hasFDerivAt.comp y (hXd y).hasFDerivAt).fderiv
    rw [hYU]
    exact congrArg (fun T ↦ T b) h1
  have hXb : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (chX v) y b) q :=
    ((h.smooth_X.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable
      (by simp) q
  have e2 : fderiv ℝ (fderiv ℝ (chY f v)) q a b =
      fderiv ℝ U x (fderiv ℝ (fderiv ℝ (chX v)) q a b) +
        fderiv ℝ (fderiv ℝ U) x (e i) (e j) := by
    rw [fderiv_fderiv_apply h.smooth_Y, funext e1, fderiv_fderiv_apply h.smooth_X]
    have h1 := (((hUd2 (chX v q)).hasFDerivAt.comp q (hXd q).hasFDerivAt).clm_apply
      hXb.hasFDerivAt).fderiv
    refine (congrArg (fun T ↦ T a) h1).trans ?_
    have h2 := h.X_DZ hZ hXZ x (e i)
    have h3 := h.X_DZ hZ hXZ x (e j)
    simp only [← hq] at h2 h3
    change fderiv ℝ U (chX v q) (fderiv ℝ (fun y ↦ fderiv ℝ (chX v) y b) q a) +
      fderiv ℝ (fderiv ℝ U) (chX v q) (fderiv ℝ (chX v) q a) (fderiv ℝ (chX v) q b) = _
    rw [h2, h3, hXq]
  have e3' : ∀ d, ‖fderiv ℝ U x d‖ ≤ ‖d‖ := fun d ↦ by
    rw [h.fderiv_U hZ]
    refine (h.norm_Y_le_X _ _).trans (le_of_eq ?_)
    rw [h.X_DZ hZ hXZ]
  set A := fderiv ℝ (fderiv ℝ v) q a b
  set t := fderiv ℝ (fderiv ℝ f) q a b
  have e4 : ‖fderiv ℝ (fderiv ℝ U) x (e i) (e j)‖ ^ 2 ≤ ‖A‖ ^ 2 + 2 * t ^ 2 := by
    have h1 := e3' (fderiv ℝ (fderiv ℝ (chX v)) q a b)
    have h2 : fderiv ℝ (fderiv ℝ U) x (e i) (e j) = fderiv ℝ (fderiv ℝ (chY f v)) q a b -
        fderiv ℝ U x (fderiv ℝ (fderiv ℝ (chX v)) q a b) := by rw [e2]; abel
    have h3 : ‖fderiv ℝ (fderiv ℝ (chY f v)) q a b‖ ^ 2 = ‖A‖ ^ 2 / 4 + t ^ 2 := by
      rw [h.hess_Y, norm_split_sq, norm_smul, mul_pow]
      norm_num
      ring
    have h4 : ‖fderiv ℝ (fderiv ℝ (chX v)) q a b‖ ^ 2 = ‖A‖ ^ 2 / 4 := by
      rw [h.hess_X, norm_smul, mul_pow]
      norm_num
      ring
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (fderiv ℝ (fderiv ℝ (chY f v)) q a b)
      (fderiv ℝ U x (fderiv ℝ (fderiv ℝ (chX v)) q a b))) 2
    rw [h2]
    nlinarith [sq_nonneg (‖fderiv ℝ (fderiv ℝ (chY f v)) q a b‖ -
      ‖fderiv ℝ U x (fderiv ℝ (fderiv ℝ (chX v)) q a b)‖)]
  have hab : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ 16 := by
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_DZ_le hZ hXZ x i) 2
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_DZ_le hZ hXZ x j) 2
    calc _ ≤ (2 : ℝ) ^ 2 * 2 ^ 2 := by gcongr
      _ = 16 := by norm_num
  have ht : t ^ 2 ≤ 16 * ∑ k, ∑ m, fderiv ℝ (fderiv ℝ f) q (e k) (e m) ^ 2 := by
    have h1 : t = ∑ k, ∑ m, a k * b m * fderiv ℝ (fderiv ℝ f) q (e k) (e m) :=
      bilin_basis (fderiv ℝ (fderiv ℝ f) q) a b
    rw [h1]
    exact (sq_bilin_le _ _ _).trans (by gcongr)
  have hA : ∀ n : Fin 2, A n ^ 2 ≤ 16 * ∑ k, ∑ m, fderiv ℝ (fderiv ℝ v) q (e k) (e m) n ^ 2 := by
    intro n
    have h1 : A n = ∑ k, ∑ m, a k * b m * fderiv ℝ (fderiv ℝ v) q (e k) (e m) n := by
      have h2 := congrArg (fun z : ℝ² ↦ z n) (bilin_basis (fderiv ℝ (fderiv ℝ v) q) a b)
      refine h2.trans ?_
      simp [Fin.sum_univ_two]
    rw [h1]
    exact (sq_bilin_le _ _ _).trans (by gcongr)
  have hA' := hA 0
  have hA'' := hA 1
  have hAn : ‖A‖ ^ 2 = A 0 ^ 2 + A 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [hAn] at e4
  unfold hessSq
  simp only [Fin.sum_univ_two] at ht hA' hA'' ⊢
  nlinarith

end IsSmoothPair

end Confinement
