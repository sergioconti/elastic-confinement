/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Propositions
import Confinement.StatementThreeD

/-!
# The statements in terms of indices

The statements of the theorems use matrices, the proofs use the partial derivatives
`fderiv ℝ u x (e i) α`. Here we show that the two forms agree.
-/

open MeasureTheory Set Metric
open scoped Matrix ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma sqNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ sqNorm A := by
  unfold sqNorm
  positivity

/-- `|AᵀA - Id|²`. -/
lemma sqNorm_metric (A : Matrix (Fin 3) (Fin 2) ℝ) :
    sqNorm (Aᵀ * A - 1) =
      ∑ i, ∑ j, ((∑ α, A α i * A α j) - if i = j then 1 else 0) ^ 2 := by
  simp [sqNorm, Matrix.mul_apply, Matrix.one_apply]

/-! ### Smooth disks -/

/-- The integrand of `S(U)`. -/
noncomputable def strSq (U : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  ∑ i, ∑ j, ((∑ α, fderiv ℝ U x (e i) α * fderiv ℝ U x (e j) α) - if i = j then 1 else 0) ^ 2

/-- The integrand of `B(U)`. -/
noncomputable def benSq (U : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  ∑ α, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ U) x (e i) (e j) α ^ 2

lemma strSq_nonneg (u : ℝ² → ℝ³) (x : ℝ²) : 0 ≤ strSq u x := by unfold strSq; positivity

lemma benSq_nonneg (u : ℝ² → ℝ³) (x : ℝ²) : 0 ≤ benSq u x := by unfold benSq; positivity

lemma benSq_eq (u : ℝ² → ℝ³) (x : ℝ²) :
    benSq u x = ∑ i, ∑ j, ‖fderiv ℝ (fderiv ℝ u) x (e i) (e j)‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [benSq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

lemma stretching_eq (r₀ : ℝ) (u : ℝ² → ℝ³) : stretching r₀ u = ∫ x in ball 0 r₀, strSq u x :=
  integral_congr_ae (.of_forall fun _ ↦ sqNorm_metric _)

lemma bending_eq (r₀ : ℝ) (u : ℝ² → ℝ³) : bending r₀ u = ∫ x in ball 0 r₀, benSq u x :=
  integral_congr_ae (.of_forall fun x ↦ (benSq_eq u x).symm)

/-- The condition for physical disks, multiplied by the length of `N = ∂₁u × ∂₂u`. -/
lemma mul_abs_inner_normal_le {u : ℝ² → ℝ³} {x : ℝ²} {a : ℝ³} {h : ℝ}
    (H : 2 * h * |inner ℝ (cross (fderiv ℝ u x (e 0)) (fderiv ℝ u x (e 1))) a| ≤
      ‖cross (fderiv ℝ u x (e 0)) (fderiv ℝ u x (e 1))‖ * ‖a‖ ^ 2) :
    2 * h * |inner ℝ (normal u x) a| ≤ ‖a‖ ^ 2 := by
  simp only [normal]
  set N := cross (fderiv ℝ u x (e 0)) (fderiv ℝ u x (e 1))
  rw [real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg N))]
  rcases (norm_nonneg N).eq_or_lt with h0 | h0
  · rw [← h0, inv_zero, zero_mul, mul_zero]
    positivity
  · calc _ = ‖N‖⁻¹ * (2 * h * |inner ℝ N a|) := by ring
      _ ≤ ‖N‖⁻¹ * (‖N‖ * ‖a‖ ^ 2) := by gcongr
      _ = _ := inv_mul_cancel_left₀ h0.ne' _

/-! ### The equations -/

/-- The von Kármán equation. -/
lemma sym_eq_iff {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {q : ℝ²} :
    sym (grad V q) = Matrix.vecMulVec (scalarGrad F q) (scalarGrad F q) ↔
      ∀ i j, defect F V q i j = 0 := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [defect, sub_eq_zero, Matrix.vecMulVec_apply]
  simp only [sym, grad, scalarGrad, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.of_apply, smul_eq_mul]
  rw [add_comm (fderiv ℝ V q (e j) i), one_div, inv_mul_eq_div]

lemma isometry_iff {U : ℝ² → ℝ³} {x : ℝ²} : (grad U x)ᵀ * grad U x = 1 ↔
    ∀ i j, ∑ α, fderiv ℝ U x (e i) α * fderiv ℝ U x (e j) α = if i = j then 1 else 0 := by
  rw [← Matrix.ext_iff]
  simp [grad, Matrix.mul_apply, Matrix.one_apply]

lemma hessianInWeakL2_iff {f : ℝ² → ℝ} : HessianInWeakL2 f ↔ HasWeakL2Hessian f 1 :=
  ⟨fun ⟨H, h⟩ ↦ ⟨fun i j q ↦ H q i j, h⟩, fun ⟨H, h⟩ ↦ ⟨fun q ↦ .of fun i j ↦ H i j q, h⟩⟩

lemma vonKarmanEnergy_eq (h : ℝ) (w : ℝ² → ℝ²) (f : ℝ² → ℝ) :
    vonKarmanEnergy h w f = ∫ x in ball 0 1,
      (∑ i, ∑ j, (fderiv ℝ w x (e i) j + fderiv ℝ w x (e j) i
        + fderiv ℝ f x (e i) * fderiv ℝ f x (e j)) ^ 2) +
      h ^ 2 * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) x (e i) (e j) ^ 2 := by
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [sqNorm, sqNormHess, grad, scalarGrad, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [add_comm (fderiv ℝ w x (e j) i)]

/-! ### Three-dimensional elasticity -/

lemma distSqSO3_eq (A : Matrix (Fin 3) (Fin 3) ℝ) :
    distSqSO3 A = sInf {d | ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧
      d = ∑ α, ∑ k, (A α k - R α k) ^ 2} := by
  rw [distSqSO3, iInf]
  congr 1
  ext d
  constructor
  · rintro ⟨⟨R, hR⟩, rfl⟩
    obtain ⟨h1, h2⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 hR
    exact ⟨R, (Matrix.mem_orthogonalGroup_iff' _ _).1 h1, h2, rfl⟩
  · rintro ⟨R, h1, h2, rfl⟩
    exact ⟨⟨R, Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff' _ _).2 h1, h2⟩⟩, rfl⟩

end Confinement
