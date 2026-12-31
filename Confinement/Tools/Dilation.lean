/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Statement
import Confinement.StatementThreeD

/-!
# Disks of radius `r₀`

The theorems on confinement are proved for the disk of radius `1`. Here we show how the energies
and the conditions in the statements change if `u` is replaced by `R u(x / R)`. This gives the
theorems for the disk of radius `R`.
-/

open MeasureTheory Set Metric Real Module
open scoped ENNReal ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {R : ℝ}

/-- The map `R u(x / R)`. -/
noncomputable def dil (R : ℝ) (u : E → F) (x : E) : F := R • u (R⁻¹ • x)

lemma contDiff_dil {u : E → F} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dil R u) := by
  unfold dil
  fun_prop

lemma fderiv_dil {u : E → F} (hu : Differentiable ℝ u) (hR : R ≠ 0) (x : E) :
    fderiv ℝ (dil R u) x = fderiv ℝ u (R⁻¹ • x) := by
  have h1 : HasFDerivAt (fun x : E ↦ R⁻¹ • x) (R⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  refine (((hu (R⁻¹ • x)).hasFDerivAt.comp x h1).const_smul R).fderiv.trans ?_
  ext z
  simp [smul_smul, hR]

lemma grad_dil {m n : ℕ} {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hu : Differentiable ℝ u) (hR : R ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    grad (dil R u) x = grad u (R⁻¹ • x) := by
  rw [grad, grad, fderiv_dil hu hR]

lemma fderiv_fderiv_dil {u : E → F} (hu : ContDiff ℝ ∞ u) (hR : R ≠ 0) (x : E) :
    fderiv ℝ (fderiv ℝ (dil R u)) x = R⁻¹ • fderiv ℝ (fderiv ℝ u) (R⁻¹ • x) := by
  rw [funext fun x ↦ fderiv_dil (hu.differentiable (by simp)) hR x]
  have hd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h1 : HasFDerivAt (fun x : E ↦ R⁻¹ • x) (R⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  refine ((hd (R⁻¹ • x)).hasFDerivAt.comp x h1).fderiv.trans ?_
  ext z
  simp

lemma norm_dil_lt {u : E → F} (hR : 0 < R) {r : ℝ} {x : E} (h : ‖u (R⁻¹ • x)‖ < r) :
    ‖dil R u x‖ < r * R := by
  rw [dil, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_comm]
  gcongr

lemma inv_smul_mem_closedBall (hR : 0 < R) {x : E} (hx : x ∈ closedBall (0 : E) R) :
    R⁻¹ • x ∈ closedBall (0 : E) 1 := by
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR, mul_one]
  exact hx

/-! ### Maps of the disk -/

lemma setIntegral_ball_dil (hR : 0 < R) (g : ℝ² → ℝ) :
    ∫ x in ball (0 : ℝ²) R, g (R⁻¹ • x) = R ^ 2 * ∫ x in ball (0 : ℝ²) 1, g x := by
  rw [Measure.setIntegral_comp_smul_of_pos volume g _ (inv_pos.2 hR),
    smul_ball (inv_pos.2 hR).ne', smul_zero, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR),
    inv_mul_cancel₀ hR.ne', finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, smul_eq_mul]

lemma stretching_dil {u : ℝ² → ℝ³} (hu : ContDiff ℝ ∞ u) (hR : 0 < R) :
    stretching R (dil R u) = R ^ 2 * stretching 1 u := by
  simp only [stretching, grad_dil (hu.differentiable (by simp)) hR.ne']
  exact setIntegral_ball_dil hR fun x ↦ sqNorm ((grad u x).transpose * grad u x - 1)

lemma bending_dil {u : ℝ² → ℝ³} (hu : ContDiff ℝ ∞ u) (hR : 0 < R) :
    bending R (dil R u) = bending 1 u := by
  have h : ∀ x, sqNormHess (dil R u) x = (R ^ 2)⁻¹ * sqNormHess u (R⁻¹ • x) := fun x ↦ by
    simp only [sqNormHess, fderiv_fderiv_dil hu hR.ne', FunLike.coe_smul, Pi.smul_apply, norm_smul,
      mul_pow, Finset.mul_sum, inv_pow, Real.norm_eq_abs, abs_inv, sq_abs]
  simp only [bending, h]
  rw [integral_const_mul, setIntegral_ball_dil hR (sqNormHess u),
    inv_mul_cancel_left₀ (by positivity)]

lemma IsPhysicalDisk.dil {u : ℝ² → ℝ³} {h : ℝ} (hu : IsPhysicalDisk 1 (h / R) u) (hR : 0 < R) :
    IsPhysicalDisk R h (dil R u) := by
  obtain ⟨hs, ⟨U, hU, hUD, hinj, himm⟩, ht⟩ := hu
  have hd := hs.differentiable (by simp)
  refine ⟨contDiff_dil hs, ⟨(fun x ↦ R⁻¹ • x) ⁻¹' U, hU.preimage (by fun_prop),
    fun x hx ↦ hUD (inv_smul_mem_closedBall hR hx), fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩,
    fun x hx y hy ↦ ?_⟩
  · exact smul_right_injective _ (inv_pos.2 hR).ne'
      (hinj hx hy (smul_right_injective _ hR.ne' hxy))
  · rw [fderiv_dil hd hR.ne']
    exact himm _ hx
  · have h1 := ht _ (inv_smul_mem_closedBall hR hx) _ (inv_smul_mem_closedBall hR hy)
    have h2 : normal (Confinement.dil R u) x = normal u (R⁻¹ • x) := by
      simp only [normal, fderiv_dil hd hR.ne']
    rw [h2, Confinement.dil, Confinement.dil, ← smul_sub, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hR]
    calc _ = R ^ 2 * (2 * (h / R) * |inner ℝ (normal u (R⁻¹ • x))
          (u (R⁻¹ • y) - u (R⁻¹ • x))|) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

/-! ### Maps of the plate -/

lemma mem_closedPlate_dil (hR : 0 < R) {h : ℝ} {z : ℝ³} (hz : z ∈ closedPlate R h) :
    R⁻¹ • z ∈ closedPlate 1 (h / R) := by
  have h1 : horiz (R⁻¹ • z) = R⁻¹ • horiz z := by ext i; fin_cases i <;> simp [horiz]
  refine ⟨h1 ▸ inv_smul_mem_closedBall hR hz.1, ?_, ?_⟩
  · have := hz.2.1
    rw [PiLp.smul_apply, smul_eq_mul, le_inv_mul_iff₀ hR]
    calc _ = -h := by field_simp
      _ ≤ _ := this
  · have := hz.2.2
    rw [PiLp.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hR]
    calc _ ≤ h := this
      _ = _ := by field_simp

private lemma plate_dil (hR : 0 < R) (h : ℝ) :
    plate R h = (fun z : ℝ³ ↦ R⁻¹ • z) ⁻¹' plate 1 (h / R) := by
  ext z
  have h1 : horiz (R⁻¹ • z) = R⁻¹ • horiz z := by ext i; fin_cases i <;> simp [horiz]
  have e1 : h / R = R⁻¹ * h := by field_simp
  have hR' := inv_pos.2 hR
  have h2 : ‖R⁻¹ • horiz z‖ < 1 ↔ ‖horiz z‖ < R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR', inv_mul_lt_iff₀ hR, mul_one]
  simp only [plate, mem_preimage, mem_ofPred_eq, h1, mem_ball_zero_iff, h2, PiLp.smul_apply,
    smul_eq_mul, mem_Ioo, e1, ← mul_neg, mul_lt_mul_iff_right₀ hR']

lemma energy3d_dil {ψ : ℝ³ → ℝ³} (hψ : ContDiff ℝ ∞ ψ) (hR : 0 < R) {h : ℝ} (hh : 0 < h) :
    energy3d R h (grad (dil R ψ)) = ENNReal.ofReal (R ^ 2) * energy3d 1 (h / R) (grad ψ) := by
  have hR' := inv_pos.2 hR
  let T : ℝ³ ≃ᵐ ℝ³ := (Homeomorph.smul (Units.mk0 R⁻¹ hR'.ne')).toMeasurableEquiv
  have hT : (T : ℝ³ → ℝ³) = fun z ↦ R⁻¹ • z := rfl
  have h1 : ∫⁻ z in plate R h, ENNReal.ofReal (distSqSO3 (grad (dil R ψ) z)) =
      ENNReal.ofReal (R ^ 3) *
        ∫⁻ z in plate 1 (h / R), ENNReal.ofReal (distSqSO3 (grad ψ z)) := by
    simp only [grad_dil (hψ.differentiable (by simp)) hR.ne']
    rw [plate_dil hR, ← hT]
    refine (lintegral_map_equiv (μ := volume.restrict (T ⁻¹' plate 1 (h / R)))
      (fun z ↦ ENNReal.ofReal (distSqSO3 (grad ψ z))) T).symm.trans ?_
    rw [← T.restrict_map, hT, Measure.map_addHaar_smul volume hR'.ne', Measure.restrict_smul,
      lintegral_smul_measure, finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_pos (by positivity), smul_eq_mul]
  rw [energy3d, energy3d, h1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

end Confinement
