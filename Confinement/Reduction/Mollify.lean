/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.Differences
import Confinement.Reduction.Levels

/-!
# Mollification of functions with derivatives in weak `L²`

[CM], Lemma 2.2, on the unit cell, with a different proof. We only use the bound for the differences
in `Confinement/Reduction/Differences.lean`. For a bounded function `g` with this property, and
`g_σ = φ_σ ⋆ g`, we show that `∫ |Dg_σ|² ≤ C (1 + log (1/σ))`, and for two such functions that
`∫ |(f g)_σ - f_σ g_σ|² ≤ C σ²`.
-/

open MeasureTheory Set Filter Topology Sobolev
open scoped ENNReal NNReal Convolution

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### The kernel -/

/-- A smooth bump function supported in the unit ball. -/
private noncomputable def bump : ContDiffBump (0 : ℝ²) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The mollifier: smooth, even, nonnegative, with integral one, supported in the unit ball. -/
noncomputable def eta : ℝ² → ℝ := bump.normed volume

lemma eta_nonneg (y : ℝ²) : 0 ≤ eta y := bump.nonneg_normed y
lemma contDiff_eta : ContDiff ℝ (⊤ : ℕ∞) eta := bump.contDiff_normed
lemma hasCompactSupport_eta : HasCompactSupport eta := bump.hasCompactSupport_normed
lemma integral_eta : ∫ y, eta y = 1 := bump.integral_normed
lemma integrable_eta : Integrable eta := bump.integrable_normed
lemma eta_neg (y : ℝ²) : eta (-y) = eta y := bump.normed_neg y

lemma eta_eq_zero {y : ℝ²} (hy : y ∉ Metric.ball (0 : ℝ²) 1) : eta y = 0 := by
  by_contra h
  have : y ∈ Function.support (bump.normed volume) := h
  rw [bump.support_normed_eq] at this
  exact hy this

/-- The mollifier at scale `σ`. -/
noncomputable def ker (σ : ℝ) (x : ℝ²) : ℝ := (σ ^ 2)⁻¹ * eta (σ⁻¹ • x)

lemma contDiff_ker (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ker σ) :=
  contDiff_const.mul (contDiff_eta.comp (contDiff_const_smul _))

lemma hasCompactSupport_ker {σ : ℝ} (hσ : 0 < σ) : HasCompactSupport (ker σ) :=
  HasCompactSupport.mul_left
    (hasCompactSupport_eta.comp_homeomorph (Homeomorph.smulOfNeZero σ⁻¹ (inv_ne_zero hσ.ne')))

/-- The mollification `φ_σ ⋆ g`. -/
noncomputable def mol (σ : ℝ) (g : ℝ² → ℝ) : ℝ² → ℝ :=
  ker σ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

lemma contDiff_mol {σ : ℝ} (hσ : 0 < σ) {g : ℝ² → ℝ} (hg : LocallyIntegrable g) :
    ContDiff ℝ (⊤ : ℕ∞) (mol σ g) :=
  (hasCompactSupport_ker hσ).contDiff_convolution_left _ (contDiff_ker σ) hg

private lemma integral_scale {σ : ℝ} (hσ : 0 < σ) (f : ℝ² → ℝ) :
    ∫ t, (σ ^ 2)⁻¹ * f (σ⁻¹ • t) = ∫ y, f y := by
  rw [integral_const_mul, Measure.integral_comp_inv_smul]
  simp [abs_of_pos hσ, hσ.ne']

lemma mol_eq {σ : ℝ} (hσ : 0 < σ) (g : ℝ² → ℝ) (x : ℝ²) :
    mol σ g x = ∫ y, eta y * g (x - σ • y) := by
  have h := integral_scale hσ fun y ↦ eta y * g (x - σ • y)
  rw [← h, mol, convolution]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ker, smul_smul,
    mul_inv_cancel₀ hσ.ne', one_smul]
  ring

/-- The derivatives of the mollification, in terms of the function. -/
lemma pd_mol_eq' {σ : ℝ} (hσ : 0 < σ) {g : ℝ² → ℝ} (hg : LocallyIntegrable g) (i : Fin 2)
    (x : ℝ²) : fderiv ℝ (mol σ g) x (EuclideanSpace.single i 1) =
      σ⁻¹ * ∫ y, fderiv ℝ eta y (EuclideanSpace.single i 1) * g (x - σ • y) := by
  have h0 := pdC_convolution_left ((contDiff_ker σ).of_le (by simp)) (hasCompactSupport_ker hσ)
    hg i x
  rw [pdC_apply] at h0
  have h1 : ∀ t, pdC i (ker σ) t =
      (σ ^ 2)⁻¹ * (σ⁻¹ * fderiv ℝ eta (σ⁻¹ • t) (EuclideanSpace.single i 1)) := by
    intro t
    have hd : DifferentiableAt ℝ eta (σ⁻¹ • t) := contDiff_eta.differentiable (by simp) _
    have h2 := (hd.hasFDerivAt.comp t ((hasFDerivAt_id t).const_smul σ⁻¹)).const_mul (σ ^ 2)⁻¹
    have h3 : fderiv ℝ (ker σ) t = _ := h2.fderiv
    rw [pdC_apply, h3]
    simp
  have h := integral_scale hσ fun y ↦
    σ⁻¹ * (fderiv ℝ eta y (EuclideanSpace.single i 1) * g (x - σ • y))
  rw [mol, h0, ← integral_const_mul, ← h, convolution]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, h1, smul_smul,
    mul_inv_cancel₀ hσ.ne', one_smul]
  ring

lemma mol_const {σ : ℝ} (hσ : 0 < σ) (c : ℝ) : mol σ (fun _ ↦ c) = fun _ ↦ c := by
  ext x
  rw [mol_eq hσ, integral_mul_const, integral_eta, one_mul]

lemma integral_pd_eta (i : Fin 2) :
    ∫ y, fderiv ℝ eta y (EuclideanSpace.single i 1) = 0 := by
  have h := pd_mol_eq' one_pos (g := fun _ ↦ 1) (locallyIntegrable_const _) i 0
  rw [mol_const one_pos] at h
  simpa using h.symm

lemma pd_eta_eq_zero {y : ℝ²} (hy : y ∉ Metric.ball (0 : ℝ²) 1) : fderiv ℝ eta y = 0 := by
  refine IsLocalMin.fderiv_eq_zero (.of_forall fun x ↦ ?_)
  rw [eta_eq_zero hy]
  exact eta_nonneg x

lemma continuous_pd_eta (i : Fin 2) :
    Continuous fun y ↦ fderiv ℝ eta y (EuclideanSpace.single i 1) :=
  (contDiff_eta.continuous_fderiv (by simp)).clm_apply continuous_const

lemma hasCompactSupport_pd_eta (i : Fin 2) :
    HasCompactSupport fun y ↦ fderiv ℝ eta y (EuclideanSpace.single i 1) :=
  hasCompactSupport_eta.fderiv_apply (𝕜 := ℝ) _

/-- The derivatives of a mollification of `u` are the mollifications of the weak derivatives. -/
lemma pd_mol {σ : ℝ} (hσ : 0 < σ) {u g : ℝ² → ℝ} {i : Fin 2} (hu : LocallyIntegrable u)
    (hw : DeGiorgi.HasWeakPartialDeriv i g u univ) (x : ℝ²) :
    fderiv ℝ (mol σ u) x (EuclideanSpace.single i 1) = mol σ g x :=
  congrFun (pdC_convolution_eq_of_hasWeakPartialDeriv (contDiff_ker σ)
    (hasCompactSupport_ker hσ) hu hw) x

end Confinement
