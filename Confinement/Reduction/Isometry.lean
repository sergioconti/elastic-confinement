/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.Diffeo
import Confinement.Reduction.Energy

/-!
# Almost isometric periodic maps

[CM], Section 2.2. Let `(f, v)` be a smooth pair, `X(q) = (q + v(q)) / 2`,
`Y(q) = ((q - v(q)) / 2, f(q))` and `U = Y ∘ X⁻¹`. Then `(DX)ᵀ (Id - g[U] ∘ X) DX` is the defect of
`(f, v)`. We bound `g[U] - Id` and `D²U` in terms of the pair. We do this for smooth pairs, so no
chain rule for weak derivatives is needed.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The change of variables `X(q) = (q + v(q)) / 2`. -/
noncomputable def chX (v : ℝ² → ℝ²) (q : ℝ²) : ℝ² := (1 / 2 : ℝ) • (q + v q)

/-- The embedding `ℝ² → ℝ³`. -/
noncomputable def incl : ℝ² →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ !₂[q 0, q 1, 0]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }

/-- The vertical unit vector. -/
noncomputable def e3 : ℝ³ := !₂[0, 0, 1]

/-- The map `Y(q) = ((q - v(q)) / 2, f(q))`. -/
noncomputable def chY (f : ℝ² → ℝ) (v : ℝ² → ℝ²) (q : ℝ²) : ℝ³ :=
  incl ((1 / 2 : ℝ) • (q - v q)) + f q • e3

lemma inner_split (a b : ℝ²) (s t : ℝ) :
    ⟪incl a + s • e3, incl b + t • e3⟫ = ⟪a, b⟫ + s * t := by
  simp [incl, e3, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

lemma norm_split_sq (a : ℝ²) (s : ℝ) : ‖incl a + s • e3‖ ^ 2 = ‖a‖ ^ 2 + s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_split, real_inner_self_eq_norm_sq, sq s]

namespace IsSmoothPair

variable {C σ α : ℝ} {f : ℝ² → ℝ} {v : ℝ² → ℝ²}

lemma smooth_X (h : IsSmoothPair C σ α f v) : ContDiff ℝ ∞ (chX v) := by
  have := h.smooth_v
  unfold chX
  fun_prop

lemma smooth_Y (h : IsSmoothPair C σ α f v) : ContDiff ℝ ∞ (chY f v) := by
  have := h.smooth_v
  have := h.smooth_f
  unfold chY
  fun_prop

lemma fderiv_X (h : IsSmoothPair C σ α f v) (q a : ℝ²) :
    fderiv ℝ (chX v) q a = (1 / 2 : ℝ) • (a + fderiv ℝ v q a) := by
  have hv := (h.smooth_v.differentiable (by simp) q).hasFDerivAt
  have h1 := (((hasFDerivAt_id q).add hv).const_smul (1 / 2 : ℝ)).fderiv
  exact congrArg (fun T ↦ T a) h1

lemma fderiv_Y (h : IsSmoothPair C σ α f v) (q a : ℝ²) :
    fderiv ℝ (chY f v) q a =
      incl ((1 / 2 : ℝ) • (a - fderiv ℝ v q a)) + fderiv ℝ f q a • e3 := by
  have hv := (h.smooth_v.differentiable (by simp) q).hasFDerivAt
  have hf := (h.smooth_f.differentiable (by simp) q).hasFDerivAt
  have h1 := ((incl.hasFDerivAt.comp q (((hasFDerivAt_id q).sub hv).const_smul (1 / 2 : ℝ))).add
    (hf.smul_const e3)).fderiv
  exact congrArg (fun T ↦ T a) h1

lemma hess_X (h : IsSmoothPair C σ α f v) (q a b : ℝ²) :
    fderiv ℝ (fderiv ℝ (chX v)) q a b = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ v) q a b := by
  rw [fderiv_fderiv_apply h.smooth_X, funext fun y ↦ h.fderiv_X y b]
  have hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y b) q :=
    ((h.smooth_v.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable
      (by simp) q
  have h1 := ((hd.hasFDerivAt.const_add b).const_smul (1 / 2 : ℝ)).fderiv
  rw [fderiv_fderiv_apply h.smooth_v]
  exact congrArg (fun T ↦ T a) h1

lemma hess_Y (h : IsSmoothPair C σ α f v) (q a b : ℝ²) :
    fderiv ℝ (fderiv ℝ (chY f v)) q a b =
      incl (-(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ v) q a b) + fderiv ℝ (fderiv ℝ f) q a b • e3 := by
  rw [fderiv_fderiv_apply h.smooth_Y, funext fun y ↦ h.fderiv_Y y b]
  have hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y b) q :=
    ((h.smooth_v.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable
      (by simp) q
  have hf : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y b) q :=
    ((h.smooth_f.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable
      (by simp) q
  have h1 := ((incl.hasFDerivAt.comp q ((hd.hasFDerivAt.const_sub b).const_smul (1 / 2 : ℝ))).add
    (hf.hasFDerivAt.smul_const e3)).fderiv
  rw [fderiv_fderiv_apply h.smooth_v, fderiv_fderiv_apply h.smooth_f]
  refine (congrArg (fun T ↦ T a) h1).trans ?_
  simp

/-- The identity `(DX)ᵀ DX - (DY)ᵀ DY = S(f, v)`. -/
lemma inner_XY (h : IsSmoothPair C σ α f v) (q a b : ℝ²) :
    ⟪fderiv ℝ (chX v) q a, fderiv ℝ (chX v) q b⟫ -
        ⟪fderiv ℝ (chY f v) q a, fderiv ℝ (chY f v) q b⟫ =
      ∑ k, ∑ m, a k * b m * defect f v q k m := by
  rw [h.fderiv_X, h.fderiv_X, h.fderiv_Y, h.fderiv_Y, inner_split, clm_basis (fderiv ℝ v q) a,
    clm_basis (fderiv ℝ v q) b, clm_basis (fderiv ℝ f q) a, clm_basis (fderiv ℝ f q) b]
  simp only [Fin.sum_univ_two, PiLp.inner_apply, defect, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma mono_X (h : IsSmoothPair C σ α f v) (q d : ℝ²) :
    ‖d‖ ^ 2 / 2 ≤ ⟪fderiv ℝ (chX v) q d, d⟫ := by
  rw [h.fderiv_X, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
  have := (sq_nonneg _).trans (h.short q d)
  linarith

lemma norm_fderiv_X (h : IsSmoothPair C σ α f v) (q : ℝ²) : ‖fderiv ℝ (chX v) q‖ ≤ 1 + C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.grad_v q)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  rw [h.fderiv_X, norm_smul]
  have h1 := (norm_add_le a (fderiv ℝ v q a)).trans
    (add_le_add_right ((fderiv ℝ v q).le_of_opNorm_le (h.grad_v q) a) _)
  have h2 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [h2]
  have : 0 ≤ C * ‖a‖ := by positivity
  linarith [norm_nonneg a]

/-- `DY` is bounded by `DX`, since the pair is short. -/
lemma norm_Y_le_X (h : IsSmoothPair C σ α f v) (q a : ℝ²) :
    ‖fderiv ℝ (chY f v) q a‖ ≤ ‖fderiv ℝ (chX v) q a‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h.fderiv_X, h.fderiv_Y, norm_split_sq, norm_smul, norm_smul, mul_pow, mul_pow,
    norm_add_sq_real, norm_sub_sq_real, real_inner_comm]
  have h1 := h.short q a
  have h2 : ‖(1 / 2 : ℝ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [h2]
  linarith

/-- The map `U = Y ∘ X⁻¹`, where `Z = X⁻¹`. -/
theorem exists_Z (h : IsSmoothPair C σ α f v) :
    ∃ Z : ℝ² → ℝ², ContDiff ℝ ∞ Z ∧ (∀ q, Z (chX v q) = q) ∧ ∀ x, chX v (Z x) = x :=
  exists_inverse h.smooth_X h.norm_fderiv_X h.mono_X

end IsSmoothPair

end Confinement
