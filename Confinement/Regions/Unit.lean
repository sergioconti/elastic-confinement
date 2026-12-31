/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.End
import Confinement.Filling.Germ

/-!
# A pair in the units of the junction

[CM], Section 7.2. The pair in a junction is constructed in the frame of the junction. In the
coordinates of the domain the point is `O + Λ X`, the scalar and the vector have the units `H` and
`U`, and an affine exact pair `γ` is added. This file contains the change of variables `jG`, `jV`
with the derivative `jD`, and its inverse `kG`, `kV`.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Aff

variable (γ : Aff) (O : ℝ²) (Λ H U : ℝ)

/-- The coordinates in the frame of the junction. -/
noncomputable def cX (z : ℝ²) : ℝ² := Λ⁻¹ • (z - O)

noncomputable def jG (f : ℝ² → ℝ) (z : ℝ²) : ℝ := γ.G (H * f (cX O Λ z)) (z - O)
noncomputable def jV (f : ℝ² → ℝ) (w : ℝ² → ℝ²) (z : ℝ²) : ℝ² :=
  γ.V (H * f (cX O Λ z)) (U • w (cX O Λ z)) (z - O)
noncomputable def jD (D : ℝ² → ℝ² →L[ℝ] ℝ) (z : ℝ²) : ℝ² →L[ℝ] ℝ :=
  (H * Λ⁻¹) • D (cX O Λ z) + innerSL ℝ γ.p

/-- A pair in the coordinates of the domain, seen from the junction. -/
noncomputable def kG (g : ℝ² → ℝ) (X : ℝ²) : ℝ := H⁻¹ * (g (O + Λ • X) - γ.g (Λ • X))
noncomputable def kV (g : ℝ² → ℝ) (v : ℝ² → ℝ²) (X : ℝ²) : ℝ² :=
  U⁻¹ • (v (O + Λ • X) - (2 * (H * kG γ O Λ H g X)) • γ.p - γ.v (Λ • X))

variable {γ O Λ H U} (hΛ : Λ ≠ 0) (hH : H ≠ 0) (hU : U ≠ 0)

include hΛ in
lemma cX_pt (X : ℝ²) : cX O Λ (O + Λ • X) = X ∧ O + Λ • cX O Λ X = X := by
  constructor
  · rw [cX, add_sub_cancel_left, inv_smul_smul₀ hΛ]
  · rw [cX, smul_inv_smul₀ hΛ, add_sub_cancel]

include hH hU in
/-- The values of `kG`, `kV` are the ones of `InFrame`. -/
lemma k_val {g : ℝ² → ℝ} {v : ℝ² → ℝ²} {X : ℝ²} {a : ℝ} {b : ℝ²}
    (h1 : g (O + Λ • X) = γ.G (H * a) (Λ • X)) (h2 : v (O + Λ • X) = γ.V (H * a) (U • b) (Λ • X)) :
    kG γ O Λ H g X = a ∧ kV γ O Λ H U g v X = b := by
  have e : kG γ O Λ H g X = a := by
    rw [kG, h1, G, add_sub_cancel_right, inv_mul_cancel_left₀ hH]
  refine ⟨e, ?_⟩
  rw [kV, e, h2, V, show U • b + (2 * (H * a)) • γ.p + γ.v (Λ • X) - (2 * (H * a)) • γ.p -
    γ.v (Λ • X) = U • b by abel, inv_smul_smul₀ hU]

include hΛ hH hU in lemma j_k (g : ℝ² → ℝ) (v : ℝ² → ℝ²) (z : ℝ²) :
    jG γ O Λ H (kG γ O Λ H g) z = g z ∧ jV γ O Λ H U (kG γ O Λ H g) (kV γ O Λ H U g v) z = v z := by
  have e : Λ • cX O Λ z = z - O := by rw [cX, smul_inv_smul₀ hΛ]
  have e1 : H * kG γ O Λ H g (cX O Λ z) = g z - γ.g (z - O) := by
    rw [kG, mul_inv_cancel_left₀ hH, e, add_sub_cancel]
  constructor
  · rw [jG, G, e1, sub_add_cancel]
  · rw [jV, V, kV, smul_inv_smul₀ hU, e1, e, add_sub_cancel]
    abel

lemma j_congr {f f' : ℝ² → ℝ} {w w' : ℝ² → ℝ²} {D D' : ℝ² → ℝ² →L[ℝ] ℝ} {z : ℝ²}
    (h1 : f (cX O Λ z) = f' (cX O Λ z)) (h2 : w (cX O Λ z) = w' (cX O Λ z))
    (h3 : D (cX O Λ z) = D' (cX O Λ z)) : jG γ O Λ H f z = jG γ O Λ H f' z ∧
    jV γ O Λ H U f w z = jV γ O Λ H U f' w' z ∧ jD γ O Λ H D z = jD γ O Λ H D' z := by
  simp only [jG, jV, jD, h1, h2, h3, and_self]

lemma g_deriv (γ : Aff) (O z : ℝ²) : HasFDerivAt (fun z ↦ γ.g (z - O)) (innerSL ℝ γ.p) z := by
  have h1 : HasFDerivAt (fun z : ℝ² ↦ z - O) (ContinuousLinearMap.id ℝ ℝ²) z :=
    (hasFDerivAt_id z).sub_const O
  have h2 : HasFDerivAt (fun y : ℝ² ↦ γ.c + innerSL ℝ γ.p y) (innerSL ℝ γ.p) (z - O) :=
    (innerSL ℝ γ.p).hasFDerivAt.const_add γ.c
  exact h2.comp z h1

lemma cX_deriv (z : ℝ²) : HasFDerivAt (cX O Λ) (Λ⁻¹ • ContinuousLinearMap.id ℝ ℝ²) z :=
  ((hasFDerivAt_id z).sub_const O).const_smul Λ⁻¹

/-- **The derivative** in the coordinates of the domain. -/
lemma jG_deriv {f : ℝ² → ℝ} {D : ℝ² → ℝ² →L[ℝ] ℝ} {S T : Set ℝ²} {z : ℝ²}
    (h : HasFDerivWithinAt f (D (cX O Λ z)) S (cX O Λ z)) (hT : MapsTo (cX O Λ) T S) :
    HasFDerivWithinAt (jG γ O Λ H f) (jD γ O Λ H D z) T z := by
  have h1 := (h.comp z (cX_deriv z).hasFDerivWithinAt hT).const_mul H
  have h2 := h1.add (g_deriv γ O z).hasFDerivWithinAt
  refine h2.congr_fderiv ?_
  rw [jD]
  ext d
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, map_smul]
  ring

/-- A pair which is differentiable in the domain is differentiable in the frame of the junction. -/
lemma kG_diff {g : ℝ² → ℝ} {X : ℝ²} (h : DifferentiableAt ℝ g (O + Λ • X)) :
    HasFDerivAt (kG γ O Λ H g) (H⁻¹ • (Λ • fderiv ℝ g (O + Λ • X) - Λ • innerSL ℝ γ.p)) X := by
  have h1 : HasFDerivAt (fun X : ℝ² ↦ O + Λ • X) (Λ • ContinuousLinearMap.id ℝ ℝ²) X :=
    ((hasFDerivAt_id X).const_smul Λ).const_add O
  have h2 := h.hasFDerivAt.comp X h1
  have h3 : HasFDerivAt (fun X : ℝ² ↦ γ.g (Λ • X)) (Λ • innerSL ℝ γ.p) X := by
    have := (g_deriv γ O (O + Λ • X)).comp X h1
    simp only [Function.comp_def, add_sub_cancel_left] at this
    refine this.congr_fderiv ?_
    ext d
    simp
  refine ((h2.sub h3).const_mul H⁻¹).congr_fderiv ?_
  ext d
  simp

/-- If the derivative is continuous, the same holds in the frame of the junction. -/
lemma kG_cont {g : ℝ² → ℝ} {X : ℝ²} (h : ∀ᶠ z in 𝓝 (O + Λ • X), DifferentiableAt ℝ g z)
    (hc : ContinuousAt (fderiv ℝ g) (O + Λ • X)) :
    DifferentiableAt ℝ (kG γ O Λ H g) X ∧ ContinuousAt (fderiv ℝ (kG γ O Λ H g)) X := by
  have c1 : Continuous fun X : ℝ² ↦ O + Λ • X := by fun_prop
  refine ⟨(kG_diff h.self_of_nhds).differentiableAt, ?_⟩
  have h1 : fderiv ℝ (kG γ O Λ H g) =ᶠ[𝓝 X]
      fun X ↦ H⁻¹ • (Λ • fderiv ℝ g (O + Λ • X) - Λ • innerSL ℝ γ.p) := by
    filter_upwards [c1.continuousAt.eventually h] with Y hY using (kG_diff hY).fderiv
  have h2 : ContinuousAt (fun X ↦ fderiv ℝ g (O + Λ • X)) X :=
    ContinuousAt.comp (f := fun X : ℝ² ↦ O + Λ • X) hc c1.continuousAt
  exact (((h2.const_smul Λ).sub continuousAt_const).const_smul H⁻¹).congr h1.symm

include hΛ hH in
/-- The derivatives in the two frames. -/
lemma jD_k {g : ℝ² → ℝ} {z : ℝ²} (h : DifferentiableAt ℝ g z) :
    jD γ O Λ H (fderiv ℝ (kG γ O Λ H g)) z = fderiv ℝ g z := by
  have e : O + Λ • cX O Λ z = z := (cX_pt hΛ z).2
  have h1 := (kG_diff (γ := γ) (H := H) (O := O) (X := cX O Λ z) (by rwa [e])).fderiv
  rw [e] at h1
  rw [jD, h1]
  ext d
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
  field_simp
  ring

/-- The Lipschitz constant of the derivative. -/
lemma jD_lip (hΛ' : 0 < Λ) (hH' : 0 < H) {D : ℝ² → ℝ² →L[ℝ] ℝ} {K : ℝ} {z z' : ℝ²}
    (h : ‖D (cX O Λ z) - D (cX O Λ z')‖ ≤ K * ‖cX O Λ z - cX O Λ z'‖) :
    ‖jD γ O Λ H D z - jD γ O Λ H D z'‖ ≤ H / Λ ^ 2 * K * ‖z - z'‖ := by
  have e1 : jD γ O Λ H D z - jD γ O Λ H D z' = (H * Λ⁻¹) • (D (cX O Λ z) - D (cX O Λ z')) := by
    rw [jD, jD, add_sub_add_right_eq_sub, smul_sub]
  have e2 : cX O Λ z - cX O Λ z' = Λ⁻¹ • (z - z') := by
    rw [cX, cX, ← smul_sub, sub_sub_sub_cancel_right]
  rw [e2, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  rw [e1, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ H * Λ⁻¹ * (K * (Λ⁻¹ * ‖z - z'‖)) := by gcongr
    _ = _ := by ring

end Aff

end Confinement
