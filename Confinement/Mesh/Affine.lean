/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Interp
import Confinement.Mesh.Frame

/-!
# Affine pairs in a frame

[CM], Section 4.2. An affine pair in normalized coordinates, with the linear parts `g` and `A`,
corresponds to an affine pair in the original coordinates. The linear parts are `gOf` and `AOf`.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- An affine function is its own interpolation. -/
lemma aff_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Fin 3 → ℝ²}
    (hP : orient (P 0) (P 1) (P 2) ≠ 0) (v : Fin 3 → E) (g : ℝ² →L[ℝ] E)
    (h1 : v 1 = v 0 + g (P 1 - P 0)) (h2 : v 2 = v 0 + g (P 2 - P 0)) (z : ℝ²) :
    aff P v z = v 0 + g (z - P 0) := by
  have hv : ∀ k, v k = v 0 + g (P k - P 0) := by
    intro k
    fin_cases k
    · simp
    · exact h1
    · exact h2
  obtain ⟨e1, e2⟩ := sum_lam hP z
  have e3 : z - P 0 = ∑ k, lam P k z • (P k - P 0) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, e1, e2, one_smul]
  rw [aff, Finset.sum_congr rfl fun k _ ↦ by rw [hv k], e3, map_sum]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, e1, one_smul, map_smul]

namespace GFrame

/-- The rotation by a right angle, as a linear map. -/
noncomputable def Jl : ℝ² →L[ℝ] ℝ² := LinearMap.toContinuousLinearMap
  { toFun := J
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [J]; ring
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [J] }

lemma Jl_apply (z : ℝ²) : Jl z = J z := rfl

/-- The linear part of the scalar function in the original coordinates. -/
noncomputable def gOf (a : GFrame) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (g : ℝ² →L[ℝ] ℝ) : ℝ² →L[ℝ] ℝ :=
  a.D • (g ∘L (L.symm.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²)) + innerSL ℝ a.p

lemma gOf_apply (a : GFrame) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (g : ℝ² →L[ℝ] ℝ) (d : ℝ²) :
    a.gOf L g d = a.D * g (L.symm d) + ⟪a.p, d⟫ := rfl

/-- The linear part of the vector field in the original coordinates. -/
noncomputable def AOf (a : GFrame) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (g : ℝ² →L[ℝ] ℝ) (A : ℝ² →L[ℝ] ℝ²) :
    ℝ² →L[ℝ] ℝ² :=
  a.D ^ 2 • ((L.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²) ∘L A ∘L
    (L.symm.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²)) +
    (2 • a.gOf L g - innerSL ℝ a.p).smulRight a.p + a.w • Jl

lemma AOf_apply (a : GFrame) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (g : ℝ² →L[ℝ] ℝ) (A : ℝ² →L[ℝ] ℝ²) (d : ℝ²) :
    a.AOf L g A d =
    a.D ^ 2 • L (A (L.symm d)) + (2 * a.gOf L g d - ⟪a.p, d⟫) • a.p + a.w • J d := by
  have e : (2 • a.gOf L g - innerSL ℝ a.p) d = 2 * a.gOf L g d - ⟪a.p, d⟫ := by
    rw [_root_.sub_apply, _root_.smul_apply, two_nsmul, two_mul]
    rfl
  rw [← e]
  rfl

/-- **Exactness** does not depend on the frame. -/
lemma exact_of (a : GFrame) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) {g : ℝ² →L[ℝ] ℝ} {A : ℝ² →L[ℝ] ℝ²}
    (h : ∀ d, ⟪A d, d⟫ = g d ^ 2) (d : ℝ²) : ⟪a.AOf L g A d, d⟫ = a.gOf L g d ^ 2 := by
  have e1 : ⟪L (A (L.symm d)), d⟫ = g (L.symm d) ^ 2 := by
    rw [← h (L.symm d), ← L.inner_map_map (A (L.symm d)), L.apply_symm_apply]
  have e2 : ⟪J d, d⟫ = 0 := by
    rw [inner_two]
    simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [AOf_apply, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, e1, e2, gOf_apply]
  ring

/-- The values at two points `q`, `q'` in terms of the linear parts. -/
lemma of_values (a : GFrame) (hl : a.l ≠ 0) (hD : a.D ≠ 0) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) {g : ℝ² →L[ℝ] ℝ}
    {A : ℝ² →L[ℝ] ℝ²} {q q' u v v' : ℝ²} {f f' : ℝ} (hq : q' - q = a.l • L u)
    (h1 : g u = a.S q' f' - a.S q f) (h2 : A u = L.symm (a.T q' f' v' - a.T q f v)) :
    f' = f + a.gOf L g (q' - q) ∧ v' = v + a.AOf L g A (q' - q) := by
  have e0 : L.symm (q' - q) = a.l • u := by rw [hq, map_smul, L.symm_apply_apply]
  have e1 : f' = f + a.gOf L g (q' - q) := by
    rw [gOf_apply, e0, map_smul, h1, S, S, smul_eq_mul]
    have : ⟪a.p, q' - q⟫ = ⟪a.p, q' - a.x⟫ - ⟪a.p, q - a.x⟫ := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    rw [this]
    field_simp
    ring
  refine ⟨e1, ?_⟩
  have e2 : a.gOf L g (q' - q) = f' - f := by linarith
  have e3 : ⟪a.p, q' - q⟫ = ⟪a.p, q' - a.x⟫ - ⟪a.p, q - a.x⟫ := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have e4 : a.D ^ 2 • L (A (L.symm (q' - q))) = (a.l * a.D ^ 2) • (a.T q' f' v' - a.T q f v) := by
    rw [e0, map_smul, map_smul, h2, L.apply_symm_apply, smul_smul]
    congr 1
    ring
  rw [AOf_apply, e4, e2, e3]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, T_apply, smul_eq_mul]
  have e5 : J (q' - q) i = J (q' - a.x) i - J (q - a.x) i := by
    fin_cases i <;> simp [J]
  rw [e5]
  field_simp
  ring

/-- The normalized values of an affine pair. -/
lemma values_of (a : GFrame) (hl : a.l ≠ 0) (hD : a.D ≠ 0) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (g : ℝ² →L[ℝ] ℝ)
    (A : ℝ² →L[ℝ] ℝ²) (q q' v : ℝ²) (f : ℝ) :
    a.S q' (f + a.gOf L g (q' - q)) = a.S q f + a.l⁻¹ * g (L.symm (q' - q)) ∧
    a.T q' (f + a.gOf L g (q' - q)) (v + a.AOf L g A (q' - q)) =
      a.T q f v + a.l⁻¹ • L (A (L.symm (q' - q))) := by
  have e3 : ⟪a.p, q' - q⟫ = ⟪a.p, q' - a.x⟫ - ⟪a.p, q - a.x⟫ := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  constructor
  · rw [gOf_apply, S, S, e3]
    field_simp
    ring
  · rw [AOf_apply]
    generalize a.gOf L g (q' - q) = r
    generalize L (A (L.symm (q' - q))) = w
    rw [e3]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, T_apply, smul_eq_mul]
    have e5 : J (q' - q) i = J (q' - a.x) i - J (q - a.x) i := by
      fin_cases i <;> simp [J]
    rw [e5]
    field_simp
    ring

/-- The difference of two pairs at a point, in normalized coordinates. -/
lemma sub_values (a : GFrame) (hl : a.l ≠ 0) (hD : a.D ≠ 0) (q v v' : ℝ²) (f f' : ℝ) :
    f' - f = a.l * a.D * (a.S q f' - a.S q f) ∧
    v' - v - (2 * (f' - f)) • a.p = (a.l * a.D ^ 2) • (a.T q f' v' - a.T q f v) := by
  constructor
  · rw [S, S]
    field_simp
    ring
  · ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, T_apply, smul_eq_mul]
    field_simp
    ring

/-- The bounds for the linear parts, in the gauge of the frame. -/
lemma norm_gOf (a : GFrame) (hD : 0 ≤ a.D) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (g : ℝ² →L[ℝ] ℝ) :
    ‖a.gOf L g - innerSL ℝ a.p‖ ≤ a.D * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
  rw [_root_.sub_apply, gOf_apply]
  change ‖a.D * g (L.symm d) + ⟪a.p, d⟫ - ⟪a.p, d⟫‖ ≤ _
  rw [add_sub_cancel_right, norm_mul, Real.norm_of_nonneg hD, mul_assoc]
  have := g.le_opNorm (L.symm d)
  rw [L.symm.norm_map] at this
  gcongr

end GFrame

end Confinement
