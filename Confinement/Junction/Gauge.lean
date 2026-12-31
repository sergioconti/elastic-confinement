/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Offset

/-!
# The group of the changes of gauge

[CM], Section 6.4. An affine exact pair `Aff` acts on all pairs as a change of gauge. The changes of
gauge can be composed (`Aff.comp`), and we can change the base point (`Aff.at`), the units
(`Aff.unit`) and the orientation (`Aff.turn`).
-/

open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- An affine exact pair: slope, value of the scalar, infinitesimal rotation and value of the vector
at the base point. -/
@[ext] structure Aff where
  p : ℝ²
  c : ℝ
  ω : ℝ
  b : ℝ²

/-- The point with coordinates `x` in the orthonormal basis `t`, `J t`. -/
def un (t x : ℝ²) : ℝ² := x 0 • t + x 1 • J t

/-- The coordinates in the orthonormal basis `t`, `J t`. -/
noncomputable def fr (t y : ℝ²) : ℝ² := !₂[⟪t, y⟫, ⟪J t, y⟫]

lemma unit_two {t : ℝ²} (ht : ‖t‖ = 1) : t 0 * t 0 + t 1 * t 1 = 1 := by
  rw [← inner_two, real_inner_self_eq_norm_sq, ht, one_pow]

lemma fr_un {t : ℝ²} (ht : ‖t‖ = 1) (x : ℝ²) : fr t (un t x) = x := by
  have h := unit_two ht
  ext i
  simp only [fr, un, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J]
  · linear_combination x 0 * h
  · linear_combination x 1 * h

lemma un_fr {t : ℝ²} (ht : ‖t‖ = 1) (y : ℝ²) : un t (fr t y) = y := by
  have h := unit_two ht
  ext i
  simp only [fr, un, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J]
  · linear_combination y 0 * h
  · linear_combination y 1 * h

lemma norm_un {t : ℝ²} (ht : ‖t‖ = 1) (x : ℝ²) : ‖un t x‖ = ‖x‖ := by
  have h := unit_two ht
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_two, inner_two]
  simp only [un, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * h

lemma norm_fr {t : ℝ²} (ht : ‖t‖ = 1) (y : ℝ²) : ‖fr t y‖ = ‖y‖ := by rw [← norm_un ht, un_fr ht]

lemma un_smul (t : ℝ²) (a : ℝ) (x : ℝ²) : un t (a • x) = a • un t x := by
  simp only [un, PiLp.smul_apply, smul_eq_mul]
  module

lemma fr_smul (t : ℝ²) (a : ℝ) (x : ℝ²) : fr t (a • x) = a • fr t x := by
  ext i
  fin_cases i <;> simp [fr, real_inner_smul_right]

lemma fr_add (t x y : ℝ²) : fr t (x + y) = fr t x + fr t y := by
  ext i
  fin_cases i <;> simp [fr, inner_add_right]

lemma fr_sub (t x y : ℝ²) : fr t (x - y) = fr t x - fr t y := by
  ext i
  fin_cases i <;> simp [fr, inner_sub_right]

lemma norm_J (z : ℝ²) : ‖J z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  congr 1
  simp [J, add_comm]

namespace Aff

noncomputable def g (γ : Aff) (y : ℝ²) : ℝ := γ.c + ⟪γ.p, y⟫
noncomputable def v (γ : Aff) (y : ℝ²) : ℝ² := γ.b + ⟪γ.p, y⟫ • γ.p + γ.ω • J y

/-- The scalar and the vector after the change of gauge. Here `g₀`, `v₀` are the given values at the
point `y`. -/
noncomputable def G (γ : Aff) (g₀ : ℝ) (y : ℝ²) : ℝ := g₀ + γ.g y
noncomputable def V (γ : Aff) (g₀ : ℝ) (v₀ y : ℝ²) : ℝ² := v₀ + (2 * g₀) • γ.p + γ.v y

/-- The composition: first `β`, then `γ`. -/
noncomputable def comp (γ β : Aff) : Aff :=
  ⟨γ.p + β.p, γ.c + β.c, γ.ω + β.ω + (β.p 0 * γ.p 1 - β.p 1 * γ.p 0), γ.b + β.b + (2 * β.c) • γ.p⟩

instance : Zero Aff := ⟨⟨0, 0, 0, 0⟩⟩

@[simp] lemma zero_p : (0 : Aff).p = 0 := rfl
@[simp] lemma zero_c : (0 : Aff).c = 0 := rfl
@[simp] lemma zero_ω : (0 : Aff).ω = 0 := rfl
@[simp] lemma zero_b : (0 : Aff).b = 0 := rfl

lemma G_zero (g₀ : ℝ) (y : ℝ²) : (0 : Aff).G g₀ y = g₀ := by simp [G, g]
lemma V_zero (g₀ : ℝ) (v₀ y : ℝ²) : (0 : Aff).V g₀ v₀ y = v₀ := by simp [V, v]

lemma comp_zero (γ : Aff) : γ.comp 0 = γ := by
  ext i <;> simp [comp]

/-- **The composition of two changes of gauge.** -/
theorem comp_eq (γ β : Aff) (g₀ : ℝ) (v₀ y : ℝ²) : (γ.comp β).G g₀ y = γ.G (β.G g₀ y) y ∧
    (γ.comp β).V g₀ v₀ y = γ.V (β.G g₀ y) (β.V g₀ v₀ y) y := by
  constructor
  · simp only [G, g, comp, inner_two, PiLp.add_apply]
    ring
  · ext i
    simp only [G, V, g, v, comp, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring

/-- The same pair with the base point moved by `z`. -/
noncomputable def «at» (γ : Aff) (z : ℝ²) : Aff := ⟨γ.p, γ.g z, γ.ω, γ.v z⟩

theorem at_eq (γ : Aff) (z : ℝ²) (g₀ : ℝ)
    (v₀ y : ℝ²) : (γ.at z).G g₀ y = γ.G g₀ (z + y) ∧ (γ.at z).V g₀ v₀ y = γ.V g₀ v₀ (z + y) := by
  constructor
  · simp only [G, g, «at», inner_add_right]
    ring
  · ext i
    simp only [V, v, «at», inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring

lemma at_comp (γ β : Aff) (z : ℝ²) : (γ.comp β).at z = (γ.at z).comp (β.at z) := by
  ext i
  · rfl
  · simp only [«at», comp, g, inner_add_left]
    ring
  · rfl
  · simp only [«at», comp, g, v, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring

/-- The same pair in other units: `l`, `h`, `u` are the units of length, of the scalar and of the
vector. -/
noncomputable def unit (γ : Aff) (l h u : ℝ) : Aff :=
  ⟨(l / h) • γ.p, γ.c / h, γ.ω * l / u, u⁻¹ • γ.b⟩

theorem unit_eq (γ : Aff) {l h u : ℝ} (hl : 0 < l) (hh : 0 < h) (hu : 0 < u) (H : h ^ 2 = l * u)
    (g₀ : ℝ) (v₀ y : ℝ²) : γ.G (h * g₀) (l • y) = h * (γ.unit l h u).G g₀ y ∧
    γ.V (h * g₀) (u • v₀) (l • y) = u • (γ.unit l h u).V g₀ v₀ y := by
  have e : u * (l / h * (l / h)) = l := by
    field_simp
    linarith
  have e2 : u * (l / h) = h := by
    field_simp
    linarith
  constructor
  · simp only [G, g, unit, inner_two, PiLp.smul_apply, smul_eq_mul]
    field_simp
  · obtain ⟨m, hm⟩ : ∃ m, m = l / h := ⟨_, rfl⟩
    have e3 : u * (γ.ω * l / u) = γ.ω * l := by field_simp
    have e4 : ∀ x : ℝ, u * (u⁻¹ * x) = x := fun x ↦ mul_inv_cancel_left₀ hu.ne' x
    rw [← hm] at e e2
    ext i
    simp only [V, v, unit, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← hm]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul]
    · linear_combination -(γ.p 0 * y 0 + γ.p 1 * y 1) * γ.p 0 * e - 2 * g₀ * γ.p 0 * e2 + y 1 * e3 -
        e4 (γ.b 0)
    · linear_combination -(γ.p 0 * y 0 + γ.p 1 * y 1) * γ.p 1 * e - 2 * g₀ * γ.p 1 * e2 - y 0 * e3 -
        e4 (γ.b 1)

/-- The same pair in the coordinates of the basis `t`, `J t`. -/
noncomputable def turn (t : ℝ²) (γ : Aff) : Aff := ⟨un t γ.p, γ.c, γ.ω, un t γ.b⟩

theorem turn_eq {t : ℝ²} (ht : ‖t‖ = 1) (γ : Aff) (g₀ : ℝ) (v₀ y : ℝ²) : γ.G g₀ (fr t y) =
    (γ.turn t).G g₀ y ∧ un t (γ.V g₀ v₀ (fr t y)) = (γ.turn t).V g₀ (un t v₀) y := by
  have h := unit_two ht
  constructor
  · simp only [G, g, turn, un, fr, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, J]
    ring
  · ext i
    simp only [V, v, turn, un, fr, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, J]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination -γ.ω * y 1 * h
    · linear_combination γ.ω * y 0 * h

/-- The slope of the crease on one side: the pair `(d y₁, d² y₁ e₁)`. -/
noncomputable def tilt (d : ℝ) (n : ℝ²) : Aff := ⟨d • n, 0, 0, 0⟩

end Aff

end Confinement
