/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Aligning the constant terms

[CM], Section 6.2. The linear change of coordinates (6.6) in the lifted graph `(x, y, g, v₁, v₂)`
preserves the quadratic form `dx dv₁ + dy dv₂ - dg²`. It removes the constant terms, up to an error
of higher order, in the pair on the right of a crease.
-/

namespace Confinement.Lift

/-- The new first coordinate, [CM], (6.6). -/
noncomputable def X (a c x y g v₁ : ℝ) : ℝ := x + a * y - c * g + c ^ 2 / 4 * v₁

/-- The new scalar. -/
noncomputable def H (c g v₁ : ℝ) : ℝ := g - c / 2 * v₁

/-- The new second component of the vector; the first one does not change. -/
def Z₂ (a v₁ v₂ : ℝ) : ℝ := v₂ - a * v₁

/-- **The change of coordinates preserves the quadratic form.** -/
theorem form (a c x y g v₁ v₂ : ℝ) :
    X a c x y g v₁ * v₁ + y * Z₂ a v₁ v₂ - H c g v₁ ^ 2 = x * v₁ + y * v₂ - g ^ 2 := by
  rw [X, Z₂, H]
  ring

/-- The inverse, [CM], (6.10). -/
theorem inverse (a c x y g v₁ v₂ : ℝ) :
    X a c x y g v₁ - a * y + c * H c g v₁ + c ^ 2 / 4 * v₁ = x ∧ H c g v₁ + c / 2 * v₁ = g ∧
      Z₂ a v₁ v₂ + a * v₁ = v₂ := by
  rw [X, H, Z₂]
  refine ⟨?_, ?_, ?_⟩ <;> ring

section

variable (d p₁ p₂ ω u u₂ h : ℝ)

/-- The scalar on the right of the crease; `t` stands for `|y|`. -/
def gR (t x y : ℝ) : ℝ := d * t + (p₁ * x + p₂ * y) + h

/-- The first component of the vector on the right. -/
def vR₁ (t x y : ℝ) : ℝ := u + 2 * d * t * p₁ + p₁ ^ 2 * x + (p₁ * p₂ - ω) * y

/-- The second component. -/
def vR₂ (t x y : ℝ) : ℝ := u₂ + d ^ 2 * y + 2 * d * t * p₂ + (p₁ * p₂ + ω) * x + p₂ ^ 2 * y

/-- The numbers of [CM], Section 6.2. -/
noncomputable def cc : ℝ := 2 * h / u
noncomputable def T₀ : ℝ := 1 - cc u h * p₁ / 2
noncomputable def D₀ : ℝ := h ^ 2 / u
noncomputable def a' : ℝ := u₂ / u - cc u h * p₂ + cc u h ^ 2 * (p₁ * p₂ - ω) / 4
noncomputable def P₁ : ℝ := p₁ / T₀ p₁ u h
noncomputable def P₂ : ℝ := p₂ - cc u h * (p₁ * p₂ - ω) / 2 - P₁ p₁ u h * a' p₁ p₂ ω u u₂ h

/-- The skew part of the new gradient. -/
noncomputable def ω' : ℝ :=
  P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h + P₁ p₁ u h ^ 2 * a' p₁ p₂ ω u u₂ h - (p₁ * p₂ - ω)

variable {d p₁ p₂ ω u u₂ h} (hu : u ≠ 0) (hT : T₀ p₁ u h ≠ 0) (t x y : ℝ)

include hu in
/-- The new first coordinate on the right. -/
theorem X_right : X (u₂ / u) (cc u h) x y (gR d p₁ p₂ h t x y) (vR₁ d p₁ p₂ ω u t x y) =
    T₀ p₁ u h ^ 2 * x + a' p₁ p₂ ω u u₂ h * y - cc u h * d * T₀ p₁ u h * t - D₀ u h := by
  rw [X, gR, vR₁, T₀, a', D₀, cc]
  field_simp
  ring

include hu hT in
/-- **The new scalar on the right**: the coefficient of `|y|` does not change, and the constant is
of higher order. -/
theorem H_right {X' : ℝ}
    (hX : X' = X (u₂ / u) (cc u h) x y (gR d p₁ p₂ h t x y) (vR₁ d p₁ p₂ ω u t x y)) :
    H (cc u h) (gR d p₁ p₂ h t x y) (vR₁ d p₁ p₂ ω u t x y) =
    d * t + (P₁ p₁ u h * X' + P₂ p₁ p₂ ω u u₂ h * y) + P₁ p₁ u h * D₀ u h := by
  rw [X_right hu] at hX
  have e1 : P₁ p₁ u h * T₀ p₁ u h = p₁ := div_mul_cancel₀ _ hT
  have e2 : cc u h * u = 2 * h := div_mul_cancel₀ _ hu
  have e3 : T₀ p₁ u h = 1 - cc u h * p₁ / 2 := rfl
  have e4 : P₂ p₁ p₂ ω u u₂ h = p₂ - cc u h * (p₁ * p₂ - ω) / 2 - P₁ p₁ u h * a' p₁ p₂ ω u u₂ h :=
    rfl
  rw [hX, e4, H, gR, vR₁]
  linear_combination (-(T₀ p₁ u h * x) + cc u h * d * t) * e1 - 1 / 2 * e2 - p₁ * x * e3

include hu hT in
/-- **The new vector on the right.** -/
theorem Z_right {X' : ℝ}
    (hX : X' = X (u₂ / u) (cc u h) x y (gR d p₁ p₂ h t x y) (vR₁ d p₁ p₂ ω u t x y)) :
    vR₁ d p₁ p₂ ω u t x y = u + 2 * d * t * P₁ p₁ u h + P₁ p₁ u h ^ 2 * X' +
    (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h - ω' p₁ p₂ ω u u₂ h) * y + P₁ p₁ u h ^ 2 * D₀ u h ∧
    Z₂ (u₂ / u) (vR₁ d p₁ p₂ ω u t x y) (vR₂ d p₁ p₂ ω u₂ t x y) = d ^ 2 * y +
    2 * d * t * P₂ p₁ p₂ ω u u₂ h + (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h + ω' p₁ p₂ ω u u₂ h) * X' +
    P₂ p₁ p₂ ω u u₂ h ^ 2 * y + (p₁ * p₂ + ω - u₂ / u * p₁ ^ 2) * D₀ u h / T₀ p₁ u h ^ 2 := by
  rw [X_right hu] at hX
  obtain ⟨c, hc⟩ : ∃ c, c = cc u h := ⟨_, rfl⟩
  obtain ⟨T, hT'⟩ : ∃ T, T = T₀ p₁ u h := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = u₂ / u := ⟨_, rfl⟩
  have e0 : u₂ = a * u := by rw [ha, div_mul_cancel₀ _ hu]
  have e3 : c * p₁ = 2 * (1 - T) := by
    rw [hT', T₀, hc]
    ring
  rw [← hT'] at hT
  rw [← hc, ← hT'] at hX
  have e4 : D₀ u h = c ^ 2 * u / 4 := by
    rw [D₀, hc, cc]
    field_simp
    ring
  have e5 : T = 1 - c * p₁ / 2 := by linarith
  rw [e4] at hX ⊢
  constructor
  · rw [ω', hX, vR₁, P₁, ← hT']
    field_simp
    rw [e5]
    ring
  · rw [ω', hX, vR₁, vR₂, Z₂, P₂, P₁, a', ← hT', ← hc, ← ha, e0]
    field_simp
    rw [e5]
    ring

end

end Confinement.Lift
