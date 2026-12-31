/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Local

/-!
# The rounded crease

[CM], Section 6.1. The crease is rounded in a strip of width `ξ`, which depends on the point. The
defect is given by (6.2). The profile is a function `A` with `A' = A₁`, and `Ψ' = A₁² - 1`.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Fold

variable (d : ℝ) (ξ ξ₁ A Ψ : ℝ → ℝ)

/-- The variable across the crease. -/
noncomputable def τ (q : ℝ²) : ℝ := q 1 / ξ (q 0)

/-- The function `D = A² - t² - t Ψ`. -/
def Dp (t : ℝ) : ℝ := A t ^ 2 - t ^ 2 - t * Ψ t

/-- The scalar of the rounded crease. -/
noncomputable def H (q : ℝ²) : ℝ := d * (ξ (q 0) * A (τ ξ q))

/-- The components of the vector; `ξ₁` is the derivative of `ξ`. -/
noncomputable def Z (j : Fin 2) (q : ℝ²) : ℝ := if j = 0 then
    d ^ 2 * (ξ (q 0) * ξ₁ (q 0) * Dp A Ψ (τ ξ q)) else d ^ 2 * (q 1 + ξ (q 0) * Ψ (τ ξ q))

variable {d ξ ξ₁ A Ψ} {q : ℝ²} {ξ₂ a : ℝ}

lemma hasFDerivAt_τ (h0 : ξ (q 0) ≠ 0) (h1 : HasDerivAt ξ (ξ₁ (q 0)) (q 0)) :
    HasFDerivAt (τ ξ) ((1 / ξ (q 0)) • co 1 - (τ ξ q * ξ₁ (q 0) / ξ (q 0)) • co 0) q := by
  have h2 := (h1.fun_inv h0).comp_hasFDerivAt q (hasFDerivAt_co 0 q)
  have h3 := (hasFDerivAt_co 1 q).mul h2
  refine h3.congr_fderiv ?_
  ext v
  simp [τ]
  field_simp
  ring

/-- The gradient of the scalar. -/
theorem hasFDerivAt_H (h0 : ξ (q 0) ≠ 0) (h1 : HasDerivAt ξ (ξ₁ (q 0)) (q 0))
    (hA : HasDerivAt A a (τ ξ q)) : HasFDerivAt (H d ξ A)
    ((d * (ξ₁ (q 0) * (A (τ ξ q) - τ ξ q * a))) • co 0 + (d * a) • co 1) q := by
  have h2 := h1.comp_hasFDerivAt q (hasFDerivAt_co 0 q)
  have h3 := hA.comp_hasFDerivAt q (hasFDerivAt_τ h0 h1)
  refine ((h2.mul h3).const_mul d).congr_fderiv ?_
  ext v
  simp
  field_simp
  ring

/-- **The defect of the rounded crease**, [CM], (6.2). Outside of the strip `A = |t|` and `Ψ = 0`,
so that `D = 0` and the pair is exact. -/
theorem defect (h0 : ξ (q 0) ≠ 0) (h1 : HasDerivAt ξ (ξ₁ (q 0)) (q 0)) (h2 : HasDerivAt ξ₁ ξ₂ (q 0))
    (hA : HasDerivAt A a (τ ξ q)) (hΨ : HasDerivAt Ψ (a ^ 2 - 1) (τ ξ q)) (v : ℝ²) :
    qs (H d ξ A) (Z d ξ ξ₁ A Ψ) q v = d ^ 2 * ξ (q 0) * ξ₂ * Dp A Ψ (τ ξ q) * v 0 ^ 2 := by
  have k1 := h1.comp_hasFDerivAt q (hasFDerivAt_co 0 q)
  have k2 := h2.comp_hasFDerivAt q (hasFDerivAt_co 0 q)
  have kτ := hasFDerivAt_τ h0 h1
  have kΨ := hΨ.comp_hasFDerivAt q kτ
  have hD : HasDerivAt (Dp A Ψ) (2 * A (τ ξ q) * a - 2 * τ ξ q - (Ψ (τ ξ q) + τ ξ q * (a ^ 2 - 1)))
      (τ ξ q) := by
    refine (((hA.pow 2).sub (hasDerivAt_pow 2 _)).sub ((hasDerivAt_id _).mul hΨ)).congr_deriv ?_
    simp
  have kD := hD.comp_hasFDerivAt q kτ
  have e0 : HasFDerivAt (Z d ξ ξ₁ A Ψ 0) _ q := ((k1.mul k2).mul kD).const_mul (d ^ 2)
  have e1 : HasFDerivAt (Z d ξ ξ₁ A Ψ 1) _ q :=
    ((hasFDerivAt_co 1 q).add (k1.mul kΨ)).const_mul (d ^ 2)
  rw [qs, e0.fderiv, e1.fderiv, (hasFDerivAt_H h0 h1 hA).fderiv]
  simp [Dp]
  field_simp
  ring

/-- **The second derivatives of the scalar**, where `A₁ = A'` is differentiable. -/
theorem hasFDerivAt_grad {A₁ : ℝ → ℝ} {A₂ : ℝ} (h0 : ξ (q 0) ≠ 0)
    (h1 : HasDerivAt ξ (ξ₁ (q 0)) (q 0)) (h2 : HasDerivAt ξ₁ ξ₂ (q 0))
    (hA : HasDerivAt A (A₁ (τ ξ q)) (τ ξ q)) (hA₁ : HasDerivAt A₁ A₂ (τ ξ q)) :
    HasFDerivAt (fun q : ℝ² ↦ d * (ξ₁ (q 0) * (A (τ ξ q) - τ ξ q * A₁ (τ ξ q)))) ((d *
    (ξ₂ * (A (τ ξ q) - τ ξ q * A₁ (τ ξ q)) + ξ₁ (q 0) ^ 2 * τ ξ q ^ 2 * A₂ / ξ (q 0))) • co 0 +
    (-(d * ξ₁ (q 0) * τ ξ q * A₂ / ξ (q 0))) • co 1) q ∧ HasFDerivAt (fun q : ℝ² ↦ d * A₁ (τ ξ q))
    ((-(d * ξ₁ (q 0) * τ ξ q * A₂ / ξ (q 0))) • co 0 + (d * A₂ / ξ (q 0)) • co 1) q := by
  have k2 := h2.comp_hasFDerivAt q (hasFDerivAt_co 0 q)
  have kτ := hasFDerivAt_τ h0 h1
  have kA := hA.comp_hasFDerivAt q kτ
  have kA₁ := hA₁.comp_hasFDerivAt q kτ
  constructor
  · refine ((k2.mul (kA.sub (kτ.mul kA₁))).const_mul d).congr_fderiv ?_
    ext v
    simp
    field_simp
    ring
  · refine (kA₁.const_mul d).congr_fderiv ?_
    ext v
    simp
    field_simp
    ring

end Fold

end Confinement
