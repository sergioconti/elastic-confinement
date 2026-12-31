/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Sided

/-!
# The outermost rulings of a strip

[CM], Section 7.2, "Outside the cuts". In the original coordinates the outermost rulings of a strip
are straight lines (`Sided.left_line`, `Sided.right_line`).
-/

open Set Metric

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The slope of the ruling on the right. -/
noncomputable def Lift.mR (d p₁ p₂ ω u u₂ h ν : ℝ) : ℝ :=
  Lift.a' p₁ p₂ ω u u₂ h - ν * (Lift.cc u h * d * Lift.T₀ p₁ u h)

section

variable {n : ℕ} {Y d ν w l p₁ p₂ ω u u₂ h ζ C : ℝ} {P : Six.Par} {F : ℝ² → ℝ}
  {V : ℝ² → ℝ²} {Φ' : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²}
  (S : Sided n Y d ν w l p₁ p₂ ω u u₂ h ζ C P F V Φ' g' v')

include S

/-- **The first outermost ruling is a straight line**, also in the original coordinates. -/
theorem Sided.left_line {q : ℝ²} (hq : |q 1| < Y) (h0 : q 0 ≤ -((2 * n + 1) * w)) :
    Φ' q 0 + (u₂ / u - ν * Lift.cc u h * d) * Φ' q 1 = q 0 := by
  obtain ⟨a1, a2⟩ := S.left q hq h0
  obtain ⟨b1, b2⟩ := S.side.pair q
  rw [a1] at b1
  have c0 : V q 0 = 0 := by
    have := congrArg (fun z : ℝ² ↦ z 0) (b2.symm.trans a2)
    simpa [Chg.ve] using this
  rw [Chg.sc, c0, mul_zero, add_zero] at b1
  have e0 : Φ' q 0 = q 0 + Chg.s (u₂ / u) (Lift.cc u h) F V q := by
    rw [S.side.map q]; simp [Chg.map, Confinement.e]
  have e1 : Φ' q 1 = q 1 := by rw [S.side.map q]; simp [Chg.map, Confinement.e]
  rw [e0, e1, Chg.s, c0, ← b1]
  ring

/-- **The second outermost ruling is a straight line.** -/
theorem Sided.right_line (hu : u ≠ 0) (hT : Lift.T₀ p₁ u h ≠ 0)
    {q : ℝ²} (hq : |q 1| < Y) (h0 : (2 * n + 1) * w ≤ q 0) :
    Lift.T₀ p₁ u h ^ 2 * Φ' q 0 + Lift.mR d p₁ p₂ ω u u₂ h ν * Φ' q 1 - Lift.D₀ u h = q 0 := by
  obtain ⟨x, hx⟩ : ∃ x, q 0 = Lift.X (u₂ / u) (Lift.cc u h) x (q 1)
      (Lift.gR d p₁ p₂ h (ν * q 1) x (q 1)) (Lift.vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1)) := by
    refine ⟨(Lift.T₀ p₁ u h ^ 2)⁻¹ * (q 0 - Lift.a' p₁ p₂ ω u u₂ h * q 1 +
      Lift.cc u h * d * Lift.T₀ p₁ u h * (ν * q 1) + Lift.D₀ u h), ?_⟩
    rw [Lift.X_right hu, mul_inv_cancel_left₀ (pow_ne_zero 2 hT)]
    ring
  obtain ⟨e1, -⟩ := S.right q hq x h0 hx
  rw [e1]
  rw [Lift.X_right hu] at hx
  change Lift.T₀ p₁ u h ^ 2 * x + Lift.mR d p₁ p₂ ω u u₂ h ν * q 1 - Lift.D₀ u h = q 0
  rw [hx, Lift.mR]
  ring

end

end Confinement
