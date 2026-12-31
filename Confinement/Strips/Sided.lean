/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Signed

/-!
# The strips of genuine and of artificial edges

[CM], Sections 6.3 and 6.4. For the junctions it does not matter whether the edge has a cap. `Sided`
contains the properties which are common to the strips on the two sides of a genuine edge and to the
strip of an artificial edge.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Lift

/-- The strip on the side `ν` of an edge. It is the pair of the first site on the left, and the one
of the second site on the right. For artificial edges `d = 0`. -/
structure Sided (n : ℕ) (Y d ν w l p₁ p₂ ω u u₂ h ζ C : ℝ) (P : Six.Par) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (Φ' : ℝ² ≃ₜ ℝ²) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²) : Prop where
  small : ‖P‖ ≤ C * (ζ * w)
  side : SideStrip n Y d ν 1 w l (u₂ / u) (cc u h) C P F V Φ' g' v'
  left : ∀ q : ℝ²,
    |q 1| < Y → q 0 ≤ -((2 * n + 1) * w) → g' (Φ' q) = ν * d * q 1 ∧ v' (Φ' q) = !₂[0, d ^ 2 * q 1]
  right : ∀ q : ℝ², |q 1| < Y → ∀ x, (2 * n + 1) * w ≤ q 0 → q 0 = Lift.X (u₂ / u) (cc u h)
    x (q 1) (gR d p₁ p₂ h (ν * q 1) x (q 1)) (vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1)) →
    Φ' q = !₂[x, q 1] ∧ g' !₂[x, q 1] = gR d p₁ p₂ h (ν * q 1) x (q 1) ∧
    v' !₂[x, q 1] = !₂[vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1), vR₂ d p₁ p₂ ω u₂ (ν * q 1) x (q 1)]

/-- The strips of a genuine edge. -/
lemma Th.Strand.sided {k : Cst} {T : Th k} {n : ℕ} {Y d ν p₁ p₂ ω u u₂ h ζ C : ℝ}
    {Φ : ℝ² ≃ₜ ℝ²} {g : ℝ² → ℝ} {v : ℝ² → ℝ²} {P : Six.Par}
    {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {Φ' : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²}
    (S : Th.Strand T n Y d ν 1 p₁ p₂ ω u u₂ h ζ C Φ g v P F V Φ' g' v') :
    Sided n Y d ν T.w₀ T.l p₁ p₂ ω u u₂ h ζ C P F V Φ' g' v' := ⟨S.small, S.side, S.left, S.right⟩

/-- **The strip of an artificial edge** belongs to both sides. -/
theorem exists_artificial_sided (n : ℕ) {Y : ℝ} (hY : 0 < Y) : ∃ C ζ₀ : ℝ, 0 < C ∧ 0 < ζ₀ ∧
    ∀ w l p₁ p₂ ω u u₂ h ζ : ℝ, 0 < w → w ≤ 1 → 0 < l → l ≤ 1 → u = (2 * n + 1) / 6 * (w * l ^ 2) →
    u ≤ 1 → 0 ≤ ζ → ζ ≤ ζ₀ → |p₁| ≤ ζ * u → |p₂| ≤ ζ * u → |ω| ≤ ζ * u → |u₂| ≤ ζ * u →
    |h| ≤ ζ * u → ∃ P F V Φ g v, ∀ ν : ℝ, Sided n Y 0 ν w l p₁ p₂ ω u u₂ h ζ C P F V Φ g v := by
  obtain ⟨C, ζ₀, hC, hζ₀, H⟩ := exists_artificial n hY
  refine ⟨C, ζ₀, hC, hζ₀, fun w l p₁ p₂ ω u u₂ h ζ a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 ↦ ?_⟩
  obtain ⟨P, hP, F, V, Φ, g, v, S, hl, hr⟩ :=
    H w l p₁ p₂ ω u u₂ h ζ a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5
  have eG : ∀ ν q, Edge.G n 0 ν 1 w l P q = Edge.G n 0 1 1 w l P q := fun ν q ↦ by simp [Edge.G]
  have eZ : ∀ ν j q, Edge.Z n 0 ν 1 w l P j q = Edge.Z n 0 1 1 w l P j q :=
    fun ν j q ↦ by simp [Edge.Z]
  have e1 : ∀ t x y, gR 0 p₁ p₂ h t x y = gR 0 p₁ p₂ h 0 x y := fun t x y ↦ by simp [gR]
  have e2 : ∀ t x y, vR₁ 0 p₁ p₂ ω u t x y = vR₁ 0 p₁ p₂ ω u 0 x y := fun t x y ↦ by simp [vR₁]
  have e3 : ∀ t x y, vR₂ 0 p₁ p₂ ω u₂ t x y = vR₂ 0 p₁ p₂ ω u₂ 0 x y := fun t x y ↦ by simp [vR₂]
  refine ⟨P, F, V, Φ, g,
      v, fun ν ↦ ⟨hP, { S with strip := fun q hq ↦ ?_ }, fun q hq h1 ↦ ?_, fun q hq x h1 h2 ↦ ?_⟩⟩
  · obtain ⟨s1, s2⟩ := S.strip q hq
    exact ⟨by rw [s1, eG ν], fun j ↦ by rw [s2, eZ ν]⟩
  · obtain ⟨s1, s2⟩ := hl q hq h1
    refine ⟨by rw [s1]; ring, ?_⟩
    rw [s2]
    ext i
    fin_cases i <;> simp
  · rw [e1, e2] at h2
    rw [e1, e2, e3]
    exact hr q hq x h1 h2

section

variable {n : ℕ} {Y d ν w l p₁ p₂ ω u u₂ h ζ C : ℝ} {P : Six.Par} {F : ℝ² → ℝ}
  {V : ℝ² → ℝ²} {Φ' : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²}
  (S : Sided n Y d ν w l p₁ p₂ ω u u₂ h ζ C P F V Φ' g' v')

include S

lemma Sided.out_left {q : ℝ²} (hq : |q 1| < Y) (h0 : q 0 ≤ -((2 * n + 1) * w)) :
    g' (Φ' q) = ν * d * Φ' q 1 ∧ v' (Φ' q) = !₂[0, d ^ 2 * Φ' q 1] := by
  have e : Φ' q 1 = q 1 := by rw [S.side.map q]; simp [Chg.map, Confinement.e]
  rw [e]
  exact S.left q hq h0

lemma Sided.out_right (hu : u ≠ 0) (hT : Lift.T₀ p₁ u h ≠ 0)
    {q : ℝ²} (hq : |q 1| < Y) (h0 : (2 * n + 1) * w ≤ q 0) :
    g' (Φ' q) = Lift.gR d p₁ p₂ h (ν * Φ' q 1) (Φ' q 0) (Φ' q 1) ∧ v' (Φ' q) = !₂[Lift.vR₁ d p₁ p₂ ω
    u (ν * Φ' q 1) (Φ' q 0) (Φ' q 1), Lift.vR₂ d p₁ p₂ ω u₂ (ν * Φ' q 1) (Φ' q 0) (Φ' q 1)] := by
  obtain ⟨x, hx⟩ : ∃ x, q 0 = Lift.X (u₂ / u) (Lift.cc u h) x (q 1)
      (Lift.gR d p₁ p₂ h (ν * q 1) x (q 1)) (Lift.vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1)) := by
    refine ⟨(Lift.T₀ p₁ u h ^ 2)⁻¹ * (q 0 - Lift.a' p₁ p₂ ω u u₂ h * q 1 +
      Lift.cc u h * d * Lift.T₀ p₁ u h * (ν * q 1) + Lift.D₀ u h), ?_⟩
    rw [Lift.X_right hu, mul_inv_cancel_left₀ (pow_ne_zero 2 hT)]
    ring
  obtain ⟨e1, e2, e3⟩ := S.right q hq x h0 hx
  rw [e1]
  exact ⟨e2, e3⟩

end

end Confinement
