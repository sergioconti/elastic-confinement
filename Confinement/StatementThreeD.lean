/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Statement

/-!
# Confinement of elastic disks in three-dimensional elasticity: the statements

This file states the two parts of Theorem 1.2 of the paper *Sharp energy estimates for the elastic
confinement problem*, and the lower bound which shows that the order is optimal at fixed `η`.

It uses only Mathlib and the definitions of `grad`, `sqNorm` and of weak derivatives in
`Statement.lean`, where the notation is explained. It contains definitions and no proofs. The
theorems are in `Confinement/MainThreeD.lean`, with the same names and a small initial letter.

**Notation.** Points of `ℝ³` are written as `z = (z', z₂)` with `z' = (z₀, z₁)`, since indices start
at `0`. The body is the plate `D × (-h, h)`, where `D` is the disk of radius `r₀`, and `η * r₀` is
the radius of the ball in which it is confined.
-/

open Real MeasureTheory Metric Set
open scoped Matrix ENNReal ContDiff

noncomputable section

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ## Definitions -/

/-- The horizontal part `z' = (z₀, z₁) ∈ ℝ²` of a point `z = (z', z₂) ∈ ℝ³`. -/
def horiz (z : ℝ³) : ℝ² := !₂[z 0, z 1]

/-- The plate `D × (-h, h)`, where `D` is the open disk of radius `r₀`. -/
def plate (r₀ h : ℝ) : Set ℝ³ := {z | horiz z ∈ ball 0 r₀ ∧ z 2 ∈ Ioo (-h) h}

/-- The closed plate, the closure of `D × (-h, h)`. -/
def closedPlate (r₀ h : ℝ) : Set ℝ³ := {z | horiz z ∈ closedBall 0 r₀ ∧ z 2 ∈ Icc (-h) h}

/-- `dist²(A, SO(3)) = inf {|A - R|² : R ∈ SO(3)}`, with the Frobenius norm. -/
def distSqSO3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ⨅ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, sqNorm (A - (R : Matrix (Fin 3) (Fin 3) ℝ))

/-- The elastic energy per unit thickness, `(2h)⁻¹ ∫_{D × (-h,h)} dist²(G, SO(3))`. Here `G = ∇ψ` is
the gradient of the deformation `ψ`, classical or weak. -/
def energy3d (r₀ h : ℝ) (G : ℝ³ → Matrix (Fin 3) (Fin 3) ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * h)⁻¹ * ∫⁻ z in plate r₀ h, ENNReal.ofReal (distSqSO3 (G z))

/-- **Sobolev maps on the plate.** `ψ ∈ W^{1,2}(D × (-h,h); ℝ³)`, with weak gradient `G = ∇ψ`. -/
structure IsW12Plate (r₀ h : ℝ) (ψ : ℝ³ → ℝ³) (G : ℝ³ → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  /-- `G = ∇ψ` weakly in `D × (-h,h)`. -/
  grad : ∀ α k, HasWeakPartialDeriv k (fun z ↦ G z α k) (fun z ↦ ψ z α) (plate r₀ h)
  /-- `ψ ∈ L²(D × (-h,h))`. -/
  memLp : ∀ α, MemLp (fun z ↦ ψ z α) 2 (volume.restrict (plate r₀ h))
  /-- `∇ψ ∈ L²(D × (-h,h))`. -/
  grad_L2 : ∀ α k, MemLp (fun z ↦ G z α k) 2 (volume.restrict (plate r₀ h))

/-! ## The theorems -/

/-- **Theorem 1.2 (i)** (confinement in three dimensions). For every `δ ∈ (0, 1)` there are `C` and
`c > 0`, which depend only on `δ`, such that for `0 < η < 1` and `0 < h < c η r₀` there is a smooth
map `ψ`, which maps the closed plate into the open ball of radius `η r₀`, with
`dist(∇ψ, SO(3)) ≤ δ` on the closed plate, and energy per unit thickness at most
`C (h²/η²) (1 + log(η r₀/h))`. -/
def FreeConfinement3d : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C c : ℝ, 0 < c ∧
    ∀ η r₀ h : ℝ, 0 < η → η < 1 → 0 < h → h < c * (η * r₀) →
      ∃ ψ : ℝ³ → ℝ³, ContDiff ℝ ∞ ψ ∧ MapsTo ψ (closedPlate r₀ h) (ball 0 (η * r₀)) ∧
        (∀ z ∈ closedPlate r₀ h, distSqSO3 (grad ψ z) ≤ δ ^ 2) ∧
        energy3d r₀ h (grad ψ) ≤ ENNReal.ofReal (C * (h ^ 2 / η ^ 2) * (1 + log (η * r₀ / h)))

/-- **Theorem 1.2 (ii)** (confinement of embedded plates). For every `δ, η ∈ (0, 1)` there are `C`
and `c > 0` such that for `0 < h < c r₀` there is a smooth map `ψ`, which maps the closed plate into
the open ball of radius `η r₀` and is an embedding of the closed plate (an injective immersion of a
compact set), with `dist(∇ψ, SO(3)) ≤ δ` on the closed plate, and energy per unit thickness at most
`C h² log(r₀/h)`. -/
def PhysicalConfinement3d : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ η : ℝ, 0 < η → η < 1 → ∃ C c : ℝ, 0 < c ∧
    ∀ r₀ h : ℝ, 0 < h → h < c * r₀ →
      ∃ ψ : ℝ³ → ℝ³, ContDiff ℝ ∞ ψ ∧ MapsTo ψ (closedPlate r₀ h) (ball 0 (η * r₀)) ∧
        InjOn ψ (closedPlate r₀ h) ∧
        (∀ z ∈ closedPlate r₀ h, Function.Injective (fderiv ℝ ψ z)) ∧
        (∀ z ∈ closedPlate r₀ h, distSqSO3 (grad ψ z) ≤ δ ^ 2) ∧
        energy3d r₀ h (grad ψ) ≤ ENNReal.ofReal (C * h ^ 2 * log (r₀ / h))

/-- **The lower bound in three dimensions** (S. Conti, P. Dondl). For every `η ∈ (0, 1)` there is
`c > 0` such that for `0 < h ≤ r₀` every `ψ ∈ W^{1,2}(D × (-h,h); ℝ³)` with values in the closed
ball of radius `η r₀` (almost everywhere) has energy per unit thickness at least
`c h² log(r₀/h)`. -/
def ConfinementLowerBound3d : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ c : ℝ, 0 < c ∧ ∀ r₀ h : ℝ, 0 < h → h ≤ r₀ →
    ∀ ψ G, IsW12Plate r₀ h ψ G → (∀ᵐ z, z ∈ plate r₀ h → ψ z ∈ closedBall 0 (η * r₀)) →
      ENNReal.ofReal (c * h ^ 2 * log (r₀ / h)) ≤ energy3d r₀ h G

end Confinement
