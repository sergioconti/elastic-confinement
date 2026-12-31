/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Statement

/-!
# The two main propositions

This file contains the statements of the two propositions on which the proof is based, and the
definitions they need: the defect `S(F,V) = sym DV - DF ⊗ DF`, admissible pairs, and the result of
one step.

* `Correction`: [CM], Proposition 2.1. A pair with defect close to `b² Id` can be corrected to a
  solution of the von Kármán equation. The four theorems follow from it, see
  `Confinement/Reduction` and `Confinement/Physical`.
* `OneStep`: [CM], Proposition 3.1. The defect can be removed outside of much smaller sets, on which
  it is again close to a multiple of the identity. `Correction` follows by iteration, see
  `Confinement/Iteration`.

Both are proved: `one_step : OneStep` in `Confinement/Regions/OneStep.lean`, and
`correction : Correction` in `Confinement/Main.lean`. The statements are separated from the proofs,
since they are the interfaces between the parts of the project. The definition of `Correction` can
be read independently of the second half of the file.
-/

open MeasureTheory
open scoped ContDiff NNReal ENNReal

noncomputable section

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The entry `S(F,V)ᵢⱼ` of the defect `S(F,V) = sym DV - DF ⊗ DF`. -/
def defect (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (q : ℝ²) (i j : Fin 2) : ℝ :=
  (fderiv ℝ V q (e i) j + fderiv ℝ V q (e j) i) / 2 - fderiv ℝ F q (e i) * fderiv ℝ F q (e j)

/-- The distributional Hessian of the Lipschitz function `F` is locally integrable, and it is in
weak `L²` on the square `(0,ℓ)²`. -/
def HasWeakL2Hessian (F : ℝ² → ℝ) (ℓ : ℝ) : Prop :=
  ∃ H : Fin 2 → Fin 2 → ℝ² → ℝ,
    (∀ i j, LocallyIntegrable (H i j)) ∧
    (∀ i j, HasWeakPartialDeriv j (H i j) (fun q ↦ fderiv ℝ F q (e i)) Set.univ) ∧
    ∃ C : ℝ, ∀ t : ℝ, 0 < t →
      t ^ 2 * volume.real {q : ℝ² | (∀ i, q i ∈ Set.Ioo 0 ℓ) ∧
        t < √(∑ i, ∑ j, H i j q ^ 2)} ≤ C

/-- **[CM], Proposition 2.1.** There are absolute constants `δ₀ > 0` and `C` as follows. Let `F₀`,
`V₀` be smooth, with `F₀` and `V₀(q) - L q` periodic with respect to `ℓ ℤ²`, and let `b > 0` be such
that `|S(F₀,V₀) - b² Id| ≤ δ₀ b²`. Then there is a Lipschitz pair `F, V` with `S(F,V) = 0` almost
everywhere, the same periodicity, `|D(F - F₀)| ≤ C b`, `|D(V - V₀)| ≤ C b (‖DF₀‖_∞ + b)`, and
Hessian of `F` in weak `L²`. The norm of `S(F₀,V₀) - b² Id` is the Frobenius norm. -/
def Correction : Prop :=
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ ∀ (ℓ b M : ℝ) (F₀ : ℝ² → ℝ) (V₀ : ℝ² → ℝ²) (L : ℝ² →ₗ[ℝ] ℝ²),
    0 < ℓ → 0 < b → ContDiff ℝ ∞ F₀ → ContDiff ℝ ∞ V₀ →
    (∀ q i, F₀ (q + ℓ • e i) = F₀ q ∧ V₀ (q + ℓ • e i) = V₀ q + ℓ • L (e i)) →
    (∀ q, ‖fderiv ℝ F₀ q‖ ≤ M) →
    (∀ q, ∑ i, ∑ j, (defect F₀ V₀ q i j - if i = j then b ^ 2 else 0) ^ 2 ≤ (δ₀ * b ^ 2) ^ 2) →
    ∃ (F : ℝ² → ℝ) (V : ℝ² → ℝ²), (∃ K, LipschitzWith K F) ∧ (∃ K, LipschitzWith K V) ∧
      (∀ᵐ q, ∀ i j, defect F V q i j = 0) ∧
      (∀ q i, F (q + ℓ • e i) = F q ∧ V (q + ℓ • e i) = V q + ℓ • L (e i)) ∧
      (∀ᵐ q, ‖fderiv ℝ F q - fderiv ℝ F₀ q‖ ≤ C * b) ∧
      (∀ᵐ q, ‖fderiv ℝ V q - fderiv ℝ V₀ q‖ ≤ C * b * (M + b)) ∧
      HasWeakL2Hessian F ℓ

/-! ### One step of the iteration -/

/-- The second derivative `∂ⱼ∂ᵢF`. -/
def hess (F : ℝ² → ℝ) (q : ℝ²) (i j : Fin 2) : ℝ :=
  fderiv ℝ (fun x ↦ fderiv ℝ F x (e i)) q (e j)

/-- The Frobenius norm of a `2 × 2` matrix. -/
def frob (H : Fin 2 → Fin 2 → ℝ) : ℝ := √(∑ i, ∑ j, H i j ^ 2)

/-- An open set `Ω` with the function `β` and the constant `A` in the definition of admissible
pairs. -/
structure Region where
  /-- the open set -/
  Ω : Set ℝ²
  /-- the size of the slope of the correction -/
  β : ℝ² → ℝ
  /-- the bound on the curvature -/
  A : ℝ

/-- **[CM], Section 3.1**: `(F,V)` is admissible on `Ω`, with `β` and `A`. The function `β` is
extended by zero, and `|Dβ| ≤ A` is stated as a Lipschitz condition. -/
structure Admissible (δ Cδ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) : Prop where
  isOpen : IsOpen R.Ω
  smooth_F : ContDiffOn ℝ ∞ F R.Ω
  smooth_V : ContDiffOn ℝ ∞ V R.Ω
  A_pos : 0 < R.A
  β_pos : ∀ q ∈ R.Ω, 0 < R.β q
  β_zero : ∀ q ∉ R.Ω, R.β q = 0
  β_lip : ∀ q q', |R.β q - R.β q'| ≤ R.A * ‖q - q'‖
  hess_le : ∀ q ∈ R.Ω, frob (hess F q) ≤ R.A
  defect_le : ∀ q ∈ R.Ω,
    frob (fun i j ↦ defect F V q i j - if i = j then R.β q ^ 2 else 0) ≤ δ * R.β q ^ 2
  fderiv_defect_le : ∀ q ∈ R.Ω, ∀ i j,
    ‖fderiv ℝ (fun x ↦ defect F V x i j) q‖ ≤ Cδ * R.β q * R.A

/-- The result `(F₁,V₁)` of one step, starting from the pair `(F,V)` on `Ω`. It is exact outside the
translates by the vectors `t k` of countably many open sets `(R' n).Ω`, some of which can be empty.
On a bounded set `Ω` there is only the translation `t = 0`, and `D = Ω`. In the periodic case
`Ω = ℝ²`, the vectors `t k` form the lattice, and `D` is a period cell.

`α`, `α'` are the factors in [CM], (3.3), and `Cρ` is the constant in [CM], (3.5). The estimates
[CM], (3.4) are stated in the weaker form which is needed for the iteration, with `β ≤ B` and with
`M` a Lipschitz constant of `F`. The functions `h i j` are the second derivatives of `F₁ - F`, in
the sense of distributions on `ℝ²`. On the new sets they are the classical ones. -/
structure StepResult {κ : Type} (δ Cδ C α α' Cρ M B : ℝ) (t : κ → ℝ²) (D : Set ℝ²)
    (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region)
    (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²) (h : Fin 2 → Fin 2 → ℝ² → ℝ) (R' : ℕ → Region) : Prop where
  lip_F : LipschitzWith (C * B).toNNReal fun q ↦ F₁ q - F q
  lip_V : LipschitzWith (C * B * (M + B)).toNNReal fun q ↦ V₁ q - V q
  eq_off : ∀ q ∉ R.Ω, F₁ q = F q ∧ V₁ q = V q
  per : ∀ k q, F₁ (q + t k) - F (q + t k) = F₁ q - F q ∧
    V₁ (q + t k) - V (q + t k) = V₁ q - V q ∧ ∀ i j, h i j (q + t k) = h i j q
  admissible : ∀ n, Admissible δ Cδ F₁ V₁ (R' n)
  bounded : ∀ n, Bornology.IsBounded (R' n).Ω
  subset : ∀ n, (R' n).Ω ⊆ R.Ω
  β_le : ∀ n q, (R' n).β q ≤ α * B
  disjoint : ∀ n k n' k', (n, k) ≠ (n', k') →
    Disjoint {q | q - t k ∈ (R' n).Ω} {q | q - t k' ∈ (R' n').Ω}
  exact : ∀ᵐ q, q ∈ R.Ω → (∀ n k, q - t k ∉ (R' n).Ω) → ∀ i j, defect F₁ V₁ q i j = 0
  sum_P : ∑' n, ENNReal.ofReal ((R' n).A ^ 2) * volume (R' n).Ω ≤
    ENNReal.ofReal α * (ENNReal.ofReal (R.A ^ 2) * volume D)
  sum_volume : ∑' n, volume (R' n).Ω ≤ ENNReal.ofReal α' * volume D
  h_int : ∀ i j, LocallyIntegrable (h i j)
  h_off : ∀ q ∉ R.Ω, ∀ i j, h i j q = 0
  h_weak : ∀ i j, HasWeakPartialDeriv j (h i j)
    (fun q ↦ fderiv ℝ (fun x ↦ F₁ x - F x) q (e i)) Set.univ
  h_eq : ∀ n, ∀ q ∈ (R' n).Ω, ∀ i j, hess F q i j + h i j q = hess F₁ q i j
  weak : ∀ s : ℝ, 0 < s → ENNReal.ofReal (s ^ 2) * volume {q | q ∈ D ∧
      (∀ n k, q - t k ∉ (R' n).Ω) ∧ s < frob fun i j ↦ hess F q i j + h i j q} ≤
    ENNReal.ofReal Cρ * (ENNReal.ofReal (R.A ^ 2) * volume D)

/-- The vectors of the lattice `ℓ ℤ²`. -/
def lat (ℓ : ℝ) (k : ℤ × ℤ) : ℝ² := !₂[ℓ * k.1, ℓ * k.2]

/-- The open square `(0,ℓ)²`. -/
def square (ℓ : ℝ) : Set ℝ² := {q | ∀ i, q i ∈ Set.Ioo 0 ℓ}

/-- **[CM], Proposition 3.1.** The first part is the step on a bounded open set. The second part is
the first step, on a period cell with opposite sides identified and with `β = b` constant. There the
mesh has to be smaller than the period, so `ℓ A / b` must be large. -/
def OneStep : Prop :=
  ∃ δ Cδ C Cb ρ₀ c₀ : ℝ, 0 < δ ∧ 0 < Cδ ∧ 0 < C ∧ 0 < Cb ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ Cρ : ℝ,
    (∀ (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) (M B : ℝ), 0 ≤ M → LipschitzWith M.toNNReal F →
      (∃ K, LipschitzWith K V) → Bornology.IsBounded R.Ω → Admissible δ Cδ F V R →
      (∀ q, R.β q ≤ B) → ∃ F₁ V₁ h R', StepResult δ Cδ C (Cb * ρ ^ (1 / 3 : ℝ))
        (Cb * ρ ^ (7 / 3 : ℝ)) Cρ M B (fun _ : Unit ↦ 0) R.Ω F V R F₁ V₁ h R') ∧
    (∀ (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (L : ℝ² →ₗ[ℝ] ℝ²) (ℓ b A M : ℝ), 0 < ℓ → 0 < b →
      c₀ * b ≤ ℓ * A → 0 ≤ M → LipschitzWith M.toNNReal F →
      (∀ q i, F (q + ℓ • e i) = F q ∧ V (q + ℓ • e i) = V q + ℓ • L (e i)) →
      Admissible δ Cδ F V ⟨Set.univ, fun _ ↦ b, A⟩ →
      ∃ F₁ V₁ h R', StepResult δ Cδ C (Cb * ρ ^ (1 / 3 : ℝ)) (Cb * ρ ^ (7 / 3 : ℝ)) Cρ M b
        (lat ℓ) (square ℓ) F V ⟨Set.univ, fun _ ↦ b, A⟩ F₁ V₁ h R')

end Confinement
