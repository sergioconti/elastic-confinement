/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# Sharp energy estimates for the elastic confinement problem: the statements

This file states Theorem 1.1, Theorem 1.3 and Corollary 1.4 of the paper *Sharp energy estimates
for the elastic confinement problem*, and one more result on compression. Theorem 1.2, on
three-dimensional elasticity, is in `StatementThreeD.lean`.

The file imports only Mathlib. It contains definitions and no proofs, and it is all one has to read
in order to know what has been proved. The theorems are in `Confinement/Main.lean`, with the same
names and a small initial letter.

**Notation.** `ℝ²`, `ℝ³` have the Euclidean norm `‖·‖`, and indices start at `0`. `D = ball 0 r₀` is
the disk of radius `r₀`, and `η * r₀` is the radius of the ball in which it is confined.
* `ContDiff ℝ ∞ u`: the map `u` is `C^∞` on the entire space.
* `MapsTo u A B`: `u(A) ⊆ B`.
* `Aᵀ * B` is the product of matrices, `1` is the identity matrix, and `vecMulVec a b = a ⊗ b`.
* `∫ x in A, g x` is the Lebesgue integral. `∫⁻` is the integral of functions with values in
  `[0, ∞]`, and `ENNReal.ofReal` is the inclusion of `[0, ∞)` in `[0, ∞]`.
* `∀ᵐ x`: for almost every `x`. `log` is the natural logarithm.
-/

open Real Metric MeasureTheory Set
open scoped ContDiff ENNReal Matrix

noncomputable section

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ## Definitions -/

/-! ### Matrices and derivatives -/

/-- The standard basis vector `eᵢ` of `ℝⁿ`. -/
abbrev e {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

/-- `|A|² = ∑ Aᵢⱼ²`, the square of the Frobenius norm of a matrix. -/
def sqNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- The symmetric part `sym A = (A + Aᵀ) / 2`. -/
def sym (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (A + Aᵀ)

/-- The gradient `∇u` of a map `u : ℝⁿ → ℝᵐ`, the matrix with entries `(∇u)_{αi} = ∂ᵢu^α`. -/
def grad {m n : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  .of fun α i ↦ fderiv ℝ u x (e i) α

/-- The gradient `∇f` of a scalar function, the vector with entries `∂ᵢf`. -/
def scalarGrad (f : ℝ² → ℝ) (x : ℝ²) : Fin 2 → ℝ := fun i ↦ fderiv ℝ f x (e i)

/-- `|∇²u|² = ∑ᵢⱼ |∂ᵢ∂ⱼu|²`, for functions and for maps with values in `ℝ³`. -/
def sqNormHess {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℝ² → E) (x : ℝ²) : ℝ :=
  ∑ i, ∑ j, ‖fderiv ℝ (fderiv ℝ u) x (e i) (e j)‖ ^ 2

/-- **Weak partial derivatives.** `HasWeakPartialDeriv i g f Ω`: `g` is the weak partial
derivative `∂ᵢf` in `Ω`, i.e., `∫_Ω f ∂ᵢφ = -∫_Ω g φ` for all `φ ∈ C_c^∞(Ω)`. (This is a verbatim
copy of `DeGiorgi.HasWeakPartialDeriv`, see `NOTICE`.) -/
def HasWeakPartialDeriv {d : ℕ} (i : Fin d) (g f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Ω, g x * φ x

/-- **Hessian in weak `L²`**, see (1.8). The distributional Hessian of the Lipschitz function `f`
is a locally integrable function `H`, and `sup_{t > 0} t² |{q ∈ (0,1)² : |H(q)| > t}| < ∞`. -/
def HessianInWeakL2 (f : ℝ² → ℝ) : Prop :=
  ∃ H : ℝ² → Matrix (Fin 2) (Fin 2) ℝ,
    (∀ i j, LocallyIntegrable fun q ↦ H q i j) ∧
    (∀ i j, HasWeakPartialDeriv j (fun q ↦ H q i j) (fun q ↦ scalarGrad f q i) univ) ∧
    ∃ C : ℝ, ∀ t > 0, t ^ 2 * volume.real {q | (∀ i, q i ∈ Ioo 0 1) ∧ t < √(sqNorm (H q))} ≤ C

/-! ### Smooth disks -/

/-- The stretching energy `S(u) = ∫_D |(∇u)ᵀ ∇u - Id|²`. -/
def stretching (r₀ : ℝ) (u : ℝ² → ℝ³) : ℝ := ∫ x in ball 0 r₀, sqNorm ((grad u x)ᵀ * grad u x - 1)

/-- The bending energy `B(u) = ∫_D |∇²u|²`. -/
def bending (r₀ : ℝ) (u : ℝ² → ℝ³) : ℝ := ∫ x in ball 0 r₀, sqNormHess u x

/-- The cross product `a × b` in `ℝ³`. -/
def cross (a b : ℝ³) : ℝ³ :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The unit normal `ν = (∂₁u × ∂₂u) / |∂₁u × ∂₂u|`. -/
def normal (u : ℝ² → ℝ³) (x : ℝ²) : ℝ³ :=
  let N := cross (fderiv ℝ u x (e 0)) (fderiv ℝ u x (e 1))
  ‖N‖⁻¹ • N

/-- **Physical disks** of radius `r₀` and thickness `2h`, see (1.2). The map `u` is smooth, it is an
injective immersion on an open set `U` which contains the closed disk, and
`2h |ν(x) · (u(y) - u(x))| ≤ |u(y) - u(x)|²` for all `x`, `y` in the closed disk. -/
def IsPhysicalDisk (r₀ h : ℝ) (u : ℝ² → ℝ³) : Prop :=
  ContDiff ℝ ∞ u ∧
  (∃ U, IsOpen U ∧ closedBall 0 r₀ ⊆ U ∧ InjOn u U ∧ ∀ x ∈ U, Function.Injective (fderiv ℝ u x)) ∧
  ∀ x ∈ closedBall 0 r₀, ∀ y ∈ closedBall 0 r₀,
    2 * h * |inner ℝ (normal u x) (u y - u x)| ≤ ‖u y - u x‖ ^ 2

/-! ### Sobolev maps on the disk -/

/-- **Sobolev maps on the disk.** `u ∈ W^{2,2}(D; ℝ³)`, given by its representative which is
continuous on the closed disk, with weak derivatives `G = ∇u` and `H α = ∇²u^α`. (In two dimensions
every function in `W^{2,2}(D)` has such a representative.) -/
structure IsW22Disk (r₀ : ℝ) (u : ℝ² → ℝ³) (G : ℝ² → Matrix (Fin 3) (Fin 2) ℝ)
    (H : Fin 3 → ℝ² → Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  /-- `u` is continuous on the closed disk. -/
  continuousOn : ContinuousOn u (closedBall 0 r₀)
  /-- `G = ∇u` weakly in `D`. -/
  grad : ∀ α i, HasWeakPartialDeriv i (fun x ↦ G x α i) (fun x ↦ u x α) (ball 0 r₀)
  /-- `H = ∇²u` weakly in `D`. -/
  hess : ∀ α i j, HasWeakPartialDeriv j (fun x ↦ H α x i j) (fun x ↦ G x α i) (ball 0 r₀)
  /-- `∇u ∈ L²(D)`. -/
  grad_L2 : ∀ α i, MemLp (fun x ↦ G x α i) 2 (volume.restrict (ball 0 r₀))
  /-- `∇²u ∈ L²(D)`. -/
  hess_L2 : ∀ α i j, MemLp (fun x ↦ H α x i j) 2 (volume.restrict (ball 0 r₀))

/-- The energy `E_h(u) = ∫_D |(∇u)ᵀ ∇u - Id|² + h² |∇²u|²` of a Sobolev map, computed from its weak
derivatives `G = ∇u` and `H α = ∇²u^α`. -/
def sobolevEnergy (r₀ h : ℝ) (G : ℝ² → Matrix (Fin 3) (Fin 2) ℝ)
    (H : Fin 3 → ℝ² → Matrix (Fin 2) (Fin 2) ℝ) : ℝ≥0∞ :=
  ∫⁻ x in ball 0 r₀, ENNReal.ofReal (sqNorm ((G x)ᵀ * G x - 1) + h ^ 2 * ∑ α, sqNorm (H α x))

/-! ## The theorems -/

/-! ### Theorem 1.1: confinement of elastic disks -/

/-- **Theorem 1.1, the lower bound in (1.3)** (S. Conti, P. Dondl). For every `η ∈ (0, 1)` there is
`c > 0` such that for `0 < h ≤ r₀` every `u ∈ W^{2,2}(D; ℝ³)` which maps the closed disk into the
closed ball of radius `η r₀` has energy `E_h(u) ≥ c h² log(r₀/h)`. -/
def ConfinementLowerBound : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ c : ℝ, 0 < c ∧ ∀ r₀ h : ℝ, 0 < h → h ≤ r₀ →
    ∀ u G H, IsW22Disk r₀ u G H → MapsTo u (closedBall 0 r₀) (closedBall 0 (η * r₀)) →
      ENNReal.ofReal (c * h ^ 2 * log (r₀ / h)) ≤ sobolevEnergy r₀ h G H

/-- **Theorem 1.1, the upper bound in (1.3)** (confinement of physical disks). For every
`η ∈ (0, 1)` there are `C` and `c₀ > 0` such that for `0 < h < c₀ r₀` there is a physical disk `u`
of thickness `2h`, with values in the open ball of radius `η r₀`, such that `S(u) ≤ C h²` and
`B(u) ≤ C log(r₀/h)`. -/
def PhysicalConfinement : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ r₀ h : ℝ, 0 < h → h < c₀ * r₀ →
    ∃ u : ℝ² → ℝ³, IsPhysicalDisk r₀ h u ∧ MapsTo u (closedBall 0 r₀) (ball 0 (η * r₀)) ∧
      stretching r₀ u ≤ C * h ^ 2 ∧ bending r₀ u ≤ C * log (r₀ / h)

/-- **Theorem 1.1, (1.4)** (confinement of free disks). There is a constant `C` such that for
`0 < η < 1` and `0 < h < η r₀` there is a smooth map `u`, with values in the open ball of radius
`η r₀`, such that `S(u) + h² B(u) ≤ C (h²/η²) (1 + log(η r₀/h))`. -/
def FreeConfinement : Prop :=
  ∃ C : ℝ, ∀ η r₀ h : ℝ, 0 < η → η < 1 → 0 < h → h < η * r₀ →
    ∃ u : ℝ² → ℝ³, ContDiff ℝ ∞ u ∧ MapsTo u (closedBall 0 r₀) (ball 0 (η * r₀)) ∧
      stretching r₀ u + h ^ 2 * bending r₀ u ≤ C * (h ^ 2 / η ^ 2) * (1 + log (η * r₀ / h))

/-! ### Theorem 1.3 and Corollary 1.4: the exact solutions -/

/-- **Theorem 1.3** (periodic compression). There are Lipschitz maps `F : ℝ² → ℝ`, `V : ℝ² → ℝ²`
which solve the von Kármán equation `sym ∇V = ∇F ⊗ ∇F` almost everywhere, such that `F` and
`V(q) - q` are `ℤ²`-periodic, and the Hessian of `F` is in weak `L²`. -/
def VonKarmanSolution : Prop :=
  ∃ (F : ℝ² → ℝ) (V : ℝ² → ℝ²), (∃ K, LipschitzWith K F) ∧ (∃ K, LipschitzWith K V) ∧
    (∀ᵐ q, sym (grad V q) = Matrix.vecMulVec (scalarGrad F q) (scalarGrad F q)) ∧
    (∀ q i, F (q + e i) = F q ∧ V (q + e i) = V q + e i) ∧
    HessianInWeakL2 F

/-- **Corollary 1.4** (periodic isometry). There is a `ℤ²`-periodic Lipschitz map `U : ℝ² → ℝ³` with
`(∇U)ᵀ ∇U = Id` almost everywhere, such that the Hessian of `U` is in weak `L²`. (The last condition
is stated for the three components of `U`, which is equivalent.) -/
def PeriodicIsometry : Prop :=
  ∃ U : ℝ² → ℝ³, (∃ K, LipschitzWith K U) ∧ (∀ x i, U (x + e i) = U x) ∧
    (∀ᵐ x, (grad U x)ᵀ * grad U x = 1) ∧ ∀ α, HessianInWeakL2 fun x ↦ U x α

/-! ### An additional result: compression in the von Kármán theory -/

/-- The von Kármán energy `∫_{B₁} |∇w + (∇w)ᵀ + ∇f ⊗ ∇f|² + h² |∇²f|²`, with `w` the displacement
in the plane and `f` the displacement out of the plane. -/
def vonKarmanEnergy (h : ℝ) (w : ℝ² → ℝ²) (f : ℝ² → ℝ) : ℝ :=
  ∫ x in ball 0 1,
    sqNorm (grad w x + (grad w x)ᵀ + Matrix.vecMulVec (scalarGrad f x) (scalarGrad f x)) +
      h ^ 2 * sqNormHess f x

/-- **Compression** (not in the paper). Let `M` be symmetric and positive definite. There is `C`
such that for `0 < h ≤ ε ≤ 1` there are smooth `w, f` with `|w(q) + ½ M q| + |f(q)| ≤ ε` for all
`q ∈ ℝ²`, and von Kármán energy at most `C (h²/ε²) (1 + log(ε/h))`. -/
def VonKarmanCompression : Prop :=
  ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.PosDef →
    ∃ C : ℝ, ∀ h ε : ℝ, 0 < h → h ≤ ε → ε ≤ 1 →
      ∃ (w : ℝ² → ℝ²) (f : ℝ² → ℝ), ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ f ∧
        (∀ q, ‖w q + (1 / 2 : ℝ) • M.toEuclideanLin q‖ + |f q| ≤ ε) ∧
        vonKarmanEnergy h w f ≤ C * (h ^ 2 / ε ^ 2) * (1 + log (ε / h))

end Confinement
