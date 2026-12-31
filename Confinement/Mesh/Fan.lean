/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Affine

/-!
# Moving the pieces towards the sites

[CM], Section 4.4. On the sector of a site the pair `(G, Z)` is replaced by the pair (4.3). It
depends on the value of the given pair at the site, on its slope there and on an infinitesimal
rotation. These data are a `SiteJet`. We show that the new pair is exact, and that the pairs of two
sites differ by one change of gauge, with an explicit formula. So the change of gauge is the same on
both sides of a crease.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The data at a site. -/
structure SiteJet where
  /-- the site -/
  x : ℝ²
  /-- the slope -/
  p : ℝ²
  /-- the scalar -/
  f : ℝ
  /-- the vector -/
  v : ℝ²
  /-- the infinitesimal rotation -/
  w : ℝ

namespace SiteJet

/-- The scalar in (4.3), as a function of the point and of the value `G` there. -/
noncomputable def fG (r : ℝ) (a : SiteJet) (q : ℝ²) (G : ℝ) : ℝ :=
  r * G + (1 - r) * (a.f + ⟪a.p, q - a.x⟫)

/-- The vector in (4.3). -/
noncomputable def fZ (r : ℝ) (a : SiteJet) (q : ℝ²) (G : ℝ) (Z : ℝ²) : ℝ² :=
  r ^ 2 • Z + (2 * r * (1 - r) * (G - a.f)) • a.p + ((1 - r) ^ 2 * ⟪a.p, q - a.x⟫) • a.p +
    (1 - r ^ 2) • (a.v + a.w • J (q - a.x))

/-- The linear part of the new scalar. -/
noncomputable def lG (r : ℝ) (a : SiteJet) (g d : ℝ²) : ℝ := ⟪r • g + (1 - r) • a.p, d⟫

/-- The linear part of the new vector. `b` is the increment of `Z` in direction `d`. -/
noncomputable def lZ (r : ℝ) (a : SiteJet) (g b d : ℝ²) : ℝ² :=
  r ^ 2 • b + (2 * r * (1 - r) * ⟪g, d⟫) • a.p + ((1 - r) ^ 2 * ⟪a.p, d⟫) • a.p +
    ((1 - r ^ 2) * a.w) • J d

/-- The new pair is affine if the given pair is affine. -/
lemma fG_add (r : ℝ) (a : SiteJet) (q g d : ℝ²) (G : ℝ) :
    a.fG r (q + d) (G + ⟪g, d⟫) = a.fG r q G + a.lG r g d := by
  simp only [fG, lG, inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma fZ_add (r : ℝ) (a : SiteJet) (q g b d : ℝ²) (G : ℝ) (Z : ℝ²) :
    a.fZ r (q + d) (G + ⟪g, d⟫) (Z + b) = a.fZ r q G Z + a.lZ r g b d := by
  ext i
  simp only [fZ, lZ, inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring

/-- **The new pair is exact.** -/
theorem exact (r : ℝ) (a : SiteJet) {g b d : ℝ²} (h : ⟪b, d⟫ = ⟪g, d⟫ ^ 2) :
    ⟪a.lZ r g b d, d⟫ = a.lG r g d ^ 2 := by
  have h' : b 0 * d 0 + b 1 * d 1 = (g 0 * d 0 + g 1 * d 1) ^ 2 := by
    rwa [inner_two, inner_two] at h
  simp only [lZ, lG, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination r ^ 2 * h'

/-! ### Two sites -/

variable (a b : SiteJet)

/-- The difference of the scalars, in the centered gauge at the first site. -/
noncomputable def dE : ℝ := b.f - a.f - ⟪a.p, b.x - a.x⟫

/-- The difference of the vectors, in the centered gauge at the first site. -/
noncomputable def dU : ℝ² :=
  b.v - a.v - (2 * (b.f - a.f)) • a.p + ⟪a.p, b.x - a.x⟫ • a.p - a.w • J (b.x - a.x)

/-- The difference of the rotations, in the centered gauge at the first site. -/
noncomputable def dW : ℝ := b.w - a.w - (a.p 1 * b.p 0 - a.p 0 * b.p 1)

/-- The difference of the scalars is affine and does not depend on `G`. -/
theorem fG_sub (r : ℝ) (q : ℝ²) (G : ℝ) :
    b.fG r q G - a.fG r q G = (1 - r) * (dE a b + ⟪b.p - a.p, q - b.x⟫) := by
  simp only [fG, dE, inner_two, PiLp.sub_apply]
  ring

/-- **The difference of the vectors**, in the centered gauge at the first site. -/
theorem fZ_sub (r : ℝ) (q : ℝ²) (G : ℝ) (Z : ℝ²) :
    b.fZ r q G Z - a.fZ r q G Z - (2 * (b.fG r q G - a.fG r q G)) • a.p =
      (2 * r * (1 - r) * (G - a.f - ⟪a.p, q - a.x⟫ - dE a b)) • (b.p - a.p) +
      ((1 - r) ^ 2 * ⟪b.p - a.p, q - b.x⟫) • (b.p - a.p) +
      (1 - r ^ 2) • (dU a b + dW a b • J (q - b.x)) := by
  ext i
  simp only [fZ, fG, dE, dU, dW, inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring

/-- **The pairs of two sites differ by one change of gauge**: with `π = (1 - r)(p_b - p_a)` the
difference of the scalars is an affine function with slope `π`, and the vector changes by
`2 π G_a + (π ⊗ π) q + R q + v`, with an infinitesimal rotation `R` and a vector `v` which do not
depend on `G`, `Z` and `q`. -/
theorem gauge (r : ℝ) : ∃ (c ω : ℝ) (v : ℝ²), ∀ (q : ℝ²) (G : ℝ) (Z : ℝ²),
    b.fG r q G = a.fG r q G + ⟪(1 - r) • (b.p - a.p), q⟫ + c ∧
    b.fZ r q G Z = a.fZ r q G Z + (2 * a.fG r q G) • ((1 - r) • (b.p - a.p)) +
      ⟪(1 - r) • (b.p - a.p), q⟫ • ((1 - r) • (b.p - a.p)) + ω • J q + v := by
  refine ⟨(1 - r) * (dE a b - ⟪b.p - a.p, b.x⟫),
    (1 - r ^ 2) * (b.w - a.w) + (1 - r) ^ 2 * (a.p 1 * b.p 0 - a.p 0 * b.p 1),
    b.fZ r 0 0 0 - a.fZ r 0 0 0 - (2 * a.fG r 0 0) • ((1 - r) • (b.p - a.p)), fun q G Z ↦ ⟨?_, ?_⟩⟩
  · simp only [fG, dE, inner_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · ext i
    simp only [fZ, fG, inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring

end SiteJet

end Confinement
