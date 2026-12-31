/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Bump
import Confinement.Filling.Local

/-!
# The constant mode

[CM], (6.4), (6.5). In a tooth of the cap one adds `± f / 2` to the scalar of the rounded crease
`(H, Z)`. The sign is the one of the curvature across the crease. The new pair has a positive
defect, which is comparable to `f`.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Mode

variable (x₀ w l σ : ℝ)

/-- The coordinate in the tooth with midpoint `x₀` and half-width `w`. -/
noncomputable def ξ (q : ℝ²) : ℝ := (q 0 - x₀) / w

/-- The increment of the scalar; `l` is the slope of the tooth, `σ` the sign. -/
noncomputable def L (q : ℝ²) : ℝ := σ * (w * l) * (bf (ξ x₀ w q) / 2)

/-- The increment of the vector, besides `2 L ∇H`. -/
noncomputable def W (j : Fin 2) (q : ℝ²) : ℝ :=
  if j = 0 then w * l ^ 2 * (bR (ξ x₀ w q) / 4 + bF (ξ x₀ w q) / 2) else 0

variable {x₀ w l σ}

lemma hasFDerivAt_ξ (q : ℝ²) : HasFDerivAt (ξ x₀ w) ((1 / w) • co 0) q := by
  refine (((hasFDerivAt_co 0 q).sub_const x₀).mul_const (1 / w)).congr_of_eventuallyEq
    (.of_forall fun y ↦ ?_)
  change (y 0 - x₀) / w = (y 0 - x₀) * (1 / w)
  rw [mul_one_div]

/-- **The defect of the constant mode**, [CM], Section 6.1. -/
theorem defect (hw : w ≠ 0) (hσ : σ ^ 2 = 1) {H : ℝ² → ℝ}
    {Z : Fin 2 → ℝ² → ℝ} {q : ℝ²} {T : Fin 2 → ℝ² →L[ℝ] ℝ}
    (hH : DifferentiableAt ℝ H q) (hT : ∀ j, HasFDerivAt (fun y ↦ fderiv ℝ H y (e j)) (T j) q)
    (hZ : ∀ j, DifferentiableAt ℝ (Z j) q) (d : ℝ²) : qs (fun y ↦ H y + L x₀ w l σ y)
    (fun j y ↦ Z j y + 2 * L x₀ w l σ y * fderiv ℝ H y (e j) + W x₀ w l j y) q d =
    qs H Z q d + l ^ 2 * (bf (ξ x₀ w q) / 2) * d 0 ^ 2 +
    σ * (w * l) * bf (ξ x₀ w q) * (T 0 d * d 0 + T 1 d * d 1) := by
  have h1 := hasFDerivAt_ξ (x₀ := x₀) (w := w) q
  have hL : HasFDerivAt (L x₀ w l σ) _ q :=
    (((bf_deriv _).comp_hasFDerivAt q h1).mul_const (1 / 2)).const_mul (σ * (w * l))
      |>.congr_of_eventuallyEq (.of_forall fun y ↦ by
      change σ * (w * l) * (bf (ξ x₀ w y) / 2) = σ * (w * l) * (bf (ξ x₀ w y) * (1 / 2)); ring)
  have hW0 : HasFDerivAt (W x₀ w l 0) _ q :=
    ((((bR_deriv _).comp_hasFDerivAt q h1).mul_const (1 / 4)).add
      (((bF_deriv _).comp_hasFDerivAt q h1).mul_const (1 / 2))).const_mul (w * l ^ 2)
      |>.congr_of_eventuallyEq (.of_forall fun y ↦ by
        change w * l ^ 2 * (bR (ξ x₀ w y) / 4 + bF (ξ x₀ w y) / 2) =
          w * l ^ 2 * (bR (ξ x₀ w y) * (1 / 4) + bF (ξ x₀ w y) * (1 / 2))
        ring)
  have hW1 : HasFDerivAt (W x₀ w l 1) (0 : ℝ² →L[ℝ] ℝ) q :=
    (hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq (.of_forall fun y ↦ by simp [W])
  have hW : ∀ j, DifferentiableAt ℝ (W x₀ w l j) q :=
    Fin.forall_fin_two.2 ⟨hW0.differentiableAt, hW1.differentiableAt⟩
  rw [qs_LW hH hT hZ hL.differentiableAt hW, hL.fderiv, hW0.fderiv, hW1.fderiv, L]
  simp
  field_simp
  linear_combination (-(4 * l ^ 2 * bb (ξ x₀ w q) ^ 2 * d 0 ^ 2)) * hσ

/-- The three terms in [CM], Section 6.1, for `S / λ²`. Here `φ = f`, `h` is the contribution of the
rounding, `a`, `b` come from the second derivatives of `H`, and `k` is the curvature across the
crease. -/
theorem long {φ h a b k c η : ℝ} (hφ : 0 ≤ φ) (hc : 0 < c) (hc1 : c ≤ 1 / 2) (hη : 4 * η ≤ c)
    (hh : |h| ≤ η * φ) (ha : |a| ≤ η) (hb : |b| ≤ η) (hk : c ≤ k) (x y : ℝ) :
    c / 4 * φ * (x ^ 2 + y ^ 2) ≤ (φ / 2 + h + a * φ) * x ^ 2 + 2 * b * φ * x * y + k * φ * y ^ 2 ∧
    (φ / 2 + h + a * φ) * x ^ 2 + 2 * b * φ * x * y + k * φ * y ^ 2 ≤
    (1 + k) * φ * (x ^ 2 + y ^ 2) := by
  have h1 := abs_le.1 hh
  have h2 := abs_le.1 ha
  have h3 : |2 * b * x * y| ≤ η * (x ^ 2 + y ^ 2) := by
    have h4 : |2 * x * y| ≤ x ^ 2 + y ^ 2 :=
      abs_le.2 ⟨by nlinarith [sq_nonneg (x + y)], by nlinarith [sq_nonneg (x - y)]⟩
    calc |2 * b * x * y| = |b| * |2 * x * y| := by rw [← abs_mul]; congr 1; ring
      _ ≤ _ := mul_le_mul hb h4 (abs_nonneg _) ((abs_nonneg _).trans hb)
  have h5 := abs_le.1 h3
  have p1 : 0 ≤ φ * x ^ 2 := by positivity
  have p2 : 0 ≤ φ * y ^ 2 := by positivity
  have q1 := mul_le_mul_of_nonneg_left h5.1 hφ
  have q2 := mul_le_mul_of_nonneg_left h5.2 hφ
  have q3 := mul_le_mul_of_nonneg_right h1.1 (sq_nonneg x)
  have q4 := mul_le_mul_of_nonneg_right h1.2 (sq_nonneg x)
  have q5 := mul_le_mul_of_nonneg_right h2.1 p1
  have q6 := mul_le_mul_of_nonneg_right h2.2 p1
  have q7 := mul_le_mul_of_nonneg_right hk p2
  have q8 := mul_le_mul_of_nonneg_right hη p1
  have q9 := mul_le_mul_of_nonneg_right hη p2
  have r1 := mul_le_mul_of_nonneg_right hc1 p1
  have r2 := mul_le_mul_of_nonneg_right hc1 p2
  have r3 := mul_nonneg hc.le p1
  have r4 := mul_nonneg hc.le p2
  constructor <;> nlinarith

end Mode

end Confinement
