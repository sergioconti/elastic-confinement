/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Gauge

/-!
# The pairs next to an exact side

[CM], Section 5.1: the change (5.2) of an exact pair, the choice of `L`, `W` along a
piece of an exact side, and the models at a knot. The side is contained in the line `q 1 = 0`.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The coordinate functions. -/
noncomputable abbrev co (j : Fin 2) : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj j

lemma hasFDerivAt_co (j : Fin 2) (q : ℝ²) : HasFDerivAt (fun q : ℝ² ↦ q j) (co j) q :=
  (co j).hasFDerivAt

lemma clm_co (T : ℝ² →L[ℝ] ℝ) (d : ℝ²) : T d = T (e 0) * d 0 + T (e 1) * d 1 := by
  conv_lhs => rw [show d = d 0 • (e 0 : ℝ²) + d 1 • e 1 by ext j; fin_cases j <;> simp [e]]
  simp
  ring

/-- **[CM], (5.2)**: the change of the defect if `(g,v)` is replaced by
`(g + L, v + 2 L ∇g + W)`. -/
theorem qs_LW {g L : ℝ² → ℝ} {Z W : Fin 2 → ℝ² → ℝ} {y : ℝ²} {H : Fin 2 → ℝ² →L[ℝ] ℝ}
    (hg : DifferentiableAt ℝ g y) (hH : ∀ j, HasFDerivAt (fun y ↦ fderiv ℝ g y (e j)) (H j) y)
    (hZ : ∀ j, DifferentiableAt ℝ (Z j) y) (hL : DifferentiableAt ℝ L y)
    (hW : ∀ j, DifferentiableAt ℝ (W j) y) (d : ℝ²) :
    qs (fun y ↦ g y + L y) (fun j y ↦ Z j y + 2 * L y * fderiv ℝ g y (e j) + W j y) y d =
      qs g Z y d + (fderiv ℝ (W 0) y d * d 0 + fderiv ℝ (W 1) y d * d 1) +
        2 * L y * (H 0 d * d 0 + H 1 d * d 1) - fderiv ℝ L y d ^ 2 := by
  have h1 : ∀ j, HasFDerivAt (fun y ↦ Z j y + 2 * L y * fderiv ℝ g y (e j) + W j y)
      (fderiv ℝ (Z j) y + ((2 * L y) • H j + fderiv ℝ g y (e j) • ((2 : ℝ) • fderiv ℝ L y)) +
        fderiv ℝ (W j) y) y := fun j ↦
    ((hZ j).hasFDerivAt.add ((hL.hasFDerivAt.const_mul 2).mul (hH j))).add (hW j).hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ g y + L y) (fderiv ℝ g y + fderiv ℝ L y) y :=
    hg.hasFDerivAt.add hL.hasFDerivAt
  simp only [qs, (h1 0).fderiv, (h1 1).fderiv, h2.fderiv, add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (-(2 * fderiv ℝ L y d)) * clm_co (fderiv ℝ g y) d

/-- **[CM], proof of Lemma 5.1, the choice along a piece.** Here `κ` is the curvature on the side
and `κ (d 0 + μ d 1)²` is the Hessian of the exact pair on the side. The leading term of the change
of the defect is `κ² (q 1)² |d|²`. The rest contains `(q 1)³`, or the difference of the Hessians at
`q` and at the side. -/
theorem defect_ord {κ μ : ℝ → ℝ} {κ' μ' : ℝ} {q : ℝ²} (hκ : HasDerivAt κ κ' (q 0))
    (hμ : HasDerivAt μ μ' (q 0)) (B : ℝ) (d : ℝ²) :
    fderiv ℝ (fun q : ℝ² ↦ -(2 / 3) * (κ (q 0) ^ 2 * μ (q 0)) * q 1 ^ 3) q d * d 0 +
      fderiv ℝ (fun q : ℝ² ↦ 1 / 3 * (κ (q 0) ^ 2 * (2 - μ (q 0) ^ 2)) * q 1 ^ 3) q d * d 1 +
      2 * (1 / 2 * κ (q 0) * q 1 ^ 2) * B -
      fderiv ℝ (fun q : ℝ² ↦ 1 / 2 * κ (q 0) * q 1 ^ 2) q d ^ 2 =
    κ (q 0) ^ 2 * q 1 ^ 2 * ‖d‖ ^ 2 +
      κ (q 0) * q 1 ^ 2 * (B - κ (q 0) * (d 0 + μ (q 0) * d 1) ^ 2) +
      q 1 ^ 3 * (-(2 / 3) * (2 * κ (q 0) * κ' * μ (q 0) + κ (q 0) ^ 2 * μ') * d 0 ^ 2 +
        (1 / 3 * (2 * κ (q 0) * κ' * (2 - μ (q 0) ^ 2) - 2 * κ (q 0) ^ 2 * μ (q 0) * μ') -
          κ (q 0) * κ') * d 0 * d 1 - 1 / 4 * κ' ^ 2 * q 1 * d 0 ^ 2) := by
  have h0 := hasFDerivAt_co 0 q
  have h1 := hasFDerivAt_co 1 q
  have k := hκ.comp_hasFDerivAt q h0
  have n := hμ.comp_hasFDerivAt q h0
  have e0 := (((k.pow 2).mul n).const_mul (-(2 / 3))).mul (h1.pow 3)
  have e1 := (((k.pow 2).mul ((n.pow 2).const_sub 2)).const_mul (1 / 3)).mul (h1.pow 3)
  have e2 := (k.const_mul (1 / 2)).mul (h1.pow 2)
  have f0 : fderiv ℝ (fun q : ℝ² ↦ -(2 / 3) * (κ (q 0) ^ 2 * μ (q 0)) * q 1 ^ 3) q = _ := e0.fderiv
  have f1 : fderiv ℝ (fun q : ℝ² ↦ 1 / 3 * (κ (q 0) ^ 2 * (2 - μ (q 0) ^ 2)) * q 1 ^ 3) q = _ :=
    e1.fderiv
  have f2 : fderiv ℝ (fun q : ℝ² ↦ 1 / 2 * κ (q 0) * q 1 ^ 2) q = _ := e2.fderiv
  rw [f0, f1, f2, normSq]
  simp
  ring

/-! ### The models at a knot -/

/-- The vector field of the models at a knot. -/
noncomputable def knotV (a : ℝ) (j : Fin 2) (q : ℝ²) : ℝ :=
  if j = 0 then a ^ 2 * (4 / 3 * q 0 ^ 3 + 4 * q 0 * q 1 ^ 2) else a ^ 2 * (8 / 3 * q 1 ^ 3)

lemma knotV_form (a : ℝ) (q d : ℝ²) : fderiv ℝ (knotV a 0) q d * d 0 +
    fderiv ℝ (knotV a 1) q d * d 1 =
      4 * a ^ 2 * ((q 0 ^ 2 + q 1 ^ 2) * d 0 ^ 2 + 2 * q 0 * q 1 * d 0 * d 1 +
        2 * q 1 ^ 2 * d 1 ^ 2) := by
  have h0 := hasFDerivAt_co 0 q
  have h1 := hasFDerivAt_co 1 q
  have e0 := (((h0.pow 3).const_mul (4 / 3)).add
    ((h0.const_mul 4).mul (h1.pow 2))).const_mul (a ^ 2)
  have e1 := ((h1.pow 3).const_mul (8 / 3)).const_mul (a ^ 2)
  have f0 : fderiv ℝ (knotV a 0) q = _ := e0.fderiv
  have f1 : fderiv ℝ (knotV a 1) q = _ := e1.fderiv
  rw [f0, f1]
  simp
  ring

/-- The scalar at a knot where the curvature changes sign. On the side it is `a x |x|`. -/
noncomputable def knotG (a : ℝ) (q : ℝ²) : ℝ := a * (q 0 * √(q 0 ^ 2 + 2 * q 1 ^ 2))

lemma knotG_side (a : ℝ) {q : ℝ²} (hq : q 1 = 0) : knotG a q = a * (q 0 * |q 0|) := by
  simp [knotG, hq, Real.sqrt_sq_eq_abs]

/-- **The model at a knot** where the curvature changes sign. -/
theorem qs_knot_b (a : ℝ) {q : ℝ²} (hq : 0 < q 0 ^ 2 + 2 * q 1 ^ 2) (d : ℝ²) :
    qs (knotG a) (knotV a) q d = 4 * a ^ 2 * q 1 ^ 2 / (q 0 ^ 2 + 2 * q 1 ^ 2) *
      ((q 0 ^ 2 + q 1 ^ 2) * d 0 ^ 2 + 2 * q 0 * q 1 * d 0 * d 1 +
        (q 0 ^ 2 + 4 * q 1 ^ 2) * d 1 ^ 2) := by
  have h0 := hasFDerivAt_co 0 q
  have h1 := hasFDerivAt_co 1 q
  have e2 := (h0.mul (((h0.pow 2).add ((h1.pow 2).const_mul 2)).sqrt hq.ne')).const_mul a
  have f2 : fderiv ℝ (knotG a) q = _ := e2.fderiv
  set ρ := √(q 0 ^ 2 + 2 * q 1 ^ 2) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hq
  have hρ2 : ρ ^ 2 = q 0 ^ 2 + 2 * q 1 ^ 2 := Real.sq_sqrt hq.le
  have h3 : fderiv ℝ (knotG a) q d =
      a * (((ρ ^ 2 + q 0 ^ 2) * d 0 + 2 * q 0 * q 1 * d 1) / ρ) := by
    rw [f2]
    simp [← hρ]
    field_simp
    ring
  have hne := hq.ne'
  rw [qs, knotV_form, h3, mul_pow, div_pow, hρ2, div_mul_eq_mul_div, eq_div_iff hne, sub_mul,
    mul_div_assoc', div_mul_cancel₀ _ hne]
  ring

/-- In the model at a knot the defect is comparable to `(q 1)²`. -/
theorem qs_knot_b_bounds (a : ℝ) {q : ℝ²} (hq : 0 < q 0 ^ 2 + 2 * q 1 ^ 2) (d : ℝ²) :
    8 / 5 * a ^ 2 * q 1 ^ 2 * ‖d‖ ^ 2 ≤ qs (knotG a) (knotV a) q d ∧
      qs (knotG a) (knotV a) q d ≤ 10 * a ^ 2 * q 1 ^ 2 * ‖d‖ ^ 2 := by
  rw [qs_knot_b a hq, normSq, div_mul_eq_mul_div (4 * a ^ 2 * q 1 ^ 2)]
  have ha : 0 ≤ a ^ 2 * q 1 ^ 2 := by positivity
  have k1 : 0 ≤ (3 * q 0 ^ 2 + q 1 ^ 2) * d 0 ^ 2 + 10 * q 0 * q 1 * d 0 * d 1 +
      (3 * q 0 ^ 2 + 16 * q 1 ^ 2) * d 1 ^ 2 := by
    nlinarith [sq_nonneg (q 1 * d 0 + 4 * q 0 * d 1), sq_nonneg (q 0 * d 0 + q 1 * d 1),
      sq_nonneg (q 1 * d 0 + q 0 * d 1), sq_nonneg (q 0 * d 1), sq_nonneg (q 1 * d 1),
      sq_nonneg (q 0 * d 0), sq_nonneg (q 1 * d 0), sq_nonneg (q 0 * d 0 + 2 * q 1 * d 1)]
  have k2 : 0 ≤ (3 * q 0 ^ 2 + 8 * q 1 ^ 2) * d 0 ^ 2 - 4 * q 0 * q 1 * d 0 * d 1 +
      (3 * q 0 ^ 2 + 2 * q 1 ^ 2) * d 1 ^ 2 := by
    nlinarith [sq_nonneg (q 0 * d 0 - q 1 * d 1), sq_nonneg (q 1 * d 0 - q 0 * d 1),
      sq_nonneg (q 0 * d 1), sq_nonneg (q 1 * d 1), sq_nonneg (q 0 * d 0), sq_nonneg (q 1 * d 0)]
  constructor
  · rw [le_div_iff₀ hq]
    linarith [mul_nonneg ha k1]
  · rw [div_le_iff₀ hq]
    linarith [mul_nonneg ha k2]

/-! ### The model at a corner -/

/-- **The model at a corner**, in polar coordinates: `G = r² g(φ)` and `V = r³ (m₁ e_r + m₂ e_φ)`.
The only property of the angle `φ` which is used is its derivative. The three equations say that the
entries of `S(G,V)` are those of `r² h Id`. -/
theorem qs_corner {φ : ℝ² → ℝ} {g m₁ m₂ : ℝ → ℝ} {g' m₁' m₂' h : ℝ} {q : ℝ²}
    (hq : 0 < q 0 ^ 2 + q 1 ^ 2)
    (hφ : HasFDerivAt φ ((q 0 ^ 2 + q 1 ^ 2)⁻¹ • (q 0 • co 1 - q 1 • co 0)) q)
    (hg : HasDerivAt g g' (φ q)) (hm₁ : HasDerivAt m₁ m₁' (φ q)) (hm₂ : HasDerivAt m₂ m₂' (φ q))
    (e₁ : 3 * m₁ (φ q) = 4 * g (φ q) ^ 2 + h) (e₂ : 2 * m₂ (φ q) = 4 * g (φ q) * g' - m₁')
    (e₃ : m₂' + m₁ (φ q) - g' ^ 2 = h) (d : ℝ²) :
    qs (fun q ↦ (q 0 ^ 2 + q 1 ^ 2) * g (φ q)) (fun j q ↦ (q 0 ^ 2 + q 1 ^ 2) *
      (if j = 0 then m₁ (φ q) * q 0 - m₂ (φ q) * q 1 else m₁ (φ q) * q 1 + m₂ (φ q) * q 0)) q d =
      (q 0 ^ 2 + q 1 ^ 2) * h * ‖d‖ ^ 2 := by
  have h0 := hasFDerivAt_co 0 q
  have h1 := hasFDerivAt_co 1 q
  have hr := (h0.pow 2).add (h1.pow 2)
  have k := hg.comp_hasFDerivAt q hφ
  have n₁ := hm₁.comp_hasFDerivAt q hφ
  have n₂ := hm₂.comp_hasFDerivAt q hφ
  have f0 : fderiv ℝ (fun q : ℝ² ↦ (q 0 ^ 2 + q 1 ^ 2) * (m₁ (φ q) * q 0 - m₂ (φ q) * q 1)) q = _ :=
    (hr.mul ((n₁.mul h0).sub (n₂.mul h1))).fderiv
  have f1 : fderiv ℝ (fun q : ℝ² ↦ (q 0 ^ 2 + q 1 ^ 2) * (m₁ (φ q) * q 1 + m₂ (φ q) * q 0)) q = _ :=
    (hr.mul ((n₁.mul h1).add (n₂.mul h0))).fderiv
  have f2 : fderiv ℝ (fun q : ℝ² ↦ (q 0 ^ 2 + q 1 ^ 2) * g (φ q)) q = _ := (hr.mul k).fderiv
  -- the radial and the angular component of `d`
  set r := q 0 ^ 2 + q 1 ^ 2 with hrd
  set a := q 0 * d 0 + q 1 * d 1 with ha
  set b := q 0 * d 1 - q 1 * d 0 with hb
  have g0 : fderiv ℝ (fun q : ℝ² ↦ (q 0 ^ 2 + q 1 ^ 2) * g (φ q)) q d =
      2 * a * g (φ q) + g' * b := by
    rw [f2]
    simp [← hrd]
    field_simp
    ring
  have g1 : fderiv ℝ (fun q : ℝ² ↦ (q 0 ^ 2 + q 1 ^ 2) * (m₁ (φ q) * q 0 - m₂ (φ q) * q 1)) q d =
      2 * a * (m₁ (φ q) * q 0 - m₂ (φ q) * q 1) + r * (m₁ (φ q) * d 0 - m₂ (φ q) * d 1) +
        b * (m₁' * q 0 - m₂' * q 1) := by
    rw [f0]
    simp [← hrd]
    field_simp
    ring
  have g2 : fderiv ℝ (fun q : ℝ² ↦ (q 0 ^ 2 + q 1 ^ 2) * (m₁ (φ q) * q 1 + m₂ (φ q) * q 0)) q d =
      2 * a * (m₁ (φ q) * q 1 + m₂ (φ q) * q 0) + r * (m₁ (φ q) * d 1 + m₂ (φ q) * d 0) +
        b * (m₁' * q 1 + m₂' * q 0) := by
    rw [f1]
    simp [← hrd]
    field_simp
    ring
  have hab : r * (d 0 ^ 2 + d 1 ^ 2) = a ^ 2 + b ^ 2 := by rw [hrd, ha, hb]; ring
  simp only [qs, ite_true, one_ne_zero, ite_false, g0, g1, g2, normSq]
  linear_combination a ^ 2 * e₁ + a * b * e₂ + b ^ 2 * e₃ + (m₁ (φ q) - h) * hab

/-- The three equations reduce to one linear equation of second order for `h`. -/
lemma corner_ode {g g' g'' h h'' : ℝ}
    (H : (h'' - (4 * g' ^ 2 + 4 * g * g'')) + 4 * (h - 2 * g ^ 2) = -6 * g' ^ 2) :
    -- `m₁ = (4 g² + h) / 3`, `m₂ = 2 g g' - m₁' / 2`, and `m₂'` is the first term
    (2 * g' ^ 2 + 2 * g * g'' - (8 * g' ^ 2 + 8 * g * g'' + h'') / 6) + (4 * g ^ 2 + h) / 3 -
      g' ^ 2 = h := by
  linarith

end Confinement
