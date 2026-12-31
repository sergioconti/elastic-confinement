/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Star
import Confinement.Mesh.Unit

/-!
# The gradient of the reference pair in the coordinates of an edge

[CM], Section 4.2. The gradient of the reference pair is `(s, σ b)` on the triangle with an endpoint
`s`, a node and a center on the side `σ`, with `b > 1`, and `(-s, 0)` on the triangle with the
endpoint `s` and the two nodes.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma clm_two (g : ℝ² →L[ℝ] ℝ) (v : ℝ²) : g v = v 0 * g !₂[1, 0] + v 1 * g !₂[0, 1] := by
  have e : v = v 0 • (!₂[1, 0] : ℝ²) + v 1 • !₂[0, 1] := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The normal derivative of the reference pair on a triangle with a center. -/
noncomputable def ub (ρ : Bool → ℝ) (σ : Bool) : ℝ := (uR ρ σ + 1) / ρ σ

variable {ρ : Bool → ℝ} {g₀ : ℝ² →L[ℝ] ℝ}

lemma ub_spec (hρ : ∀ σ, 0 < ρ σ) (σ : Bool) :
    1 < ub ρ σ ∧ ρ σ + ub ρ σ = uR ρ σ * ub ρ σ := by
  have h0 := hρ σ
  have h1 := one_lt_uR hρ σ
  have h2 := uR_sq ρ σ
  have h3 : ρ σ < uR ρ σ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [h2]
    linarith
  refine ⟨by rw [ub, one_lt_div h0]; linarith, ?_⟩
  rw [ub]
  field_simp
  linear_combination -h2

/-- The gradient on a triangle with an endpoint, a node and a center. -/
lemma ref_outer (hρ : ∀ σ, 0 < ρ σ) {s σ : Bool} (h1 : g₀ (uM (uW ρ) σ - uE s) = 1)
    (h2 : g₀ (uC ρ σ - uE s) = uR ρ σ) (v : ℝ²) :
    g₀ v = bs s * v 0 + bs σ * ub ρ σ * v 1 := by
  have h0 := hρ σ
  have hR := one_lt_uR hρ σ
  rw [clm_two] at h1 h2
  simp only [uM, uE, uC, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h1 h2
  have hw : uW ρ σ * (uR ρ σ + 1) = 2 * ρ σ := by
    rw [uW]
    field_simp
  obtain ⟨x, hx⟩ : ∃ x, x = bs σ * g₀ !₂[0, 1] := ⟨_, rfl⟩
  have e1 : -(bs s * g₀ !₂[1, 0]) + uW ρ σ * x = 1 := by
    rw [hx]
    linear_combination h1
  have e2 : -(bs s * g₀ !₂[1, 0]) + ρ σ * x = uR ρ σ := by
    rw [hx]
    linear_combination h2
  have e3 : ρ σ * x = uR ρ σ + 1 := by
    refine mul_left_cancel₀ (sub_pos.2 hR).ne' ?_
    linear_combination (uR ρ σ + 1) * (e2 - e1) + x * hw
  have e4 : g₀ !₂[1, 0] = bs s := by
    linear_combination -bs s * (e2 - e3) - g₀ !₂[1, 0] * bs_sq s
  have e5 : g₀ !₂[0, 1] = bs σ * ub ρ σ := by
    rw [ub, ← e3, mul_div_cancel_left₀ _ h0.ne', hx]
    linear_combination -g₀ !₂[0, 1] * bs_sq σ
  rw [clm_two, e4, e5]
  ring

/-- The gradient on a triangle with the two nodes. -/
lemma ref_middle (hρ : ∀ σ, 0 < ρ σ) {s : Bool} (h1 : g₀ (uM (uW ρ) true - uE s) = 1)
    (h2 : g₀ (uM (uW ρ) false - uE s) = 1) (v : ℝ²) : g₀ v = -bs s * v 0 := by
  have w1 := uW_pos hρ true
  have w2 := uW_pos hρ false
  rw [clm_two] at h1 h2
  simp only [uM, uE, bs, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ite_true, Bool.false_eq_true, ite_false] at h1 h2
  have e1 : g₀ !₂[0, 1] = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (add_pos w1 w2).ne'
    linear_combination h1 - h2
  rw [e1] at h1
  have e2 : g₀ !₂[1, 0] = -bs s := by
    have : bs s * g₀ !₂[1, 0] = -1 := by
      rw [bs]
      linear_combination -h1
    linear_combination bs s * this - g₀ !₂[1, 0] * bs_sq s
  rw [clm_two, e1, e2]
  ring

/-- The points on two sides are on different sides of the segment between the common endpoint and
the center. -/
lemma Star.opposite {P : Fin 3 → ℝ²} {c : ℝ²} {M : Fin 3 → ℝ²}
    (h : Star P c M) {k l l' : Fin 3} (hl : l ≠ l')
    (hk : k ≠ l) (hk' : k ≠ l') : orient (P k) c (M l) * orient (P k) c (M l') < 0 := by
  have hD : 0 < orient (P 0) (P 1) (P 2) ^ 2 := by
    have := h.pos
    positivity
  have c0 := h.c_pos 0
  have c1 := h.c_pos 1
  have c2 := h.c_pos 2
  have key :
      ∀ x y : ℝ, 0 < x → 0 < y → ∀ z, z = -(orient (P 0) (P 1) (P 2) ^ 2 * (x * y)) → z < 0 :=
    fun x y hx hy z hz ↦ by
      rw [hz, neg_lt_zero]
      positivity
  have H : ∀ k l l' : Fin 3, l ≠ l' → k ≠ l → k ≠ l' → ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      orient (P k) c (M l) * orient (P k) c (M l') = -(orient (P 0) (P 1) (P 2) ^ 2 * (x * y)) := by
    intro k l l' hl hk hk'
    have z1 := h.M_zero l
    have z2 := h.M_zero l'
    refine ⟨lam P l c * lam P l' (M l), lam P l' c * lam P l (M l'),
      mul_pos (h.c_pos _) (h.M_pos l l' hl.symm), mul_pos (h.c_pos _) (h.M_pos l' l hl), ?_⟩
    rw [orient_lam h.pos (P k) c, orient_lam h.pos (P k) c]
    simp only [lam_vertex h.pos]
    revert hl hk hk' z1 z2
    fin_cases k <;> fin_cases l <;> fin_cases l' <;> intro hl hk hk' z1 z2 <;>
      try first | exact absurd rfl hl | exact absurd rfl hk | exact absurd rfl hk'
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at z1 z2 ⊢
      simp only [z1, z2, ite_true, zero_ne_one, one_ne_zero, ite_false, Fin.reduceEq]
      ring
  obtain ⟨x, y, hx, hy, e⟩ := H k l l' hl hk hk'
  exact key x y hx hy _ e

end Confinement
