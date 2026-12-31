/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Chain

/-!
# The pieces cover the strip

[CM], Section 7.1. A point between two consecutive rulings of the chain belongs to the piece between
them (`Jn.exists_piece_point`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Jn

variable {n : ℕ}

/-- The sides of a ruling. -/
lemma rl_le {k : ℕ} {z : ZS} (hz : 0 < z.1 * (1 + z.2.2.2.2.1.1))
    (X : ℝ²) : ∃ c : ℝ, 0 < c ∧ lJ (z, X) 0 - Pc.pt₀ (-(2 * n + 1)) (bk n (k - 1))
    (Jp.cc (k - 1)) (chain n) z.2.2.2.1 !₂[Jt.kn (2 * (2 * n + 1)) k - (2 * n + 1), lJ (z, X) 1] =
    c * (⟪(rl n k z).1, X⟫ - (rl n k z).2) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (z.1 * (1 + z.2.2.2.2.1.1))⁻¹ := ⟨_, rfl⟩
  have e0 : lJ (z, X) 0 = m * ⟪z.2.1, X⟫ + z.2.2.2.2.1.2.2 := by simp [lJ, loc, fr, e, hm]
  have e1 : lJ (z, X) 1 = m * ⟪J z.2.1, X⟫ := by simp [lJ, loc, fr, e, hm]
  refine ⟨m, by rw [hm]; positivity, ?_⟩
  have h3 : m * (z.1 * (1 + z.2.2.2.2.1.1)) = 1 := by rw [hm]; exact inv_mul_cancel₀ hz.ne'
  have hl := (Pc.lines (a := -(2 * n + 1)) (b := bk n (k - 1)) (c := Jp.cc (k - 1)) (ψ₀ := chain n)
      z.2.2.2.1 (Jt.kn (2 * (2 * n + 1)) k - (2 * n + 1)) (lJ (z, X) 1)).1
  have h4 := congrArg (fun y : ℝ² ↦ y 0) hl
  simp only [Pc.pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero] at h4
  rw [h4, rl]
  simp only [inner_sub_left, real_inner_smul_left]
  rw [e0, e1]
  change _ - (rx n k _ + m * ⟪J z.2.1, X⟫ * rz n k _) = _
  linear_combination (rx n k z.2.2.2.1 - z.2.2.2.2.1.2.2) * h3

lemma pt_cont' {a b c : ℝ} {ψ₀ : ℝ → ℝ} (H : LB ψ₀) (θ : Pc.Th)
    (y : ℝ) : Continuous fun v : ℝ ↦ Pc.pt₀ a b c ψ₀ θ !₂[v, y] := by
  have h1 : ContDiff ℝ ∞ fun v : ℝ ↦ (!₂[v, y] : ℝ²) := Pc.smooth_vec contDiff_id contDiff_const
  have h2 : ContDiff ℝ ∞ fun v : ℝ ↦ (θ, (!₂[v, y] : ℝ²)) := contDiff_const.prodMk h1
  have h3 : ContDiff ℝ ∞ fun v : ℝ ↦ Pc.pt₀ a b c ψ₀ θ !₂[v, y] :=
    ContDiff.comp (g := fun x : Pc.Th × ℝ² ↦ Pc.pt₀ a b c ψ₀ x.1 x.2) (f :=
      fun v : ℝ ↦ (θ, (!₂[v, y] : ℝ²))) (Pc.smooth_pt₀ H) h2
  exact h3.continuous

/-- **A point between two consecutive rulings** belongs to the piece between them. -/
theorem exists_piece_point (H : LB (chain n)) {Rk : ℝ} {ρ r' : ℕ → ℝ} {G' : ℕ → Pc.Th × ℝ² → ℝ}
    {W' : ℕ → Pc.Th × ℝ² → ℝ²} (hP : ∀ k ≤ 2 * (2 * n + 1), Pc.IsPiece (-(2 * n + 1))
    (bk n k) (Jp.cc k) (chain n) (closedBall 0 Rk) (ρ k) (r' k) (G' k) (W' k)) {z : ZS}
    (hz : 0 < z.1 * (1 + z.2.2.2.2.1.1)) (ht : ∀ k ≤ 2 * (2 * n + 1), ‖z.2.2.2.1‖ < ρ k)
    {k : ℕ} (hk : k ≤ 2 * (2 * n + 1)) {X : ℝ²} (hX : 2 * n + 1 + |lJ (z, X) 1| < Rk)
    (h1 : (rl n k z).2 ≤ ⟪(rl n k z).1, X⟫) (h2 : ⟪(rl n (k + 1) z).1, X⟫ ≤ (rl n (k + 1) z).2) :
    ∃ p : ℝ², ‖p‖ < Rk ∧ |p 0| ≤ 2 * n + 1 ∧ |p 0 - bk n k| ≤ 1 / 2 ∧
    lJ (z, X) = Pc.pt (-(2 * n + 1)) (bk n k) (Jp.cc k) (chain n) z.2.2.2.1 p := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := Jt.kn_spec (M := 2 * (2 * n + 1)) (k := k) (by omega) hk
  push_cast at k5
  obtain ⟨y, hy⟩ : ∃ y, y = lJ (z, X) 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Jt.kn (2 * (2 * n + 1)) k - (2 * n + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Jt.kn (2 * (2 * n + 1)) (k + 1) - (2 * n + 1) := ⟨_, rfl⟩
  have bnd : ∀ v : ℝ, a ≤ v → v ≤ b → |v| ≤ 2 * n + 1 ∧ |v - bk n k| ≤ 1 / 2 := fun v h3 h4 ↦ by
    rw [ha] at h3
    rw [hb] at h4
    have k1' := (abs_le.1 k1).1
    have k2' := (abs_le.1 k2).2
    rw [bk]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have nrm : ∀ v : ℝ, |v| ≤ 2 * n + 1 → ‖(!₂[v, y] : ℝ²)‖ < Rk := fun v h3 ↦ by
    refine (vec_norm_le _).trans_lt ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← hy] at hX
    linarith
  have ab : a ≤ b := by rw [ha, hb]; linarith
  -- the pieces agree at the first ruling
  have e1 : Pc.pt₀ (-(2 * n + 1)) (bk n (k - 1)) (Jp.cc (k - 1)) (chain n) z.2.2.2.1 !₂[a, y] =
      Pc.pt₀ (-(2 * n + 1)) (bk n k) (Jp.cc k) (chain n) z.2.2.2.1 !₂[a, y] := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    obtain ⟨-, j2, -, -, -⟩ := Jt.kn_spec (M := 2 * (2 * n + 1)) (k := j) (by omega) (by omega)
    obtain ⟨b1, b2⟩ := bnd a le_rfl ab
    have b3 : |a - bk n j| ≤ 1 / 2 := by
      rw [ha, bk, show Jt.kn (2 * (2 * n + 1)) (j + 1) - (2 * n + 1) - (j - (2 * n + 1)) =
        Jt.kn (2 * (2 * n + 1)) (j + 1) - j by ring]
      exact j2
    have hq : (!₂[a, y] : ℝ²) ∈ closedBall (0 : ℝ²) Rk := mem_closedBall_zero_iff.2 (nrm a b1).le
    have c0 := (Pc.contact H (hP j (by omega)) (hP (j + 1) hk)
        (mem_ball_zero_iff.2 (ht j (by omega))) (mem_ball_zero_iff.2 (ht (j + 1) hk)) hq
        (same_piece n (by omega) b3 b1) (same_piece n hk b2 b1)).1
    exact congrArg (fun w : ℝ² ↦ w 0) c0
  obtain ⟨c, c0, hc⟩ := rl_le (n := n) (k := k) hz X
  obtain ⟨c', c0', hc'⟩ := rl_le (n := n) (k := k + 1) hz X
  rw [Nat.add_sub_cancel, ← hy, ← hb] at hc'
  rw [← hy, ← ha, e1] at hc
  have h3 : 0 ≤ c * (⟪(rl n k z).1, X⟫ - (rl n k z).2) := mul_nonneg c0.le (by linarith)
  have h4 : 0 ≤ c' * ((rl n (k + 1) z).2 - ⟪(rl n (k + 1) z).1, X⟫) :=
    mul_nonneg c0'.le (by linarith)
  have hcont := pt_cont' (a := -(2 * n + 1)) (b := bk n k) (c := Jp.cc k) H z.2.2.2.1 y
  obtain ⟨v, ⟨v1, v2⟩, hv⟩ := intermediate_value_Icc ab hcont.continuousOn
      (show lJ (z, X) 0 ∈ _ from ⟨by dsimp only; linarith, by dsimp only; linarith⟩)
  obtain ⟨b1, b2⟩ := bnd v v1 v2
  refine ⟨!₂[v, y], nrm v b1, b1, b2, ?_⟩
  ext i
  revert i
  exact Fin.forall_fin_two.2 ⟨hv.symm, hy.symm⟩

end Jn

end Confinement
