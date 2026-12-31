/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Bump
import Confinement.Strips.Matching

/-!
# The chain of teeth

[CM], Section 6.1. The profile of `2 n + 1` consecutive teeth, in units of the half-width of a
tooth. The middle tooth has the midpoint `0`.
-/

open Set MeasureTheory intervalIntegral

namespace Confinement

/-- The second derivative of the bump. -/
noncomputable def bc (X : ℝ) : ℝ := if |X| ≤ 1 / 2 then -1 else if |X| ≤ 1 then 1 else 0

lemma bc_meas : Measurable bc := by
  have h : ∀ r : ℝ, MeasurableSet {X : ℝ | |X| ≤ r} :=
    fun r ↦ measurableSet_le (by fun_prop) measurable_const
  exact Measurable.ite (h _) measurable_const
    (Measurable.ite (h _) measurable_const measurable_const)

lemma bc_bdd (X : ℝ) : |bc X| ≤ 1 := by
  rw [bc]
  split_ifs <;> norm_num

lemma bc_zero {X : ℝ} (h : 1 < |X|) : bc X = 0 := by
  rw [bc, ite_eq_right (by linarith), ite_eq_right (by linarith)]

lemma bb_zero {X : ℝ} (h : 1 ≤ |X|) : bb X = 0 := by
  rcases le_abs.1 h with h | h
  · rcases bump_cases X with h' | h' | h' | ⟨h', -, e, -⟩ | h'
    · linarith
    · linarith
    · linarith
    · rw [e]
      linarith
    · exact h'.2.2.1
  · rcases bump_cases X with h' | ⟨h', -, e, -⟩ | h' | h' | h'
    · exact h'.2.2.1
    · rw [e]
      linarith
    · linarith
    · linarith
    · linarith

/-- The derivative of `b`, except at four points. -/
lemma bb_deriv {X : ℝ} (hX : X ∉ ({-1, -(1 / 2), 1 / 2, 1} : Set ℝ)) : HasDerivAt bb (bc X) X := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hX
  obtain ⟨h1, h2, h3, h4⟩ := hX
  have aff :
      ∀ (c σ l r : ℝ), l < X → X < r → (∀ t ∈ Ioo l r, bb t = c + t * σ) → HasDerivAt bb σ X :=
    fun c σ l r hl hr h ↦ (((hasDerivAt_id' X).mul_const σ).const_add c).congr_deriv (one_mul σ)
      |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hl hr) h)
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [bc_zero (by rw [abs_of_neg (by linarith)]; linarith)]
    exact aff 0 0 (X - 1) (-1) (by linarith) h fun t ht ↦ by
      rw [bb_zero (le_abs.2 (.inr (by linarith [ht.2])))]
      ring
  rcases lt_or_gt_of_ne h2 with h' | h'
  · have e : bc X = 1 := by
      rw [bc, abs_of_neg (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
    rw [e]
    exact aff 1 1 (-1) (-(1 / 2)) h h' fun t ht ↦ by
      rw [bb, pp_pos (by linarith [ht.1] : 0 ≤ t + 1), pp_neg (by linarith [ht.2] : t + 1 / 2 ≤ 0),
        pp_neg (by linarith [ht.2] : t - 1 / 2 ≤ 0), pp_neg (by linarith [ht.2] : t - 1 ≤ 0)]
      ring
  rcases lt_or_gt_of_ne h3 with h'' | h''
  · have e : bc X = -1 := by rw [bc, ite_eq_left (abs_le.2 ⟨h'.le, h''.le⟩)]
    rw [e]
    exact aff 0 (-1) (-(1 / 2)) (1 / 2) h' h'' fun t ht ↦ by
      rw [bb, pp_pos (by linarith [ht.1] : 0 ≤ t + 1), pp_pos (by linarith [ht.1] : 0 ≤ t + 1 / 2),
        pp_neg (by linarith [ht.2] : t - 1 / 2 ≤ 0), pp_neg (by linarith [ht.2] : t - 1 ≤ 0)]
      ring
  rcases lt_or_gt_of_ne h4 with h5 | h5
  · have e : bc X = 1 := by
      rw [bc, abs_of_pos (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
    rw [e]
    exact aff (-1) 1 (1 / 2) 1 h'' h5 fun t ht ↦ by
      rw [bb, pp_pos (by linarith [ht.1] : 0 ≤ t + 1), pp_pos (by linarith [ht.1] : 0 ≤ t + 1 / 2),
        pp_pos (by linarith [ht.1] : 0 ≤ t - 1 / 2), pp_neg (by linarith [ht.2] : t - 1 ≤ 0)]
      ring
  · rw [bc_zero (by rw [abs_of_pos (by linarith)]; exact h5)]
    exact aff 0 0 1 (X + 1) h5 (by linarith) fun t ht ↦ by
      rw [bb_zero (le_abs.2 (.inl ht.1.le))]
      ring

lemma bc_integral (c a v : ℝ) (h : a + 1 ≤ c) : ∫ s in a..v, bc (s - c) = bb (v - c) := by
  rw [integral_comp_sub_right (f := bc) c]
  have := integral_eq_of_hasDerivAt_off_countable bb bc (a := a - c) (b := v - c)
    (s := {-1, -(1 / 2), 1 / 2, 1}) (by simp [Set.countable_insert]) bb_continuous.continuousOn
    (fun x hx ↦ bb_deriv hx.2) (Ruled.integrable_of_bdd bc_meas bc_bdd _ _)
  rw [this, bb_zero (X := a - c) (le_abs.2 (.inr (by linarith))), sub_zero]

lemma bb_integral (c a v : ℝ) (h : a + 1 ≤ c) : ∫ s in a..v, bb (s - c) = bf (v - c) := by
  rw [integral_comp_sub_right (f := bb) c,
      integral_eq_sub_of_hasDerivAt (fun x _ ↦ bf_deriv x) (bb_continuous.intervalIntegrable _ _),
      bf_zero (X := a - c) (le_abs.2 (.inr (by linarith))), sub_zero]

/-- The second derivative of the chain. -/
noncomputable def chain (n : ℕ) (s : ℝ) : ℝ := ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bc (s - 2 * k)

/-- The chain itself. -/
noncomputable def chainΦ (n : ℕ) (s : ℝ) : ℝ := ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bf (s - 2 * k)

variable (n : ℕ)

lemma chain_far {k : ℤ} (hk : k ≠ 0) {s : ℝ} (hs : |s| ≤ 1 / 2) : 1 < |s - 2 * k| := by
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h2 : |2 * (k : ℝ)| ≤ |s - 2 * k| + |s| := by
    have := abs_sub (s) (s - 2 * k)
    rw [sub_sub_cancel] at this
    linarith
  rw [abs_mul, abs_two] at h2
  linarith

lemma mem_chain {k : ℤ} (hk : k ∈ Finset.Icc (-(n : ℤ)) n) : -(n : ℝ) ≤ k ∧ (k : ℝ) ≤ n := by
  rw [Finset.mem_Icc] at hk
  exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩

lemma chain_mid {g : ℝ → ℝ} (hg : ∀ X, 1 < |X| → g X = 0) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, g (s - 2 * k) = g s := by
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro k _ hk
    exact hg _ (chain_far hk hs)
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨by simp, by simp⟩) h

/-- The slope of the chain. -/
lemma chain_slope (v : ℝ) :
    ∫ s in (-(2 * n + 1) : ℝ)..v, chain n s = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bb (v - 2 * k) := by
  simp only [chain]
  rw [intervalIntegral.integral_finsetSum (f := fun (k : ℤ) s ↦ bc (s - 2 * k)) fun k _ ↦
    Ruled.integrable_of_bdd (bc_meas.comp (measurable_id.sub_const _)) (fun s ↦ bc_bdd _) _ _]
  refine Finset.sum_congr rfl fun k hk ↦ bc_integral _ _ _ ?_
  linarith [(mem_chain n hk).1]

lemma chain_value (v : ℝ) :
    ∫ r in (-(2 * n + 1) : ℝ)..v, ∫ s in (-(2 * n + 1) : ℝ)..r, chain n s = chainΦ n v := by
  simp only [chain_slope, chainΦ]
  rw [intervalIntegral.integral_finsetSum (f := fun (k : ℤ) s ↦ bb (s - 2 * k)) fun k _ ↦
    (bb_continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k hk ↦ bb_integral _ _ _ ?_
  linarith [(mem_chain n hk).1]

/-- The chain of teeth is bounded, and zero outside of `[-(2n+1), 2n+1]`. -/
theorem chain_dens : Ruled.Dens (-(2 * n + 1)) (2 * n + 1) (chain n) (2 * n + 1) := by
  refine ⟨by linarith [n.cast_nonneg (α := ℝ)], ?_, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · exact Finset.measurable_fun_sum _ fun k _ ↦ bc_meas.comp (measurable_id.sub_const _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ bc_bdd _).trans ?_)
    rw [Finset.sum_const, Int.card_Icc, nsmul_one,
      show (n : ℤ) + 1 - -n = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast
    exact le_rfl
  · refine Finset.sum_eq_zero fun k hk ↦ bc_zero ?_
    obtain ⟨h1, h2⟩ := mem_chain n hk
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · exact lt_abs.2 (.inr (by linarith))
    · exact lt_abs.2 (.inl (by linarith))

/-- The chain satisfies the hypotheses in the six equations. -/
theorem chain_prof : Six.Prof (-(2 * n + 1)) (2 * n + 1) (1 / 4) (chain n) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hend : ∀ (g : ℝ → ℝ), (∀ X, 1 ≤ |X| → g X = 0) →
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, g ((2 * n + 1 : ℝ) - 2 * k) = 0 := fun g hg ↦
    Finset.sum_eq_zero fun k hk ↦ hg _ (le_abs.2 (.inl (by linarith [(mem_chain n hk).2])))
  refine ⟨.of_bdd (chain_dens n).meas (chain_dens n).bdd, by linarith, by linarith, ?_,
    ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [chain_slope]
    exact hend bb fun X h ↦ bb_zero h
  · rw [chain_value]
    exact hend bf fun X h ↦ bf_zero h
  · rw [chain, chain_mid n (fun X h ↦ bc_zero h) hs, bc, ite_eq_left hs]
  · rw [chain_slope, chain_mid n (fun X h ↦ bb_zero h.le) hs]
    rcases bump_cases s with h | h | h | h | h
    · linarith [abs_le.1 hs]
    · rw [h.2.2.1, show s = -(1 / 2) by linarith [abs_le.1 hs]]
      norm_num
    · exact h.2.2.1
    · rw [h.2.2.1, show s = 1 / 2 by linarith [abs_le.1 hs]]
      norm_num
    · linarith [abs_le.1 hs]
  · rw [chain_value, chainΦ, chain_mid n (fun X h ↦ bf_zero h.le) hs]
    rcases bump_cases s with h | h | h | h | h
    · linarith [abs_le.1 hs]
    · rw [h.2.1, show s = -(1 / 2) by linarith [abs_le.1 hs]]
      norm_num
    · exact h.2.1
    · rw [h.2.1, show s = 1 / 2 by linarith [abs_le.1 hs]]
      norm_num
    · linarith [abs_le.1 hs]

/-- **The increment of the vector** over the chain is `2n+1` times the one of a single tooth. -/
theorem chain_energy : -2 * ∫ s in (-(2 * n + 1) : ℝ)..(2 * n + 1),
    s * chain n s * ∫ t in (-(2 * n + 1) : ℝ)..s, chain n t = (2 * n + 1) / 6 := by
  have H := chain_prof n
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * n + 1 := ⟨_, rfl⟩
  have k1 : LB fun _ : ℝ ↦ (1 : ℝ) := .of_continuous continuous_const
  have ks : LB fun s : ℝ ↦ s := .of_continuous continuous_id
  have kP := H.lb.prim (-(2 * n + 1))
  rw [← hb] at H kP ⊢
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun s ↦ ∫ t in (-b)..s, chain n t := ⟨_, rfl⟩
  rw [← hP] at kP
  have hPb : P b = 0 := by rw [hP]; exact H.slope
  have hP' : ∀ s, P s = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bb (s - 2 * k) :=
    fun s ↦ by rw [hP, hb]; exact chain_slope n s
  -- integration by parts
  have h1 := LB.parts H.lb ((k1.mul kP).add (ks.mul H.lb)) (-b) b
  have h2 : ∀ v, ∫ s in (-b)..v, (1 * P s + s * chain n s) = v * P v := fun v ↦ by
    have h3 := LB.parts k1 H.lb (-b) v
    have h4 : ∫ s in (-b)..v, (1 * P s + s * chain n s) = ∫ s in (-b)..v, ((1 *
        (∫ t in (-b)..s, chain n t) + (∫ _ in (-b)..s, (1 : ℝ)) * chain n s) + -b * chain n s) := by
      refine integral_congr fun s _ ↦ ?_
      simp only [hP, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    have k3 : LB fun s ↦ (∫ _ in (-b)..s, (1 : ℝ)) * chain n s := (k1.prim _).mul H.lb
    have k4 : LB fun s ↦ 1 * (∫ t in (-b)..s, chain n t) := k1.mul (H.lb.prim _)
    rw [h4, intervalIntegral.integral_add ((k4.add k3).int _ _) ((H.lb.int _ _).const_mul _), h3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      hP]
    ring
  simp only [h2, hPb, mul_zero] at h1
  have h5 : ∫ s in (-b)..b,
      (chain n s * (s * P s) + (∫ t in (-b)..s, chain n t) * (1 * P s + s * chain n s)) =
      2 * (∫ s in (-b)..b, s * chain n s * P s) + ∫ s in (-b)..b, P s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((((ks.mul H.lb).mul kP).int _ _).const_mul _)
      (((kP.mul kP).int _ _).congr fun s _ ↦ (pow_two _).symm)]
    refine integral_congr fun s _ ↦ ?_
    simp only [hP]
    ring
  rw [h5] at h1
  -- the teeth are disjoint
  have h6 : ∀ s, P s ^ 2 = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bb (s - 2 * k) ^ 2 := fun s ↦ by
    rw [hP', pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_eq_single k, pow_two]
    · intro k' _ hne
      have h7 : (1 : ℝ) ≤ |(k' : ℝ) - k| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      have h8 : 2 * |(k' : ℝ) - k| ≤ |s - 2 * k| + |s - 2 * k'| := by
        rw [← abs_two, ← abs_mul, abs_two]
        refine le_trans (le_of_eq ?_) (abs_sub _ _)
        congr 1
        ring
      rcases le_total 1 |s - 2 * k| with h | h
      · rw [bb_zero h, zero_mul]
      · rw [bb_zero (X := s - 2 * k') (by linarith), mul_zero]
    · exact fun h ↦ absurd hk h
  have h9 : ∫ s in (-b)..b, P s ^ 2 = b / 6 := by
    simp only [h6]
    rw [intervalIntegral.integral_finsetSum (f := fun (k : ℤ) s ↦ bb (s - 2 * k) ^ 2) fun k _ ↦
      ((bb_continuous.comp (continuous_id.sub continuous_const)).pow 2).intervalIntegrable _ _]
    have h10 : ∀ k ∈ Finset.Icc (-(n : ℤ)) n, ∫ s in (-b)..b, bb (s - 2 * k) ^ 2 = 1 / 6 :=
      fun k hk ↦ by
      obtain ⟨g1, g2⟩ := mem_chain n hk
      rw [integral_comp_sub_right (f := fun s ↦ bb s ^ 2) (2 * (k : ℝ)),
          integral_eq_sub_of_hasDerivAt (fun x _ ↦ bR_deriv x)
          ((bb_continuous.pow 2).intervalIntegrable _ _)]
      have e1 : bR (b - 2 * k) = 1 / 6 := by
        rcases bump_cases (b - 2 * k) with h | h | h | ⟨h, -, -, e, -⟩ | h
        · linarith
        · linarith
        · linarith
        · rw [e, show b - 2 * k = 1 by linarith]
          norm_num
        · exact h.2.2.2.1
      have e2 : bR (-b - 2 * k) = 0 := by
        rcases bump_cases (-b - 2 * k) with h | ⟨h, -, -, e, -⟩ | h | h | h
        · exact h.2.2.2.1
        · rw [e, show -b - 2 * k = -1 by linarith]
          norm_num
        · linarith
        · linarith
        · linarith
      rw [e1, e2, sub_zero]
    rw [Finset.sum_congr rfl h10, Finset.sum_const, Int.card_Icc,
      show (n : ℤ) + 1 - -n = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
      nsmul_eq_mul, hb]
    push_cast
    ring
  rw [← h9]
  have e : ∀ s, ∫ t in (-b)..s, chain n t = P s := fun s ↦ by rw [hP]
  simp only [e]
  linarith

end Confinement
