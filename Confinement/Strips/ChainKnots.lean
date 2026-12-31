/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Piece

/-!
# The knots of the chain of teeth

The second derivative of the chain is `-1` close to the even integers and `1` close to the odd ones.
So the knots are the numbers `m + 1/2`, and the two ends `± (2n+1)`. There is no knot where two
teeth meet.
-/

open Set Filter MeasureTheory Topology

namespace Confinement.Six

variable (n : ℕ)

lemma bc_in {X : ℝ} (h : |X| < 1 / 2) : bc X = -1 := by rw [bc, ite_eq_left h.le]
lemma bc_out {X : ℝ} (h : 1 / 2 < |X|) (h' : |X| ≤ 1) : bc X = 1 := by
  rw [bc, ite_eq_right (not_le.2 h), ite_eq_left h']

/-- Only one tooth contributes. -/
lemma chain_single {k : ℤ} (h1 : -(n : ℤ) ≤ k) (h2 : k ≤ n) {s : ℝ}
    (hs : |s - 2 * k| < 1) : chain n s = bc (s - 2 * k) := by
  refine Finset.sum_eq_single k (fun j _ hj ↦ bc_zero ?_)
    fun h ↦ absurd (Finset.mem_Icc.2 ⟨h1, h2⟩) h
  have h3 : (1 : ℝ) ≤ |((j - k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hj)
  push_cast at h3
  have h4 : |2 * ((j : ℝ) - k)| ≤ |s - 2 * k| + |s - 2 * j| := by
    have := abs_sub (s - 2 * k) (s - 2 * j)
    rwa [show s - 2 * k - (s - 2 * j) = 2 * ((j : ℝ) - k) by ring] at this
  rw [abs_mul, abs_two] at h4
  linarith

lemma chain_even {k : ℤ} (h1 : -(n : ℤ) ≤ k) (h2 : k ≤ n) {s : ℝ}
    (hs : |s - 2 * k| < 1 / 2) : chain n s = -1 := by
  rw [chain_single n h1 h2 (by linarith), bc_in hs]

lemma chain_odd {k : ℤ} {s : ℝ} (hs : |s - (2 * k + 1)| < 1 / 2) (h : |s| < 2 * n + 1)
    (hne : s ≠ 2 * k + 1) : chain n s = 1 := by
  obtain ⟨a1, a2⟩ := abs_lt.1 hs
  obtain ⟨b1, b2⟩ := abs_lt.1 h
  rcases lt_or_gt_of_ne hne with h' | h'
  · have k1 : -(n : ℤ) ≤ k := by
      have : (-(n : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
      have : -(n : ℤ) < k + 1 := by exact_mod_cast this
      omega
    have k2 : k ≤ n := by
      have : (k : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
      have : k < (n : ℤ) + 1 := by exact_mod_cast this
      omega
    have h3 : |s - 2 * k| = s - 2 * k := abs_of_pos (by linarith)
    rw [chain_single n k1 k2 (by rw [h3]; linarith),
      bc_out (by rw [h3]; linarith) (by rw [h3]; linarith)]
  · have k1 : -(n : ℤ) ≤ k + 1 := by
      have : (-(n : ℤ) : ℝ) < ((k + 1 + 1 : ℤ) : ℝ) := by push_cast; linarith
      have : -(n : ℤ) < k + 1 + 1 := by exact_mod_cast this
      omega
    have k2 : k + 1 ≤ n := by
      have : (k : ℝ) < ((n : ℤ) : ℝ) := by push_cast; linarith
      have : k < (n : ℤ) := by exact_mod_cast this
      omega
    have h3 : |s - 2 * ((k + 1 : ℤ) : ℝ)| = 2 * k + 2 - s := by
      push_cast
      rw [abs_of_neg (by linarith)]
      ring
    rw [chain_single n k1 k2 (by rw [h3]; linarith),
      bc_out (by rw [h3]; linarith) (by rw [h3]; linarith)]

end Six

namespace Pc

open Six

variable (n : ℕ)

lemma same_of {S : Set ℝ} (hS : S.Finite) {b c v x y : ℝ} {ψ₀ : ℝ → ℝ} (hb : b ∈ Icc x y)
    (hv : v ∈ Icc x y) (h : ∀ s ∈ Icc x y, s ∉ S → ψ₀ s = c) : Same b c ψ₀ v := by
  have : ∀ᵐ s : ℝ, s ∉ S := hS.countable.ae_notMem volume
  filter_upwards [this] with s hs hs'
  exact h s (uIcc_subset_Icc hb hv (uIoc_subset_uIcc hs')) hs

/-- The pieces with negative curvature. -/
theorem same_even {k : ℤ} (h1 : -(n : ℤ) ≤ k) (h2 : k ≤ n) {b v : ℝ} (hb : |b - 2 * k| ≤ 1 / 2)
    (hv : |v - 2 * k| ≤ 1 / 2) : Same b (-1) (chain n) v := by
  rw [abs_le] at hb hv
  refine same_of (S := {(2 * k - 1 / 2 : ℝ), (2 * k + 1 / 2 : ℝ)}) (toFinite _)
      (x := 2 * k - 1 / 2) (y := 2 * k + 1 / 2) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ fun s hs hn ↦ chain_even n h1 h2 ?_
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
  have h3 := lt_of_le_of_ne hs.1 (Ne.symm hn.1)
  have h4 := lt_of_le_of_ne hs.2 hn.2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The pieces with positive curvature. At the two ends of the chain only one half of the interval
belongs to the strip. -/
theorem same_odd {k : ℤ} {b v : ℝ} (hb : |b - (2 * k + 1)| ≤ 1 / 2) (hv : |v - (2 * k + 1)| ≤ 1 / 2)
    (hb' : |b| ≤ 2 * n + 1) (hv' : |v| ≤ 2 * n + 1) : Same b 1 (chain n) v := by
  rw [abs_le] at hb hv hb' hv'
  refine same_of (S := {(2 * k + 1 - 1 / 2 : ℝ), (2 * k + 1 + 1 / 2 : ℝ),
      (2 * k + 1 : ℝ), (2 * n + 1 : ℝ), (-(2 * n + 1) : ℝ)}) (toFinite _) (x :=
      max (2 * k + 1 - 1 / 2) (-(2 * n + 1))) (y := min (2 * k + 1 + 1 / 2) (2 * n + 1))
      ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
      ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩ fun s hs hn ↦ ?_
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
  obtain ⟨h1, h2⟩ := max_le_iff.1 hs.1
  obtain ⟨h3, h4⟩ := le_min_iff.1 hs.2
  have a1 := lt_of_le_of_ne h1 (Ne.symm hn.1)
  have a2 := lt_of_le_of_ne h2 (Ne.symm hn.2.2.2.2)
  have a3 := lt_of_le_of_ne h3 hn.2.1
  have a4 := lt_of_le_of_ne h4 hn.2.2.2.1
  exact chain_odd n (k := k) (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩) hn.2.2.1

/-- Outside of the strip. -/
theorem same_out {b v : ℝ} (h : 2 * n + 1 ≤ b ∧ 2 * n + 1 ≤ v ∨
    b ≤ -(2 * n + 1) ∧ v ≤ -(2 * n + 1)) : Same b 0 (chain n) v := by
  have : ∀ᵐ s : ℝ, s ∉ ({(2 * n + 1 : ℝ), (-(2 * n + 1) : ℝ)} : Set ℝ) :=
    (toFinite _).countable.ae_notMem volume
  filter_upwards [this] with s hs hs'
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs
  refine (chain_dens n).zero s fun hm ↦ ?_
  have h' := uIoc_subset_uIcc hs'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hs.1 (le_antisymm hm.2 ((le_min h1 h2).trans h'.1))
  · exact hs.2 (le_antisymm (h'.2.trans (max_le h1 h2)) hm.1)

end Pc

end Confinement
