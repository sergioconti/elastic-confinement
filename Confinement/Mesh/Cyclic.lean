/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# Differences on a cycle

[CM], Section 4.5. Let `π` be a permutation of a finite set with only one orbit. A function `g` with
sum zero is a difference, `g h = v (π h) - v h`. If `v` has sum zero, it is unique and bounded by
`g`.
-/

namespace Confinement

variable {F : Type*} [Fintype F]

/-- The permutation has one orbit. -/
def OneOrbit (π : Equiv.Perm F) : Prop := ∀ a b, ∃ n < Fintype.card F, (π ^ n) a = b

omit [Fintype F] in
lemma diff_bound {π : Equiv.Perm F} {v g : F → ℝ} (hv : ∀ h, v (π h) - v h = g h) {M : ℝ}
    (hg : ∀ h, |g h| ≤ M) (a : F) (n : ℕ) : |v ((π ^ n) a) - v a| ≤ n * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hv ((π ^ n) a)
    have h2 : (π ^ (n + 1)) a = π ((π ^ n) a) := by rw [pow_succ']; rfl
    have h3 := hg ((π ^ n) a)
    rw [h2]
    have h4 := abs_add_le (v (π ((π ^ n) a)) - v ((π ^ n) a)) (v ((π ^ n) a) - v a)
    rw [sub_add_sub_cancel, h1] at h4
    have h5 : ((n + 1 : ℕ) : ℝ) * M = n * M + M := by
      push_cast
      ring
    rw [h5]
    linarith

/-- Uniqueness and the bound. -/
lemma cyc_bound {π : Equiv.Perm F} (hπ : OneOrbit π) {v g : F → ℝ} (hv : ∀ h, v (π h) - v h = g h)
    (h0 : ∑ h, v h = 0) {M : ℝ} (hM : 0 ≤ M) (hg : ∀ h, |g h| ≤ M)
    (a : F) : |v a| ≤ Fintype.card F * M := by
  have hc : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  have h1 : ∀ b, |v b - v a| ≤ Fintype.card F * M := fun b ↦ by
    obtain ⟨n, hn, rfl⟩ := hπ a b
    refine (diff_bound hv hg a n).trans ?_
    have : (n : ℝ) ≤ Fintype.card F := by exact_mod_cast hn.le
    gcongr
  have h2 : ∑ b, (v b - v a) = -(Fintype.card F * v a) := by
    rw [Finset.sum_sub_distrib, h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_sub]
  have h3 : |∑ b, (v b - v a)| ≤ Fintype.card F * (Fintype.card F * M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun b _ ↦ h1 b).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h2, abs_neg, abs_mul, abs_of_pos hc] at h3
  exact le_of_mul_le_mul_left h3 hc

lemma cyc_unique {π : Equiv.Perm F} (hπ : OneOrbit π)
    {v v' g : F → ℝ} (hv : ∀ h, v (π h) - v h = g h)
    (hv' : ∀ h, v' (π h) - v' h = g h) (h0 : ∑ h, v h = 0) (h0' : ∑ h, v' h = 0) : v = v' := by
  funext a
  have h1 :=
    cyc_bound hπ (v := fun h ↦ v h - v' h) (g := fun _ ↦ 0) (fun h ↦ by linarith [hv h, hv' h])
      (by rw [Finset.sum_sub_distrib, h0, h0', sub_zero]) le_rfl (fun h ↦ by simp) a
  rw [mul_zero] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

/-- **Existence.** -/
theorem cyc_exists {π : Equiv.Perm F} (hπ : OneOrbit π) {g : F → ℝ} (hg : ∑ h, g h = 0) :
    ∃ v : F → ℝ, (∀ h, v (π h) - v h = g h) ∧ ∑ h, v h = 0 := by
  rcases isEmpty_or_nonempty F with hF | ⟨⟨a⟩⟩
  · exact ⟨0, fun h ↦ hF.elim h, by simp⟩
  -- the difference as a linear map, on the functions with sum zero
  let S : (F → ℝ) →ₗ[ℝ] ℝ := ∑ h, LinearMap.proj h
  have hS : ∀ v, S v = ∑ h, v h := fun v ↦ by simp [S]
  let D : S.ker →ₗ[ℝ] S.ker := LinearMap.codRestrict S.ker
    ((LinearMap.funLeft ℝ ℝ π - LinearMap.id).comp S.ker.subtype) fun v ↦ by
      rw [LinearMap.mem_ker, hS]
      change ∑ h, (v.1 (π h) - v.1 h) = 0
      rw [Finset.sum_sub_distrib, Equiv.sum_comp π, sub_self]
  have hD : ∀ v h, (D v).1 h = v.1 (π h) - v.1 h := fun v h ↦ rfl
  have hinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    refine Subtype.ext (cyc_unique hπ (g := fun _ ↦ 0) (fun h ↦ ?_) (fun h ↦ by simp) ?_ (by simp))
    · rw [← hD, hv]
      rfl
    · rw [← hS]
      exact v.2
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨g, by rw [LinearMap.mem_ker, hS, hg]⟩
  exact ⟨v.1, fun h ↦ by rw [← hD, hv], by rw [← hS]; exact v.2⟩

/-! ### A fixed point in the supremum norm -/

/-- **Contraction.** `Φ` maps the ball of radius `R` to itself and contracts by the factor `1/2`.
The distances are measured in the supremum norm over the index set `ι`. -/
theorem exists_fixed {ι : Type*} {R : ℝ} (hR : 0 ≤ R) (Φ : (ι → ℝ) → ι → ℝ)
    (h1 : ∀ X, (∀ i, |X i| ≤ R) → ∀ i, |Φ X i| ≤ R) (h2 : ∀ X Y r,
    (∀ i, |X i| ≤ R) → (∀ i, |Y i| ≤ R) → (∀ i, |X i - Y i| ≤ r) → ∀ i, |Φ X i - Φ Y i| ≤ r / 2) :
    ∃ X, (∀ i, |X i| ≤ R) ∧ Φ X = X ∧ ∀ Y, (∀ i, |Y i| ≤ R) → Φ Y = Y → Y = X := by
  let x : ℕ → ι → ℝ := fun n ↦ Φ^[n] 0
  have xs : ∀ n, x (n + 1) = Φ (x n) := fun n ↦ Function.iterate_succ_apply' _ _ _
  have hb : ∀ n i, |x n i| ≤ R := fun n ↦ by
    induction n with
    | zero => exact fun i ↦ by simpa [x] using hR
    | succ n ih => rw [xs]; exact h1 _ ih
  have hd : ∀ n i, |x n i - x (n + 1) i| ≤ R / 2 ^ n := fun n ↦ by
    induction n with
    | zero =>
      intro i
      have := hb 1 i
      simpa [x] using this
    | succ n ih =>
      intro i
      rw [xs n, xs (n + 1)]
      refine (h2 _ _ _ (hb n) (hb (n + 1)) ih i).trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  have hc : ∀ i, ∃ y, Filter.Tendsto (fun n ↦ x n i) Filter.atTop (nhds y) := fun i ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (C := 2 * R) fun n ↦ by
      rw [Real.dist_eq]
      refine (hd n i).trans (le_of_eq ?_)
      ring)
  choose X hX using hc
  have hXR : ∀ i, |X i| ≤ R :=
    fun i ↦ le_of_tendsto (hX i).abs (Filter.Eventually.of_forall fun n ↦ hb n i)
  have hXn : ∀ n i, |x n i - X i| ≤ 2 * R / 2 ^ n := fun n i ↦ by
    have := dist_le_of_le_geometric_two_of_tendsto (C := 2 * R) (f := fun n ↦ x n i) (a := X i)
        (fun n ↦ by
      rw [Real.dist_eq]
      refine (hd n i).trans (le_of_eq ?_)
      ring) (hX i) n
    rwa [Real.dist_eq] at this
  have ht : ∀ C : ℝ, Filter.Tendsto (fun n : ℕ ↦ C / 2 ^ n) Filter.atTop (nhds 0) := fun C ↦ by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul C
    rw [mul_zero] at this
    refine this.congr fun n ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  refine ⟨X, hXR, funext fun i ↦ ?_, fun Y hY hYf ↦ funext fun i ↦ ?_⟩
  · -- the limit is a fixed point
    have a1 : Filter.Tendsto (fun n ↦ x (n + 1) i) Filter.atTop (nhds (Φ X i)) := by
      refine tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (ht R))
      rw [Real.dist_eq, xs]
      refine (h2 _ _ _ (hb n) hXR (hXn n) i).trans (le_of_eq (by ring))
    exact tendsto_nhds_unique a1 ((Filter.tendsto_add_atTop_iff_nat 1).2 (hX i))
  · have a1 : ∀ n i, |x n i - Y i| ≤ R / 2 ^ n := fun n ↦ by
      induction n with
      | zero =>
        intro i
        have := hY i
        simpa [x] using this
      | succ n ih =>
        intro i
        have := h2 _ _ _ (hb n) hY ih i
        rw [hYf, ← xs] at this
        refine this.trans (le_of_eq ?_)
        rw [pow_succ]
        ring
    have a2 : Filter.Tendsto (fun n ↦ x n i) Filter.atTop (nhds (Y i)) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ by rw [Real.dist_eq]; exact a1 n i) (ht R))
    exact tendsto_nhds_unique a2 (hX i)

end Confinement
