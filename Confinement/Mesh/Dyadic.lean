/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# The dyadic squares

[CM], Section 4.1. We take the maximal dyadic squares whose side is at most `a₀ min β / A`. They
cover the set `β > 0`, they do not overlap, their side is comparable to `a₀ β / A`, and the sides of
two of them which touch differ at most by a factor two.
-/

open Set

namespace Confinement

namespace Dyadic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The closed dyadic square with side `2 ^ k` and position `m`. -/
def sq (k : ℤ) (m : Fin 2 → ℤ) : Set ℝ² :=
  {z | ∀ i, m i * (2 : ℝ) ^ k ≤ z i ∧ z i ≤ (m i + 1) * (2 : ℝ) ^ k}

/-- The position of the square with side `2 ^ k` which contains `z`. -/
noncomputable def pos (k : ℤ) (z : ℝ²) (i : Fin 2) : ℤ := ⌊z i / (2 : ℝ) ^ k⌋

/-- The parent of the square `(k, m)` is `(k + 1, par m)`. -/
def par (m : Fin 2 → ℤ) (i : Fin 2) : ℤ := m i / 2

lemma mem_sq {k : ℤ} {m : Fin 2 → ℤ} {z : ℝ²} :
    z ∈ sq k m ↔ ∀ i, m i * (2 : ℝ) ^ k ≤ z i ∧ z i ≤ (m i + 1) * (2 : ℝ) ^ k := Iff.rfl

lemma mem_sq_pos (k : ℤ) (z : ℝ²) : z ∈ sq k (pos k z) := mem_sq.2 fun i ↦ by
  have h : (0 : ℝ) < 2 ^ k := by positivity
  exact ⟨(le_div_iff₀ h).1 (Int.floor_le _), (div_le_iff₀ h).1 (Int.lt_floor_add_one _).le⟩

lemma par_pos (k : ℤ) (z : ℝ²) : par (pos k z) = pos (k + 1) z := by
  ext i
  rw [par, pos, pos, zpow_add_one₀ two_ne_zero, ← div_div]
  exact_mod_cast (Int.floor_div_natCast (z i / (2 : ℝ) ^ k) 2).symm

lemma sq_subset_par (k : ℤ) (m : Fin 2 → ℤ) : sq k m ⊆ sq (k + 1) (par m) := fun z hz ↦
  mem_sq.2 fun i ↦ by
    obtain ⟨h1, h2⟩ := mem_sq.1 hz i
    have h : (0 : ℝ) < 2 ^ k := by positivity
    have e1 : ((par m i * 2 : ℤ) : ℝ) ≤ m i := by
      have : par m i * 2 ≤ m i := by rw [par]; omega
      exact_mod_cast this
    have e2 : ((m i + 1 : ℤ) : ℝ) ≤ ((par m i + 1) * 2 : ℤ) := by
      have : m i + 1 ≤ (par m i + 1) * 2 := by rw [par]; omega
      exact_mod_cast this
    push_cast at e1 e2
    rw [zpow_add_one₀ two_ne_zero]
    constructor <;> nlinarith

/-- Two points in a square have distance at most twice the side. -/
lemma norm_sub_le_of_mem {k : ℤ} {m : Fin 2 → ℤ} {z w : ℝ²} (hz : z ∈ sq k m) (hw : w ∈ sq k m) :
    ‖z - w‖ ≤ 2 * (2 : ℝ) ^ k := by
  have h : ∀ i, |(z - w) i| ≤ (2 : ℝ) ^ k := fun i ↦ by
    obtain ⟨a, b⟩ := mem_sq.1 hz i
    obtain ⟨c, d⟩ := mem_sq.1 hw i
    rw [PiLp.sub_apply, abs_le]
    constructor <;> linarith
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (h 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (h 1) 2
  simp only [Real.norm_eq_abs]
  nlinarith

variable {β : ℝ² → ℝ} {A a₀ : ℝ}

/-- The side of the square is at most `a₀ min β / A`. -/
def Small (β : ℝ² → ℝ) (A a₀ : ℝ) (k : ℤ) (m : Fin 2 → ℤ) : Prop :=
  ∀ z ∈ sq k m, (2 : ℝ) ^ k * A ≤ a₀ * β z

/-- The square is maximal with this property. -/
def Maxi (β : ℝ² → ℝ) (A a₀ : ℝ) (k : ℤ) (m : Fin 2 → ℤ) : Prop :=
  Small β A a₀ k m ∧ ¬ Small β A a₀ (k + 1) (par m)

lemma Small.of_par (hA : 0 ≤ A) {k : ℤ} {m : Fin 2 → ℤ} (h : Small β A a₀ (k + 1) (par m)) :
    Small β A a₀ k m := fun z hz ↦ by
  refine le_trans ?_ (h z (sq_subset_par k m hz))
  gcongr
  · norm_num
  · linarith

lemma Small.of_le (hA : 0 ≤ A) {z : ℝ²} {k k' : ℤ} (hk : k ≤ k')
    (h : Small β A a₀ k' (pos k' z)) : Small β A a₀ k (pos k z) := by
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  clear hk
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← par_pos] at h
    exact ih (h.of_par hA)

/-- **Covering.** Every point with `β > 0` is in a maximal square. -/
theorem exists_maxi (hA : 0 < A) (ha : 0 < a₀) (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) {z : ℝ²}
    (hz : 0 < β z) : ∃ k, Maxi β A a₀ k (pos k z) := by
  have hr : 0 < a₀ * β z / (A * (1 + 2 * a₀)) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  have hn' : (2 : ℝ) ^ (-(n : ℤ)) < a₀ * β z / (A * (1 + 2 * a₀)) := by
    rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
  -- small squares have the property
  have h1 : Small β A a₀ (-(n : ℤ)) (pos (-(n : ℤ)) z) := fun w hw ↦ by
    rw [lt_div_iff₀ (by positivity)] at hn'
    have h2 := (abs_le.1 (hβ z w)).2
    have h3 : A * ‖z - w‖ ≤ A * (2 * (2 : ℝ) ^ (-(n : ℤ))) := by
      gcongr
      exact norm_sub_le_of_mem (mem_sq_pos _ z) hw
    have h4 : a₀ * (β z - β w) ≤ a₀ * (A * (2 * (2 : ℝ) ^ (-(n : ℤ)))) := by
      gcongr
      linarith
    linarith
  -- large squares do not
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (a₀ * β z / A) (by norm_num : (1 : ℝ) < 2)
  have h2 : ∀ k, Small β A a₀ k (pos k z) → k ≤ N := fun k hk ↦ by
    by_contra hlt
    have h3 := hk z (mem_sq_pos k z)
    have h4 : (2 : ℝ) ^ N ≤ 2 ^ k := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (not_le.1 hlt).le
    rw [div_lt_iff₀ hA] at hN
    have h5 : (2 : ℝ) ^ N * A ≤ 2 ^ k * A := by gcongr
    linarith
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd ⟨(N : ℤ), h2⟩ ⟨_, h1⟩
  refine ⟨k, hk, fun h ↦ ?_⟩
  rw [par_pos] at h
  have := hmax _ h
  omega

/-- **No overlap.** A point is in only one maximal square, if the squares are considered half-open.
-/
theorem Maxi.unique (hA : 0 ≤ A) {z : ℝ²} {k k' : ℤ} (h : Maxi β A a₀ k (pos k z))
    (h' : Maxi β A a₀ k' (pos k' z)) : k = k' := by
  rcases lt_trichotomy k k' with hk | hk | hk
  · exact absurd (Small.of_le hA (Int.add_one_le_iff.2 hk) h'.1) (par_pos k z ▸ h.2)
  · exact hk
  · exact absurd (Small.of_le hA (Int.add_one_le_iff.2 hk) h.1) (par_pos k' z ▸ h'.2)

/-- **The size of the squares.** In a maximal square with side `s` one has
`s ≤ a₀ β / A ≤ (2 + 4 a₀) s`. -/
theorem Maxi.size (hA : 0 ≤ A) (ha : 0 ≤ a₀) (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) {k : ℤ}
    {m : Fin 2 → ℤ} (h : Maxi β A a₀ k m) {z : ℝ²} (hz : z ∈ sq k m) :
    (2 : ℝ) ^ k * A ≤ a₀ * β z ∧ a₀ * β z ≤ (2 + 4 * a₀) * 2 ^ k * A := by
  refine ⟨h.1 z hz, ?_⟩
  have h1 := h.2
  simp only [Small, not_forall, not_le] at h1
  obtain ⟨w, hw, h2⟩ := h1
  rw [zpow_add_one₀ two_ne_zero] at h2
  have h3 := norm_sub_le_of_mem (sq_subset_par k m hz) hw
  rw [zpow_add_one₀ two_ne_zero] at h3
  have h4 : a₀ * (β z - β w) ≤ a₀ * (A * (2 * (2 ^ k * 2))) := by
    gcongr
    exact ((abs_le.1 (hβ z w)).2).trans (by gcongr)
  linarith

/-- **Squares which touch.** Their sides differ at most by a factor two. -/
theorem Maxi.le_add_one (hA : 0 < A) (ha : 0 ≤ a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) {k k' : ℤ} {m m' : Fin 2 → ℤ}
    (h : Maxi β A a₀ k m) (h' : Maxi β A a₀ k' m') {z : ℝ²} (hz : z ∈ sq k m)
    (hz' : z ∈ sq k' m') : k' ≤ k + 1 := by
  by_contra hk
  have h1 := (h.size hA.le ha hβ hz).2
  have h2 := (h'.size hA.le ha hβ hz').1
  have h3 : (2 : ℝ) ^ (k + 2) ≤ 2 ^ k' := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h4 : (2 : ℝ) ^ (k + 2) = 2 ^ k * 4 := by
    rw [zpow_add₀ two_ne_zero]
    norm_num
  have h5 : (2 : ℝ) ^ (k + 2) * A ≤ 2 ^ k' * A := by gcongr
  have h6 : (0 : ℝ) < 2 ^ k * A := by positivity
  rw [h4] at h5
  nlinarith

/-- The square of the same family of four on the other side in direction `i`. -/
def sib (i : Fin 2) (m : Fin 2 → ℤ) : Fin 2 → ℤ :=
  Function.update m i (if m i % 2 = 0 then m i + 1 else m i - 1)

/-- **Families of four.** After dividing each maximal square into four, each square has in both
directions one neighbor of the same family. So smaller neighbors can only be on the other two sides,
one for each direction, and these are adjacent. -/
theorem par_sib (i : Fin 2) (m : Fin 2 → ℤ) :
    par (sib i m) = par m ∧ (sib i m i = m i + 1 ∨ sib i m i = m i - 1) ∧
      ∀ j, j ≠ i → sib i m j = m j := by
  refine ⟨?_, ?_, fun j hj ↦ Function.update_of_ne hj _ _⟩
  · ext j
    rcases eq_or_ne j i with rfl | hj
    · rw [par, par, sib, Function.update_self]
      split_ifs <;> omega
    · rw [par, par, sib, Function.update_of_ne hj]
  · rw [sib, Function.update_self]
    split_ifs
    exacts [.inl rfl, .inr rfl]

end Dyadic

end Confinement
