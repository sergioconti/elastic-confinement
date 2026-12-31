/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.ChainKnots

/-!
# The profile of the boundary values of a junction

[CM], Lemma 7.1 (H4), for the reference triangle. The profile of a side is a chain of teeth. The
strict chord condition for two points on different sides follows from the Cauchy-Schwarz inequality
if the sizes `a`, `a'` of the teeth satisfy `a cos γ < a'` and `a' cos γ < a`, see `corner_pos`. No
limit is needed.
-/

open Set Filter MeasureTheory Topology intervalIntegral

namespace Confinement.Jp

open Six

variable (n : ℕ)

/-- The slope of the chain, the chain, and the integral of the square of the slope, as functions of
the distance to the left end. -/
noncomputable def s (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bb (x - (2 * n + 1) - 2 * k)
noncomputable def f (x : ℝ) : ℝ := chainΦ n (x - (2 * n + 1))
noncomputable def R (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, s n u ^ 2

lemma s_cont : Continuous (s n) := continuous_finsetSum _ fun k _ ↦ bb_continuous.comp (by fun_prop)

lemma f_deriv (x : ℝ) : HasDerivAt (f n) (s n x) x := by
  have h : ∀ k : ℤ, HasDerivAt (fun y : ℝ ↦ bf (y - (2 * n + 1) - 2 * k))
      (bb (x - (2 * n + 1) - 2 * k)) x := fun k ↦ HasDerivAt.comp_sub_const (f :=
      fun z ↦ bf (z - 2 * k)) x (2 * n + 1 : ℝ) (HasDerivAt.comp_sub_const (f := bf)
      (x - (2 * n + 1)) (2 * k : ℝ) (bf_deriv (x - (2 * n + 1) - 2 * k)))
  have h2 := HasDerivAt.fun_sum (u := Finset.Icc (-(n : ℤ)) n) fun k _ ↦ h k
  exact h2

lemma R_deriv (x : ℝ) : HasDerivAt (R n) (s n x ^ 2) x :=
  ((s_cont n).pow 2).integral_hasStrictDerivAt 0 x |>.hasDerivAt

lemma f_cont : Continuous (f n) := continuous_iff_continuousAt.2 fun x ↦ (f_deriv n x).continuousAt
lemma R_cont : Continuous (R n) := continuous_iff_continuousAt.2 fun x ↦ (R_deriv n x).continuousAt

lemma f_nonneg (x : ℝ) : 0 ≤ f n x := by
  rw [f, chainΦ]
  exact Finset.sum_nonneg fun _ _ ↦ bf_nonneg _

lemma R_zero : R n 0 = 0 := by simp [R]

lemma f_zero : f n 0 = 0 := by
  rw [f, chainΦ]
  refine Finset.sum_eq_zero fun k hk ↦ bf_zero (le_abs.2 (.inr ?_))
  linarith [(mem_chain n hk).1]

/-! ### One tooth, one piece -/

/-- The value of the chain in the middle of a piece. -/
noncomputable def hh (k : ℕ) : ℝ := if Even k then 0 else 1 / 4
/-- The curvature of a piece. -/
noncomputable def cc (k : ℕ) : ℝ := if Even k then 1 else -1

lemma cc_sq (k : ℕ) : cc k ^ 2 = 1 := by rw [cc]; split_ifs <;> norm_num
lemma cc_abs (k : ℕ) : |cc k| = 1 := by rw [cc]; split_ifs <;> norm_num
lemma cc_succ (k : ℕ) : cc (k + 1) = -cc k := by
  by_cases h : Even k
  · rw [cc, cc, ite_eq_left h, ite_eq_right (by rw [Nat.even_add_one]; exact not_not.2 h)]
  · rw [cc, cc, ite_eq_right h, ite_eq_left (Nat.even_add_one.2 h), neg_neg]

/-- Only one tooth contributes. -/
lemma single {g : ℝ → ℝ} (hg : ∀ X, 1 ≤ |X| → g X = 0) {k : ℤ}
    (h1 : -(n : ℤ) ≤ k) (h2 : k ≤ n) {u : ℝ} (hs : |u - 2 * k| ≤ 1) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, g (u - 2 * j) = g (u - 2 * k) := by
  refine Finset.sum_eq_single k (fun j _ hj ↦ hg _ ?_) fun h ↦ absurd (Finset.mem_Icc.2 ⟨h1, h2⟩) h
  have h3 : (1 : ℝ) ≤ |((j - k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hj)
  push_cast at h3
  have h4 : |2 * ((j : ℝ) - k)| ≤ |u - 2 * k| + |u - 2 * j| := by
    have := abs_sub (u - 2 * k) (u - 2 * j)
    rwa [show u - 2 * k - (u - 2 * j) = 2 * ((j : ℝ) - k) by ring] at this
  rw [abs_mul, abs_two] at h4
  linarith

/-- The pieces of the bump. -/
lemma bump_pieces (X : ℝ) : (|X| ≤ 1 / 2 → bb X = -X ∧ bf X = 1 / 4 - X ^ 2 / 2) ∧
    (1 / 2 ≤ X → X ≤ 1 → bb X = X - 1 ∧ bf X = (X - 1) ^ 2 / 2) ∧
    (-1 ≤ X → X ≤ -1 / 2 → bb X = X + 1 ∧ bf X = (X + 1) ^ 2 / 2) := by
  refine ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases bump_cases X with h | ⟨h, e1, e2, -⟩ | ⟨h, e1, e2, -⟩ | ⟨h, e1, e2, -⟩ | h
    · linarith
    · rw [e1, e2, show X = -1 / 2 by linarith]; norm_num
    · exact ⟨e2, e1⟩
    · rw [e1, e2, show X = 1 / 2 by linarith]; norm_num
    · linarith
  · rcases bump_cases X with h | ⟨h, e1, e2, -⟩ | ⟨h, e1, e2, -⟩ | ⟨h, e1, e2, -⟩ | ⟨h, e1, e2, -⟩
    · linarith
    · linarith
    · rw [e1, e2, show X = 1 / 2 by linarith]; norm_num
    · rw [e1, e2]; constructor <;> ring
    · rw [e1, e2, show X = 1 by linarith]; norm_num
  · rcases bump_cases X with ⟨h, e1, e2, -⟩ | ⟨h, e1, e2, -⟩ | ⟨h, e1, e2, -⟩ | ⟨h, e1, e2, -⟩ | h
    · rw [e1, e2, show X = -1 by linarith]; norm_num
    · rw [e1, e2]; constructor <;> ring
    · rw [e1, e2, show X = -1 / 2 by linarith]; norm_num
    · linarith
    · linarith

/-- **The pieces of the profile.** They are centered at the integers `0, …, 2(2n+1)`; the first and
the last one are cut into halves. -/
theorem piece {k : ℕ} (hk : k ≤ 2 * (2 * n + 1)) {x : ℝ}
    (hx : |x - k| ≤ 1 / 2) (h0 : 0 ≤ x) (h1 : x ≤ 2 * (2 * n + 1)) :
    s n x = cc k * (x - k) ∧ f n x = hh k + cc k / 2 * (x - k) ^ 2 := by
  obtain ⟨a1, a2⟩ := abs_le.1 hx
  have key : ∀ (j : ℤ) (_ : -(n : ℤ) ≤ j) (_ : j ≤ n) (_ : |x - (2 * n + 1) - 2 * j| ≤ 1),
      s n x = bb (x - (2 * n + 1) - 2 * j) ∧ f n x = bf (x - (2 * n + 1) - 2 * j) := fun j h1 h2
      h3 ↦ ⟨single n (fun X h ↦ bb_zero h) h1 h2 h3, single n (fun X h ↦ bf_zero h) h1 h2 h3⟩
  rcases Nat.even_or_odd k with he | ho
  · rw [cc, hh, ite_eq_left he, ite_eq_left he]
    obtain ⟨j, hj⟩ := he
    have ej : (k : ℝ) = 2 * j := by rw [hj]; push_cast; ring
    rcases le_total x k with h | h
    · -- the right half of a tooth
      rcases Nat.eq_zero_or_pos j with h0' | hp
      · have hx0 : x = k := le_antisymm h (by rw [ej, h0']; simpa using h0)
        obtain ⟨e1, e2⟩ := key (-n) le_rfl (by omega)
            (by rw [hx0, ej, h0']; push_cast; rw [abs_le]; constructor <;> linarith)
        obtain ⟨-, -, c⟩ := bump_pieces (x - (2 * n + 1) - 2 * (-n : ℤ))
        have ex : x = 0 := by rw [hx0, ej, h0']; simp
        obtain ⟨c1, c2⟩ := c (by rw [ex]; push_cast; linarith) (by rw [ex]; push_cast; linarith)
        rw [e1, e2, c1, c2, ej, h0', ex]
        push_cast
        constructor <;> ring
      · have hz : |x - (2 * n + 1) - 2 * ((j : ℤ) - 1 - n : ℤ)| ≤ 1 := by
          push_cast
          rw [abs_le]
          constructor <;> linarith
        obtain ⟨e1, e2⟩ := key ((j : ℤ) - 1 - n) (by omega) (by omega) hz
        obtain ⟨-, c, -⟩ := bump_pieces (x - (2 * n + 1) - 2 * ((j : ℤ) - 1 - n : ℤ))
        obtain ⟨c1, c2⟩ := c (by push_cast; linarith) (by push_cast; linarith)
        rw [e1, e2, c1, c2, ej]
        push_cast
        constructor <;> ring
    · -- the left half of a tooth
      rcases Nat.lt_or_ge j (2 * n + 1) with hp | hp
      · have hz : |x - (2 * n + 1) - 2 * ((j : ℤ) - n : ℤ)| ≤ 1 := by
          push_cast
          rw [abs_le]
          constructor <;> linarith
        obtain ⟨e1, e2⟩ := key ((j : ℤ) - n) (by omega) (by omega) hz
        obtain ⟨-, -, c⟩ := bump_pieces (x - (2 * n + 1) - 2 * ((j : ℤ) - n : ℤ))
        obtain ⟨c1, c2⟩ := c (by push_cast; linarith) (by push_cast; linarith)
        rw [e1, e2, c1, c2, ej]
        push_cast
        constructor <;> ring
      · have hj' : j = 2 * n + 1 := by omega
        have ek : (k : ℝ) = 2 * (2 * n + 1) := by rw [ej, hj']; push_cast; ring
        have ex : x = 2 * (2 * n + 1) := le_antisymm h1 (ek ▸ h)
        obtain ⟨e1, e2⟩ :=
          key n (by omega) le_rfl (by rw [ex]; push_cast; rw [abs_le]; constructor <;> linarith)
        obtain ⟨-, c, -⟩ := bump_pieces (x - (2 * n + 1) - 2 * (n : ℤ))
        obtain ⟨c1, c2⟩ := c (by rw [ex]; push_cast; linarith) (by rw [ex]; push_cast; linarith)
        rw [e1, e2, c1, c2, ek, ex]
        push_cast
        constructor <;> ring
  · rw [cc, hh, ite_eq_right (Nat.not_even_iff_odd.2 ho), ite_eq_right (Nat.not_even_iff_odd.2 ho)]
    obtain ⟨j, hj⟩ := ho
    have ej : (k : ℝ) = 2 * j + 1 := by rw [hj]; push_cast; ring
    have hz : |x - (2 * n + 1) - 2 * ((j : ℤ) - n : ℤ)| ≤ 1 / 2 := by
      push_cast
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨e1, e2⟩ := key ((j : ℤ) - n) (by omega) (by omega) (hz.trans (by norm_num))
    obtain ⟨c, -, -⟩ := bump_pieces (x - (2 * n + 1) - 2 * ((j : ℤ) - n : ℤ))
    obtain ⟨c1, c2⟩ := c hz
    rw [e1, e2, c1, c2, ej]
    push_cast
    constructor <;> ring

/-- Every point belongs to a piece. -/
lemma exists_piece {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2 * (2 * n + 1)) :
    ∃ k : ℕ, k ≤ 2 * (2 * n + 1) ∧ |x - k| ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋₊, ?_, ?_⟩
  · have h := Nat.floor_le (show 0 ≤ x + 1 / 2 by linarith)
    have h2 : (⌊x + 1 / 2⌋₊ : ℝ) < ((2 * (2 * n + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h2)
  · have h := Nat.floor_le (show 0 ≤ x + 1 / 2 by linarith)
    have h2 := Nat.lt_floor_add_one (x + 1 / 2)
    rw [abs_le]
    constructor <;> linarith

lemma s_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2 * (2 * n + 1)) : |s n x| ≤ 1 / 2 := by
  obtain ⟨k, hk, hx⟩ := exists_piece n h0 h1
  rw [(piece n hk hx h0 h1).1, abs_mul, cc_abs, one_mul]
  exact hx

/-- The cubic polynomials of the pieces. -/
theorem R_piece {k : ℕ} (hk : k ≤ 2 * (2 * n + 1)) {x : ℝ} (hx : |x - k| ≤ 1 / 2) (h0 : 0 ≤ x)
    (h1 : x ≤ 2 * (2 * n + 1)) : R n x = R n k + (x - k) ^ 3 / 3 := by
  have hk1 : (k : ℝ) ≤ 2 * (2 * n + 1) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have e : ∫ u in (k : ℝ)..x, s n u ^ 2 = ∫ u in (k : ℝ)..x, (u - k) ^ 2 := by
    refine integral_congr fun u hu ↦ ?_
    have hm : |u - k| ≤ 1 / 2 := by
      rw [abs_le] at hx ⊢
      rcases le_total (k : ℝ) x with h | h
      · rw [uIcc_of_le h] at hu
        constructor <;> linarith [hu.1, hu.2]
      · rw [uIcc_of_ge h] at hu
        constructor <;> linarith [hu.1, hu.2]
    have h2 := convex_iff_ordConnected.1 (convex_Icc (0 : ℝ) (2 * (2 * n + 1))) |>.uIcc_subset
        ⟨hk0, hk1⟩ ⟨h0, h1⟩ hu
    simp only [(piece n hk hm h2.1 h2.2).1, mul_pow, cc_sq, one_mul]
  have h2 : R n x - R n k = ∫ u in (k : ℝ)..x, s n u ^ 2 :=
    integral_interval_sub_left (((s_cont n).pow 2).intervalIntegrable _ _)
      (((s_cont n).pow 2).intervalIntegrable _ _)
  have h3 : ∫ u in (k : ℝ)..x, (u - k) ^ 2 = (x - k) ^ 3 / 3 := by
    rw [integral_comp_sub_right (f := fun u ↦ u ^ 2) (k : ℝ), integral_pow]
    norm_num
  linarith [e, h2, h3]

/-! ### The Cauchy-Schwarz inequality -/

/-- The defect in the Cauchy-Schwarz inequality is positive. -/
theorem defect_pos {x y : ℝ} (h0 : 0 ≤ x) (hxy : x < y) (h1 : y ≤ 2 * (2 * n + 1)) :
    0 < (y - x) * (R n y - R n x) - (f n y - f n x) ^ 2 := by
  obtain ⟨l, hl⟩ : ∃ l, l = (f n y - f n x) / (y - x) := ⟨_, rfl⟩
  have hd : 0 < y - x := by linarith
  have hl' : f n y - f n x = l * (y - x) := by rw [hl]; field_simp
  -- a point where the slope is not equal to `l`
  obtain ⟨z, hz, hzl⟩ : ∃ z ∈ Ioo x y, s n z ≠ l := by
    by_contra hc
    push Not at hc
    obtain ⟨k, hk, hx⟩ := exists_piece n h0 (hxy.le.trans h1)
    rw [abs_le] at hx
    -- there is an interval with positive length in `(x, y)` in a single piece
    obtain ⟨k', u, v, hk', hu, hv, huv, hu', hv'⟩ : ∃ (k' : ℕ) (u v : ℝ), k' ≤ 2 * (2 * n + 1) ∧
        u ∈ Ioo x y ∧ v ∈ Ioo x y ∧ u < v ∧ |u - k'| ≤ 1 / 2 ∧ |v - k'| ≤ 1 / 2 := by
      rcases lt_or_ge x (k + 1 / 2) with h | h
      · have hm : x < min y (k + 1 / 2) := lt_min hxy h
        have m1 := min_le_left y ((k : ℝ) + 1 / 2)
        have m2 := min_le_right y ((k : ℝ) + 1 / 2)
        refine ⟨k, (2 * x + min y (k + 1 / 2)) / 3, (x + 2 * min y (k + 1 / 2)) / 3,
          hk, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · have hk1 : k + 1 ≤ 2 * (2 * n + 1) := by
          have : (k : ℝ) < ((2 * (2 * n + 1) : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hm : x < min y (x + 1) := lt_min hxy (by linarith)
        have m1 := min_le_left y (x + 1)
        have m2 := min_le_right y (x + 1)
        refine ⟨k + 1, (2 * x + min y (x + 1)) / 3, (x + 2 * min y (x + 1)) / 3, hk1,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, ?_, ?_⟩ <;>
          push_cast <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    have a1 := (piece n hk' hu' (by linarith [hu.1]) (by linarith [hu.2])).1
    have a2 := (piece n hk' hv' (by linarith [hv.1]) (by linarith [hv.2])).1
    rw [hc u hu] at a1
    rw [hc v hv] at a2
    have a3 : cc k' * (v - u) = 0 := by linarith
    have a4 : cc k' ≠ 0 := fun h ↦ by simpa [h] using cc_abs k'
    rcases mul_eq_zero.1 a3 with h | h
    · exact a4 h
    · linarith
  have hpos : 0 < ∫ u in x..y, (s n u - l) ^ 2 := by
    refine intervalIntegral.integral_pos hxy (((s_cont n).sub continuous_const).pow 2).continuousOn
      (fun u _ ↦ sq_nonneg _) ⟨z, ⟨hz.1.le, hz.2.le⟩, ?_⟩
    exact pow_pos_of_ne (sub_ne_zero.2 hzl)
  have hint : ∫ u in x..y, (s n u - l) ^ 2 =
      (R n y - 2 * l * f n y + l ^ 2 * y) - (R n x - 2 * l * f n x + l ^ 2 * x) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun u ↦ R n u - 2 * l * f n u + l ^ 2 * u)
        (fun u _ ↦ ?_) ((((s_cont n).sub continuous_const).pow 2).intervalIntegrable _ _)
    refine (((R_deriv n u).sub ((f_deriv n u).const_mul (2 * l))).add
      ((hasDerivAt_id' u).const_mul (l ^ 2))).congr_deriv ?_
    ring
  rw [hint] at hpos
  have := mul_pos hd hpos
  nlinarith
where pow_pos_of_ne {z : ℝ} (h : z ≠ 0) : 0 < z ^ 2 := by positivity

lemma defect_nonneg {x y : ℝ} (h0 : 0 ≤ x) (h0' : 0 ≤ y) (h1 : x ≤ 2 * (2 * n + 1))
    (h1' : y ≤ 2 * (2 * n + 1)) : 0 ≤ (y - x) * (R n y - R n x) - (f n y - f n x) ^ 2 := by
  rcases lt_trichotomy x y with h | h | h
  · exact (defect_pos n h0 h h1').le
  · rw [h]; simp
  · have := defect_pos n h0' h h1
    linarith

lemma P_pos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 2 * (2 * n + 1)) : 0 < x * R n x - f n x ^ 2 := by
  have := defect_pos n le_rfl h0 h1
  rwa [R_zero, f_zero, sub_zero, sub_zero, sub_zero] at this

/-- **The value at the center of a piece.** -/
theorem R_center {k : ℕ} (hk : k ≤ 2 * (2 * n + 1)) : R n k = k / 12 := by
  induction k with
  | zero => simp [R_zero]
  | succ k ih =>
    have h := ih (by omega)
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (2 * n + 1) := by exact_mod_cast hk
    have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
    push_cast at h1
    have e1 := R_piece n (k := k) (by omega) (x := k + 1 / 2)
        (by rw [add_sub_cancel_left, abs_of_pos]; norm_num) (by linarith) (by linarith)
    have e2 := R_piece n hk (x := k + 1 / 2) (by push_cast; rw [abs_le]; constructor <;> linarith)
        (by linarith) (by linarith)
    push_cast at e2 ⊢
    rw [e1, h] at e2
    ring_nf at e2 ⊢
    linarith

/-! ### Two points on different sides -/

/-- The chord condition for two points with distances `a u` and `a' v` from the corner; `c` is the
cosine of the angle. -/
noncomputable def corner (n n' : ℕ) (a a' c u v : ℝ) : ℝ :=
  a * u * (a * R n u) + a' * v * (a' * R n' v) -
    c * (a * u * (a' * R n' v) + a' * v * (a * R n u)) - (a * f n u - a' * f n' v) ^ 2

/-- The profile does not depend on the number of teeth. -/
lemma indep {n n' : ℕ} (h : n ≤ n') {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 2 * (2 * n + 1)) : f n x = f n' x ∧ R n x = R n' x := by
  obtain ⟨k, hk, hx⟩ := exists_piece n h0 h1
  have hk' : k ≤ 2 * (2 * n' + 1) := by omega
  have h1' : x ≤ 2 * (2 * n' + 1) := by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    linarith
  rw [(piece n hk hx h0 h1).2, (piece n' hk' hx h0 h1').2, R_piece n hk hx h0 h1,
    R_piece n' hk' hx h0 h1', R_center n hk, R_center n' hk']
  exact ⟨rfl, rfl⟩

lemma corner_ge_aux {n : ℕ} {a a' c u v : ℝ} (ha : 0 < a)
    (ha' : 0 < a') (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u ≤ 2 * (2 * n + 1))
    (hv1 : v ≤ 2 * (2 * n + 1)) (hc : c ≤ 1) : a * (a - a' * max c 0) * (u * R n u - f n u ^ 2) +
    a' * (a' - a * max c 0) * (v * R n v - f n v ^ 2) ≤ corner n n a a' c u v := by
  have h1 := defect_nonneg n hu hv hu1 hv1
  have h2 := mul_nonneg (f_nonneg n u) (f_nonneg n v)
  have hR : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ R n x := fun h ↦ integral_nonneg h fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ u * R n v + v * R n u := by have := hR hu; have := hR hv; positivity
  have h4 : 0 < a * a' := by positivity
  rw [corner]
  rcases le_total c 0 with h | h
  · rw [max_eq_right h]
    have : 0 ≤ a * a' * (-c * (u * R n v + v * R n u) + 2 * (f n u * f n v)) := by
      have := mul_nonneg (neg_nonneg.2 h) h3
      positivity
    linarith
  · rw [max_eq_left h]
    have k1 := mul_nonneg (mul_nonneg h4.le h) h1
    have k2 := mul_nonneg (mul_nonneg h4.le (sub_nonneg.2 hc)) h2
    linarith

/-- **Two points on different sides**, [CM], Lemma 7.1 (H4). This follows from the Cauchy-Schwarz
inequality for the two points on one side. -/
theorem corner_ge {n n' : ℕ} {a a' c u v : ℝ} (ha : 0 < a)
    (ha' : 0 < a') (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u ≤ 2 * (2 * n + 1))
    (hv1 : v ≤ 2 * (2 * n' + 1)) (hc : c ≤ 1) : a * (a - a' * max c 0) * (u * R n u - f n u ^ 2) +
    a' * (a' - a * max c 0) * (v * R n' v - f n' v ^ 2) ≤ corner n n' a a' c u v := by
  have m1 : (n : ℝ) ≤ (max n n' : ℕ) := by exact_mod_cast le_max_left n n'
  have m2 : (n' : ℝ) ≤ (max n n' : ℕ) := by exact_mod_cast le_max_right n n'
  have h := corner_ge_aux (n := max n n') ha ha' hu hv (by linarith) (by linarith) hc
  obtain ⟨e1, e2⟩ := indep (le_max_left n n') hu hu1
  obtain ⟨e3, e4⟩ := indep (le_max_right n n') hv hv1
  rw [corner] at h ⊢
  rwa [e1, e2, e3, e4]

theorem corner_pos {n n' : ℕ} {a a' c u v : ℝ} (ha : 0 < a) (ha' : 0 < a') (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu1 : u ≤ 2 * (2 * n + 1)) (hv1 : v ≤ 2 * (2 * n' + 1)) (hc : c ≤ 1) (h : a' * max c 0 < a)
    (h' : a * max c 0 < a') (h0 : 0 < u ∨ 0 < v) : 0 < corner n n' a a' c u v := by
  refine lt_of_lt_of_le ?_ (corner_ge ha ha' hu hv hu1 hv1 hc)
  have k1 : 0 < a * (a - a' * max c 0) := mul_pos ha (by linarith)
  have k2 : 0 < a' * (a' - a * max c 0) := mul_pos ha' (by linarith)
  have nn : ∀ (m : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 2 * (2 * m + 1) → 0 ≤ x * R m x - f m x ^ 2 :=
    fun m x h h1 ↦ by
    have := defect_nonneg m le_rfl h (by positivity) h1
    rwa [R_zero, f_zero, sub_zero, sub_zero, sub_zero] at this
  have p1 := nn n hu hu1
  have p2 := nn n' hv hv1
  rcases h0 with h0 | h0
  · have := P_pos n h0 hu1
    positivity
  · have := P_pos n' h0 hv1
    positivity

end Confinement.Jp
