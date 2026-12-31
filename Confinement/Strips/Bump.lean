/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The profile of a tooth

[CM], Section 6.1. The bump `f`, with `f' = b`, and the primitives `R₀` of `b²` and `F₀` of `f`, as
combinations of powers of positive parts. The strict Cauchy-Schwarz inequality gives (H4) for two
points on the same side.
-/

open Set

namespace Confinement

/-- **The strict Cauchy-Schwarz inequality** for two points on an exact side: `f' = u` and
`R' = u²`, and `u` is not constant between them. -/
theorem chord_strict {f R u : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (u t) t) (hR : ∀ t ∈ Icc x y, HasDerivAt R (u t ^ 2) t)
    (hu : ∃ s ∈ Ioo x y, ∃ t ∈ Ioo x y, u s ≠ u t) : (f y - f x) ^ 2 < (y - x) * (R y - R x) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (f y - f x) / (y - x) := ⟨_, rfl⟩
  have h0 : 0 < y - x := by linarith
  have hm' : m * (y - x) = f y - f x := by rw [hm, div_mul_cancel₀ _ h0.ne']
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t ↦ R t - 2 * m * f t + m ^ 2 * t := ⟨_, rfl⟩
  have hd : ∀ t ∈ Icc x y, HasDerivAt g ((u t - m) ^ 2) t := fun t ht ↦ by
    rw [hg]
    refine (((hR t ht).sub ((hf t ht).const_mul (2 * m))).add
      ((hasDerivAt_id t).const_mul (m ^ 2))).congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Icc x y) := monotoneOn_of_deriv_nonneg (convex_Icc x y)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hd t (interior_subset ht)).deriv]
      positivity
  have e : g y - g x = (R y - R x) - m * (f y - f x) := by
    simp only [hg]
    linear_combination m * hm'
  have hx := left_mem_Icc.2 hxy.le
  have hy := right_mem_Icc.2 hxy.le
  have h1 : g x < g y := by
    refine lt_of_le_of_ne (hmono hx hy hxy.le) fun h ↦ ?_
    have hc : ∀ t ∈ Icc x y, g t = g x := fun t ht ↦
      le_antisymm ((hmono ht hy ht.2).trans h.ge) (hmono hx ht ht.1)
    have hz : ∀ t ∈ Ioo x y, u t = m := fun t ht ↦ by
      have h2 : HasDerivAt g 0 t := (hasDerivAt_const t (g x)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hc)
      have := (hd t (Ioo_subset_Icc_self ht)).unique h2
      linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
    obtain ⟨s, hs, t, ht, hst⟩ := hu
    exact hst ((hz s hs).trans (hz t ht).symm)
  have h2 : m * (f y - f x) < R y - R x := by linarith
  have h3 := mul_lt_mul_of_pos_left h2 h0
  have h4 : (y - x) * (m * (f y - f x)) = (f y - f x) ^ 2 := by
    rw [← hm']
    ring
  linarith

/-- The positive part. -/
noncomputable def pp (x : ℝ) : ℝ := max x 0

lemma pp_pos {x : ℝ} (h : 0 ≤ x) : pp x = x := max_eq_left h
lemma pp_neg {x : ℝ} (h : x ≤ 0) : pp x = 0 := max_eq_right h
lemma pp_nonneg (x : ℝ) : 0 ≤ pp x := le_max_right _ _

/-- The powers of the positive part are differentiable. -/
lemma pp_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x ↦ pp x ^ (n + 2)) ((n + 2) * pp x ^ (n + 1)) x := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ (n + 2)) ((n + 2) * x ^ (n + 1)) x := fun x ↦ by
    simpa using hasDerivAt_pow (n + 2) x
  rcases lt_trichotomy x 0 with h | h | h
  · rw [pp_neg h.le, zero_pow n.succ_ne_zero, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    rw [pp_neg hy.le, zero_pow (by simp)]
  · subst h
    rw [pp_neg le_rfl, zero_pow n.succ_ne_zero, mul_zero]
    have h2 := (h1 0).hasDerivWithinAt (s := Ici 0)
    rw [zero_pow n.succ_ne_zero, mul_zero] at h2
    have h3 : HasDerivWithinAt (fun x ↦ pp x ^ (n + 2)) 0 (Ici 0) 0 :=
      h2.congr (fun y hy ↦ by rw [pp_pos hy]) (by rw [pp_pos le_rfl])
    have h4 : HasDerivWithinAt (fun x ↦ pp x ^ (n + 2)) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr
        (fun y hy ↦ by rw [pp_neg hy, zero_pow (by simp)])
        (by rw [pp_neg le_rfl, zero_pow (by simp)])
    have h5 := h3.union h4
    rwa [Ici_union_Iic, hasDerivWithinAt_univ] at h5
  · rw [pp_pos h.le]
    refine (h1 x).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    rw [pp_pos hy.le]

/-- The bump, [CM], Section 6.1. -/
noncomputable def bf (X : ℝ) : ℝ :=
  1 / 2 * (pp (X + 1) ^ 2 - 2 * pp (X + 1 / 2) ^ 2 + 2 * pp (X - 1 / 2) ^ 2 - pp (X - 1) ^ 2)

/-- Its derivative. -/
noncomputable def bb (X : ℝ) : ℝ :=
  pp (X + 1) - 2 * pp (X + 1 / 2) + 2 * pp (X - 1 / 2) - pp (X - 1)

/-- The primitive of `b²`. -/
noncomputable def bR (X : ℝ) : ℝ :=
  1 / 3 * pp (X + 1) ^ 3 - pp (X + 1 / 2) ^ 2 - pp (X - 1 / 2) ^ 2 - 1 / 3 * pp (X - 1) ^ 3

/-- The primitive of `f`. -/
noncomputable def bF (X : ℝ) : ℝ :=
  1 / 6 * (pp (X + 1) ^ 3 - 2 * pp (X + 1 / 2) ^ 3 + 2 * pp (X - 1 / 2) ^ 3 - pp (X - 1) ^ 3)

/-- The five intervals. -/
lemma bump_cases (X : ℝ) :
    (X ≤ -1 ∧ bf X = 0 ∧ bb X = 0 ∧ bR X = 0 ∧ bF X = 0) ∨ ((-1 ≤ X ∧ X ≤ -1 / 2) ∧
    bf X = (1 + X) ^ 2 / 2 ∧ bb X = 1 + X ∧ bR X = (1 + X) ^ 3 / 3 ∧ bF X = (1 + X) ^ 3 / 6) ∨
    ((-1 / 2 ≤ X ∧ X ≤ 1 / 2) ∧ bf X = 1 / 4 - X ^ 2 / 2 ∧ bb X = -X ∧ bR X = 1 / 12 + X ^ 3 / 3 ∧
    bF X = 1 / 8 + X / 4 - X ^ 3 / 6) ∨ ((1 / 2 ≤ X ∧ X ≤ 1) ∧ bf X = (1 - X) ^ 2 / 2 ∧
    bb X = -(1 - X) ∧ bR X = 1 / 6 - (1 - X) ^ 3 / 3 ∧ bF X = 1 / 4 - (1 - X) ^ 3 / 6) ∨
    (1 ≤ X ∧ bf X = 0 ∧ bb X = 0 ∧ bR X = 1 / 6 ∧ bF X = 1 / 4) := by
  rcases le_total X (-1) with h | h
  · refine .inl ⟨h, ?_⟩
    rw [bf, bb, bR, bF, pp_neg (by linarith : X + 1 ≤ 0), pp_neg (by linarith : X + 1 / 2 ≤ 0),
      pp_neg (by linarith : X - 1 / 2 ≤ 0), pp_neg (by linarith : X - 1 ≤ 0)]
    norm_num
  rcases le_total X (-1 / 2) with h1 | h1
  · refine .inr (.inl ⟨⟨h, h1⟩, ?_⟩)
    rw [bf, bb, bR, bF, pp_pos (by linarith : 0 ≤ X + 1), pp_neg (by linarith : X + 1 / 2 ≤ 0),
      pp_neg (by linarith : X - 1 / 2 ≤ 0), pp_neg (by linarith : X - 1 ≤ 0)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rcases le_total X (1 / 2) with h2 | h2
  · refine .inr (.inr (.inl ⟨⟨h1, h2⟩, ?_⟩))
    rw [bf, bb, bR, bF, pp_pos (by linarith : 0 ≤ X + 1), pp_pos (by linarith : 0 ≤ X + 1 / 2),
      pp_neg (by linarith : X - 1 / 2 ≤ 0), pp_neg (by linarith : X - 1 ≤ 0)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rcases le_total X 1 with h3 | h3
  · refine .inr (.inr (.inr (.inl ⟨⟨h2, h3⟩, ?_⟩)))
    rw [bf, bb, bR, bF, pp_pos (by linarith : 0 ≤ X + 1), pp_pos (by linarith : 0 ≤ X + 1 / 2),
      pp_pos (by linarith : 0 ≤ X - 1 / 2), pp_neg (by linarith : X - 1 ≤ 0)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · refine .inr (.inr (.inr (.inr ⟨h3, ?_⟩)))
    rw [bf, bb, bR, bF, pp_pos (by linarith : 0 ≤ X + 1), pp_pos (by linarith : 0 ≤ X + 1 / 2),
      pp_pos (by linarith : 0 ≤ X - 1 / 2), pp_pos (by linarith : 0 ≤ X - 1)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma pp_shift (n : ℕ) (c X : ℝ) :
    HasDerivAt (fun X ↦ pp (X + c) ^ (n + 2)) ((n + 2) * pp (X + c) ^ (n + 1)) X :=
  (HasDerivAt.comp (h := fun y ↦ y + c) X (pp_deriv n (X + c))
    ((hasDerivAt_id' X).add_const c)).congr_deriv (mul_one _)

lemma pp_shift' (n : ℕ) (c X : ℝ) :
    HasDerivAt (fun X ↦ pp (X - c) ^ (n + 2)) ((n + 2) * pp (X - c) ^ (n + 1)) X :=
  (HasDerivAt.comp (h := fun y ↦ y - c) X (pp_deriv n (X - c))
    ((hasDerivAt_id' X).sub_const c)).congr_deriv (mul_one _)

lemma bf_deriv (X : ℝ) : HasDerivAt bf (bb X) X := by
  refine ((((pp_shift 0 1 X).sub ((pp_shift 0 (1 / 2) X).const_mul 2)).add
    ((pp_shift' 0 (1 / 2) X).const_mul 2)).sub (pp_shift' 0 1 X) |>.const_mul (1 / 2)).congr_deriv
    ?_
  rw [bb]
  norm_num
  ring

lemma bF_deriv (X : ℝ) : HasDerivAt bF (bf X) X := by
  refine ((((pp_shift 1 1 X).sub ((pp_shift 1 (1 / 2) X).const_mul 2)).add
    ((pp_shift' 1 (1 / 2) X).const_mul 2)).sub (pp_shift' 1 1 X) |>.const_mul (1 / 6)).congr_deriv
    ?_
  rw [bf]
  norm_num
  ring

lemma bR_deriv (X : ℝ) : HasDerivAt bR (bb X ^ 2) X := by
  refine ((((pp_shift 1 1 X).const_mul (1 / 3)).sub (pp_shift 0 (1 / 2) X)).sub
    (pp_shift' 0 (1 / 2) X) |>.sub ((pp_shift' 1 1 X).const_mul (1 / 3))).congr_deriv ?_
  have e :
      bb X ^ 2 = pp (X + 1) ^ 2 - 2 * pp (X + 1 / 2) - 2 * pp (X - 1 / 2) - pp (X - 1) ^ 2 := by
    rcases bump_cases X with h | h | h | h | h
    · rw [h.2.2.1, pp_neg (by linarith : X + 1 ≤ 0), pp_neg (by linarith : X + 1 / 2 ≤ 0),
        pp_neg (by linarith : X - 1 / 2 ≤ 0), pp_neg (by linarith : X - 1 ≤ 0)]
      ring
    · rw [h.2.2.1, pp_pos (by linarith : 0 ≤ X + 1), pp_neg (by linarith : X + 1 / 2 ≤ 0),
        pp_neg (by linarith : X - 1 / 2 ≤ 0), pp_neg (by linarith : X - 1 ≤ 0)]
      ring
    · rw [h.2.2.1, pp_pos (by linarith : 0 ≤ X + 1), pp_pos (by linarith : 0 ≤ X + 1 / 2),
        pp_neg (by linarith : X - 1 / 2 ≤ 0), pp_neg (by linarith : X - 1 ≤ 0)]
      ring
    · rw [h.2.2.1, pp_pos (by linarith : 0 ≤ X + 1), pp_pos (by linarith : 0 ≤ X + 1 / 2),
        pp_pos (by linarith : 0 ≤ X - 1 / 2), pp_neg (by linarith : X - 1 ≤ 0)]
      ring
    · rw [h.2.2.1, pp_pos (by linarith : 0 ≤ X + 1), pp_pos (by linarith : 0 ≤ X + 1 / 2),
        pp_pos (by linarith : 0 ≤ X - 1 / 2), pp_pos (by linarith : 0 ≤ X - 1)]
      ring
  rw [e]
  norm_num
  ring

lemma bb_continuous : Continuous bb := by
  unfold bb pp
  fun_prop

/-- The values at the ends, [CM], Section 6.1. -/
lemma bump_one : bf 1 = 0 ∧ bb 1 = 0 ∧ bR 1 = 1 / 6 ∧ bF 1 = 1 / 4 ∧ bf (-1) = 0 ∧ bb (-1) = 0 ∧
    bR (-1) = 0 ∧ bF (-1) = 0 := by
  norm_num [bf, bb, bR, bF, pp]

lemma bf_nonneg (X : ℝ) : 0 ≤ bf X := by
  rcases bump_cases X with h | h | ⟨h, e, -⟩ | h | h
  · exact h.2.1.ge
  · rw [h.2.1]
    positivity
  · rw [e]
    nlinarith
  · rw [h.2.1]
    positivity
  · exact h.2.1.ge

lemma bf_le (X : ℝ) : bf X ≤ 1 / 4 := by
  rcases bump_cases X with h | ⟨h, e, -⟩ | ⟨h, e, -⟩ | ⟨h, e, -⟩ | h
  · linarith [h.2.1]
  · rw [e]
    nlinarith
  · rw [e]
    nlinarith
  · rw [e]
    nlinarith
  · linarith [h.2.1]

lemma bf_zero {X : ℝ} (h : 1 ≤ |X|) : bf X = 0 := by
  rcases le_abs.1 h with h | h
  · rcases bump_cases X with h' | h' | h' | ⟨h', e, -⟩ | h'
    · linarith
    · linarith
    · linarith
    · rw [e, le_antisymm h'.2 h]
      norm_num
    · exact h'.2.1
  · rcases bump_cases X with h' | ⟨h', e, -⟩ | h' | h' | h'
    · exact h'.2.1
    · rw [e, show X = -1 by linarith]
      norm_num
    · linarith
    · linarith
    · linarith

/-- The bump is comparable to the square of the distance to the ends. -/
lemma bf_dist {X : ℝ} (h : |X| ≤ 1) : (1 - |X|) ^ 2 / 4 ≤ bf X ∧ bf X ≤ (1 - |X|) ^ 2 / 2 := by
  have h1 := abs_le.1 h
  have hs : |X| ^ 2 = X ^ 2 := sq_abs X
  rcases bump_cases X with h' | ⟨h', e, -⟩ | ⟨h', e, -⟩ | ⟨h', e, -⟩ | h'
  · rw [show X = -1 by linarith, abs_neg, abs_one, bf_zero (by simp)]
    norm_num
  · rw [e, abs_of_nonpos (by linarith)]
    constructor <;> nlinarith
  · have h2 : |X| ≤ 1 / 2 := abs_le.2 ⟨by linarith, h'.2⟩
    have h3 := abs_nonneg X
    rw [e, ← hs]
    constructor <;> nlinarith
  · rw [e, abs_of_nonneg (by linarith)]
    constructor <;> nlinarith
  · rw [show X = 1 by linarith, abs_one, bf_zero (by simp)]
    norm_num

/-- `b` is not constant on any interval in `[-1, 1]`. -/
lemma bb_nonconst {x y : ℝ} (hx : -1 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) : ∃ s ∈ Ioo x y, ∃ t ∈ Ioo x y, bb s ≠ bb t := by
  have key : ∀ (y' c σ : ℝ), x < y' → y' ≤ y → σ ≠ 0 → (∀ t ∈ Ioo x y', bb t = c + σ * t) →
      ∃ s ∈ Ioo x y, ∃ t ∈ Ioo x y, bb s ≠ bb t := fun y' c σ h1 h2 h3 h4 ↦ by
    refine ⟨(2 * x + y') / 3, ⟨by linarith, by linarith⟩, (x + 2 * y') / 3,
      ⟨by linarith, by linarith⟩, fun h ↦ ?_⟩
    rw [h4 _ ⟨by linarith, by linarith⟩, h4 _ ⟨by linarith, by linarith⟩] at h
    have h5 := mul_left_cancel₀ h3 (add_left_cancel h)
    linarith
  rcases lt_or_ge x (-1 / 2) with h | h
  · refine key (min y (-1 / 2)) 1 1 (lt_min hxy h) (min_le_left _ _) one_ne_zero fun t ht ↦ ?_
    have h1 := ht.2.trans_le (min_le_right _ _)
    rw [bb, pp_pos (by linarith [ht.1] : 0 ≤ t + 1), pp_neg (by linarith : t + 1 / 2 ≤ 0),
      pp_neg (by linarith : t - 1 / 2 ≤ 0), pp_neg (by linarith : t - 1 ≤ 0)]
    ring
  rcases lt_or_ge x (1 / 2) with h' | h'
  · refine key (min y (1 / 2)) 0 (-1) (lt_min hxy h') (min_le_left _ _) (by norm_num) fun t ht ↦ ?_
    have h1 := ht.2.trans_le (min_le_right _ _)
    rw [bb, pp_pos (by linarith [ht.1] : 0 ≤ t + 1), pp_pos (by linarith [ht.1] : 0 ≤ t + 1 / 2),
      pp_neg (by linarith : t - 1 / 2 ≤ 0), pp_neg (by linarith : t - 1 ≤ 0)]
    ring
  · refine key y (-1) 1 hxy le_rfl one_ne_zero fun t ht ↦ ?_
    rw [bb, pp_pos (by linarith [ht.1] : 0 ≤ t + 1), pp_pos (by linarith [ht.1] : 0 ≤ t + 1 / 2),
      pp_pos (by linarith [ht.1] : 0 ≤ t - 1 / 2), pp_neg (by linarith [ht.2] : t - 1 ≤ 0)]
    ring

/-- **Two points on a seam or on the end of a tooth.** -/
theorem bump_chord {x y : ℝ} (hx : -1 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    (bf y - bf x) ^ 2 < (y - x) * (bR y - bR x) :=
  chord_strict hxy (fun t _ ↦ bf_deriv t) (fun t _ ↦ bR_deriv t) (bb_nonconst hx hxy hy)

end Confinement
