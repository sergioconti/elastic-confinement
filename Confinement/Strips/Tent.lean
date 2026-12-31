/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Bump

/-!
# The width of the rounded crease

[CM], Section 6.1. The width `ξ` is a tent of height `ε` at the cut `0`, with slopes `ε sₗ` on the
left and `-ε sᵣ` on the right, rounded in the interval `(-r, r)`. We use a piecewise cubic function
there, instead of a convolution; it is of class `C²`.
-/

open Set

namespace Confinement

/-- The rounded positive part. -/
noncomputable def rd (r x : ℝ) : ℝ :=
  (pp (x + r) ^ 3 - 2 * pp (x + 0) ^ 3 + pp (x - r) ^ 3) / (6 * r ^ 2)

/-- Its derivative. -/
noncomputable def rd₁ (r x : ℝ) : ℝ :=
  (pp (x + r) ^ 2 - 2 * pp (x + 0) ^ 2 + pp (x - r) ^ 2) / (2 * r ^ 2)

/-- Its second derivative. -/
noncomputable def rd₂ (r x : ℝ) : ℝ := (pp (x + r) - 2 * pp (x + 0) + pp (x - r)) / r ^ 2

variable {r x : ℝ}

lemma rd_deriv (r x : ℝ) : HasDerivAt (rd r) (rd₁ r x) x := by
  refine ((((pp_shift 1 r x).sub ((pp_shift 1 0 x).const_mul 2)).add (pp_shift' 1 r x)).div_const
    (6 * r ^ 2)).congr_deriv ?_
  rw [rd₁]
  norm_num
  ring

lemma rd₁_deriv (r x : ℝ) : HasDerivAt (rd₁ r) (rd₂ r x) x := by
  refine ((((pp_shift 0 r x).sub ((pp_shift 0 0 x).const_mul 2)).add (pp_shift' 0 r x)).div_const
    (2 * r ^ 2)).congr_deriv ?_
  rw [rd₂]
  norm_num
  ring

lemma rd₂_continuous (r : ℝ) : Continuous (rd₂ r) := by
  unfold rd₂ pp
  fun_prop

lemma rd_left (hr : 0 < r) (h : x ≤ -r) : rd r x = 0 ∧ rd₁ r x = 0 ∧ rd₂ r x = 0 := by
  rw [rd, rd₁, rd₂, pp_neg (by linarith : x + r ≤ 0), pp_neg (by linarith : x + 0 ≤ 0),
    pp_neg (by linarith : x - r ≤ 0)]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma rd_right (hr : 0 < r) (h : r ≤ x) : rd r x = x ∧ rd₁ r x = 1 ∧ rd₂ r x = 0 := by
  rw [rd, rd₁, rd₂, pp_pos (by linarith : 0 ≤ x + r), pp_pos (by linarith : 0 ≤ x + 0),
    pp_pos (by linarith : 0 ≤ x - r)]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

lemma rd₂_mem (hr : 0 < r) (x : ℝ) : 0 ≤ rd₂ r x ∧ rd₂ r x ≤ 1 / r ∧ (r ≤ |x| → rd₂ r x = 0) := by
  have e : 1 / r = r / r ^ 2 := by field_simp
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · refine div_nonneg ?_ (sq_nonneg r)
    rcases le_total x (-r) with h | h
    · rw [pp_neg (by linarith : x + r ≤ 0), pp_neg (by linarith : x + 0 ≤ 0),
        pp_neg (by linarith : x - r ≤ 0)]
      linarith
    rw [pp_pos (by linarith : 0 ≤ x + r)]
    rcases le_total 0 x with h0 | h0
    · rw [pp_pos (by linarith : 0 ≤ x + 0)]
      linarith [le_max_left (x - r) 0, show pp (x - r) = max (x - r) 0 from rfl]
    · rw [pp_neg (by linarith : x + 0 ≤ 0)]
      linarith [pp_nonneg (x - r)]
  · rw [e, rd₂]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg r)
    rcases le_total x r with h | h
    · rw [pp_neg (by linarith : x - r ≤ 0)]
      rcases le_total 0 x with h0 | h0
      · rw [pp_pos (by linarith : 0 ≤ x + r), pp_pos (by linarith : 0 ≤ x + 0)]
        linarith
      · rw [pp_neg (by linarith : x + 0 ≤ 0)]
        rcases le_total 0 (x + r) with h1 | h1
        · rw [pp_pos h1]
          linarith
        · rw [pp_neg h1]
          linarith
    · rw [pp_pos (by linarith : 0 ≤ x + r), pp_pos (by linarith : 0 ≤ x + 0),
        pp_pos (by linarith : 0 ≤ x - r)]
      linarith
  · rcases le_abs.1 h with h | h
    · exact (rd_right hr h).2.2
    · exact (rd_left hr (by linarith)).2.2

lemma rd₁_mono (hr : 0 < r) : Monotone (rd₁ r) :=
  monotone_of_deriv_nonneg (fun x ↦ (rd₁_deriv r x).differentiableAt) fun x ↦ by
    rw [(rd₁_deriv r x).deriv]
    exact (rd₂_mem hr x).1

lemma rd₁_mem (hr : 0 < r) (x : ℝ) : 0 ≤ rd₁ r x ∧ rd₁ r x ≤ 1 := by
  constructor
  · rcases le_total x (-r) with h | h
    · rw [(rd_left hr h).2.1]
    · have := rd₁_mono hr h
      rwa [(rd_left hr le_rfl).2.1] at this
  · rcases le_total r x with h | h
    · rw [(rd_right hr h).2.1]
    · have := rd₁_mono hr h
      rwa [(rd_right hr le_rfl).2.1] at this

/-- The rounding is above the positive part, and the difference is at most `r`. -/
lemma rd_ge (hr : 0 < r) (x : ℝ) : pp x ≤ rd r x ∧ rd r x ≤ pp x + r := by
  have hm : Monotone (rd r) :=
    monotone_of_deriv_nonneg (fun x ↦ (rd_deriv r x).differentiableAt) fun x ↦ by
    rw [(rd_deriv r x).deriv]
    exact (rd₁_mem hr x).1
  have ha : Antitone fun x ↦ rd r x - x := antitone_of_deriv_nonpos
      (fun x ↦ ((rd_deriv r x).sub (hasDerivAt_id' x)).differentiableAt) fun x ↦ by
    have h1 : HasDerivAt (fun x ↦ rd r x - x) (rd₁ r x - 1) x :=
      (rd_deriv r x).sub (hasDerivAt_id' x)
    rw [h1.deriv]
    linarith [(rd₁_mem hr x).2]
  have h1 : 0 ≤ rd r x := by
    rcases le_total x (-r) with h | h
    · rw [(rd_left hr h).1]
    · have := hm h
      rwa [(rd_left hr le_rfl).1] at this
  have h2 : x ≤ rd r x := by
    rcases le_total r x with h | h
    · rw [(rd_right hr h).1]
    · have := ha h
      dsimp only at this
      rw [(rd_right hr le_rfl).1] at this
      linarith
  refine ⟨max_le h2 h1, ?_⟩
  rcases le_total r x with h | h
  · rw [(rd_right hr h).1, pp_pos (by linarith)]
    linarith
  · have := hm h
    rw [(rd_right hr le_rfl).1] at this
    linarith [pp_nonneg x]

namespace Tent

variable (ε sl sr r : ℝ)

/-- The width. -/
noncomputable def ξ (x : ℝ) : ℝ := ε * (1 + sl * x - (sl + sr) * rd r x)
noncomputable def ξ₁ (x : ℝ) : ℝ := ε * (sl - (sl + sr) * rd₁ r x)
noncomputable def ξ₂ (x : ℝ) : ℝ := -(ε * (sl + sr) * rd₂ r x)

variable {ε sl sr r}

lemma ξ_deriv (x : ℝ) : HasDerivAt (ξ ε sl sr r) (ξ₁ ε sl sr r x) x := by
  refine ((((hasDerivAt_id' x).const_mul sl).const_add 1).sub
    ((rd_deriv r x).const_mul (sl + sr))).const_mul ε |>.congr_deriv ?_
  rw [ξ₁]
  ring

lemma ξ₁_deriv (x : ℝ) : HasDerivAt (ξ₁ ε sl sr r) (ξ₂ ε sl sr r x) x := by
  refine (((rd₁_deriv r x).const_mul (sl + sr)).const_sub sl).const_mul ε |>.congr_deriv ?_
  rw [ξ₂]
  ring

/-- **The bounds for the width**, for slopes in `[0, S]`. -/
theorem bounds (hε : 0 ≤ ε) (hl : 0 ≤ sl) (hr' : 0 ≤ sr)
    {S : ℝ} (hlS : sl ≤ S) (hrS : sr ≤ S) (hr : 0 < r) (x : ℝ) :
    |ξ₁ ε sl sr r x| ≤ ε * S ∧ |ξ₂ ε sl sr r x| ≤ 2 * (ε * S / r) ∧ (r ≤ |x| → ξ₂ ε sl sr r x = 0) ∧
    ε * (1 - S * (|x| + 2 * r)) ≤ ξ ε sl sr r x ∧ ξ ε sl sr r x ≤ ε := by
  obtain ⟨a1, a2⟩ := rd₁_mem hr x
  obtain ⟨b1, b2, b3⟩ := rd₂_mem hr x
  obtain ⟨c1, c2⟩ := rd_ge hr x
  have hS : 0 ≤ S := hl.trans hlS
  refine ⟨?_, ?_, fun h ↦ ?_, ?_, ?_⟩
  · rw [ξ₁, abs_mul, abs_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hε
    · nlinarith
    · nlinarith
  · rw [ξ₂, abs_neg, abs_of_nonneg (by positivity)]
    calc ε * (sl + sr) * rd₂ r x ≤ ε * (S + S) * (1 / r) := by gcongr
      _ = _ := by ring
  · rw [ξ₂, b3 h]
    ring
  · refine mul_le_mul_of_nonneg_left ?_ hε
    have h1 : sr * rd r x ≤ S * (pp x + r) := mul_le_mul hrS c2 ((pp_nonneg x).trans c1) hS
    have h2 : sl * (rd r x - x) ≤ S * (pp x + r - x) :=
      mul_le_mul hlS (by linarith) (by linarith [le_max_left x 0, show pp x = max x 0 from rfl]) hS
    have h3 : S * (pp x + r) + S * (pp x + r - x) ≤ S * (|x| + 2 * r) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hS
      rcases le_total 0 x with h | h
      · rw [pp_pos h, abs_of_nonneg h]
        linarith
      · rw [pp_neg h, abs_of_nonpos h]
        linarith
    linarith
  · have h1 : 0 ≤ sr * rd r x := mul_nonneg hr' ((pp_nonneg x).trans c1)
    have h2 : 0 ≤ sl * (rd r x - x) :=
      mul_nonneg hl (by linarith [le_max_left x 0, show pp x = max x 0 from rfl])
    calc ξ ε sl sr r x ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε
      _ = ε := mul_one ε

/-- Outside of the rounding the width is linear. -/
lemma linear (hr : 0 < r) : (∀ x ≤ -r, ξ ε sl sr r x = ε * (1 + sl * x)) ∧
    ∀ x, r ≤ x → ξ ε sl sr r x = ε * (1 - sr * x) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [ξ, (rd_left hr hx).1]
    ring
  · rw [ξ, (rd_right hr hx).1]
    ring

end Tent

end Confinement
