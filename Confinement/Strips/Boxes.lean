/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Bump

/-!
# The chords in the two reference boxes

[CM], proof of Proposition 6.1, "Reference boxes". The boxes are `(-1, 1) × (0, 3)`, at the end of a
tooth, and `(-1, 1) × (-3, 3)`, where the curvature of the crease changes sign. On the seams
`X = ±1` the data are `(e, (0, η³/3))` and `(e, (1/6, η³/3))`, on the end `η = 0` they are
`(f, (R₀, 0))`, and on the free sides `|η| = 3` they are given by the constant mode. The scalar on
the seams is `e = η |η| / 2` in both boxes.
-/

open Set

namespace Confinement.Box

/-- The quantity `Γ` for the points `(X, η)`, `(X', η')`, the scalars `g`, `g'` and the vectors
`(v, w)`, `(v', w')`. -/
def Gm (X η g v w X' η' g' v' w' : ℝ) : ℝ :=
  (X - X') * (v - v') + (η - η') * (w - w') - (g - g') ^ 2

/-- The profile of the crease. -/
noncomputable def eb (η : ℝ) : ℝ := η * |η| / 2

/-- The first component of the vector in the constant mode, [CM], (6.4). -/
noncomputable def Rm (X : ℝ) : ℝ := bR X / 4 + bF X / 2

lemma eb_neg (η : ℝ) : eb (-η) = -eb η := by
  rw [eb, eb, abs_neg]
  ring

lemma eb_pos {η : ℝ} (h : 0 ≤ η) : eb η = η ^ 2 / 2 := by
  rw [eb, abs_of_nonneg h]
  ring

lemma eb_deriv (η : ℝ) : HasDerivAt eb |η| η := by
  have h1 := pp_deriv 0 η
  have h2 := HasDerivAt.comp η (pp_deriv 0 (-η)) (hasDerivAt_neg η)
  have h3 := (h1.sub h2).const_mul (1 / 2)
  have e : ∀ x : ℝ, eb x = 1 / 2 * (pp x ^ 2 - pp (-x) ^ 2) := fun x ↦ by
    rcases le_total 0 x with h | h
    · rw [eb, abs_of_nonneg h, pp_pos h, pp_neg (by linarith)]
      ring
    · rw [eb, abs_of_nonpos h, pp_neg h, pp_pos (by linarith)]
      ring
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall e)
  rcases le_total 0 η with h | h
  · rw [abs_of_nonneg h, pp_pos h, pp_neg (by linarith)]
    norm_num
    ring
  · rw [abs_of_nonpos h, pp_neg h, pp_pos (by linarith)]
    norm_num
    ring

lemma bR_mono : Monotone bR :=
  monotone_of_deriv_nonneg (fun X ↦ (bR_deriv X).differentiableAt) fun X ↦ by
  rw [(bR_deriv X).deriv]
  positivity

lemma bF_mono : Monotone bF :=
  monotone_of_deriv_nonneg (fun X ↦ (bF_deriv X).differentiableAt) fun X ↦ by
  rw [(bF_deriv X).deriv]
  exact bf_nonneg X

lemma Rm_mono : Monotone Rm := fun X Y h ↦ by
  have h1 := bR_mono h
  have h2 := bF_mono h
  rw [Rm, Rm]
  linarith

lemma Rm_one : Rm 1 = 1 / 6 ∧ Rm (-1) = 0 := by
  obtain ⟨-, -, h1, h2, -, -, h3, h4⟩ := bump_one
  rw [Rm, Rm, h1, h2, h3, h4]
  norm_num

/-- **Two points on a seam.** -/
theorem seam {x y : ℝ} (h : x ≠ y) : (eb y - eb x) ^ 2 < (y - x) * (y ^ 3 / 3 - x ^ 3 / 3) := by
  wlog hxy : x < y generalizing x y
  · have := this h.symm (lt_of_le_of_ne (not_lt.1 hxy) h.symm)
    linarith
  refine chord_strict (R := fun t ↦ t ^ 3 / 3) hxy (fun t _ ↦ eb_deriv t) (fun t _ ↦ ?_) ?_
  · refine ((hasDerivAt_pow 3 t).div_const 3).congr_deriv ?_
    rw [sq_abs]
    norm_num
  · have key : ∀ x' y', x ≤ x' → x' < y' → y' ≤ y → (0 ≤ x' ∨ y' ≤ 0) →
        ∃ s ∈ Ioo x y, ∃ t ∈ Ioo x y, |s| ≠ |t| := by
      intro x' y' h1 h2 h3 h4
      refine ⟨(2 * x' + y') / 3, ⟨by linarith, by linarith⟩, (x' + 2 * y') / 3,
        ⟨by linarith, by linarith⟩, fun h ↦ ?_⟩
      rcases h4 with h4 | h4
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
        linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
        linarith
    rcases le_or_gt 0 x with h1 | h1
    · exact key x y le_rfl hxy le_rfl (.inl h1)
    rcases le_or_gt y 0 with h2 | h2
    · exact key x y le_rfl hxy le_rfl (.inr h2)
    · exact key 0 y h1.le h2 le_rfl (.inl le_rfl)

/-- The bump and the distance to a seam. The seams are `X₀ = -1` and `X₀ = 1`. -/
lemma to_seam {X X₀ : ℝ} (hX : X ∈ Icc (-1 : ℝ) 1) (h0 : X₀ = -1 ∨ X₀ = 1) (h : X ≠ X₀) :
    bf X ^ 2 < (X - X₀) * (bR X - bR X₀) ∧ 0 ≤ (X - X₀) * (bF X - bF X₀) := by
  obtain ⟨h1, -, -, -, h2, -⟩ := bump_one
  rcases h0 with rfl | rfl
  · have h3 := bump_chord le_rfl (lt_of_le_of_ne hX.1 h.symm) hX.2
    rw [h2, sub_zero] at h3
    exact ⟨h3, mul_nonneg (by linarith [hX.1]) (by linarith [bF_mono hX.1])⟩
  · have h3 := bump_chord hX.1 (lt_of_le_of_ne hX.2 h) le_rfl
    rw [h1, zero_sub, neg_sq] at h3
    exact ⟨by linarith,
      mul_nonneg_of_nonpos_of_nonpos (by linarith [hX.2]) (by linarith [bF_mono hX.2])⟩

/-- **Seam and seam**; the seams are the same or different. -/
theorem seam_seam {X₀ X₁ x y : ℝ} (h0 : X₀ = -1 ∨ X₀ = 1)
    (h1 : X₁ = -1 ∨ X₁ = 1) (h : X₀ ≠ X₁ ∨ x ≠ y) :
    0 < Gm X₀ x (eb x) (bR X₀) (x ^ 3 / 3) X₁ y (eb y) (bR X₁) (y ^ 3 / 3) := by
  obtain ⟨-, -, b1, -, -, -, b2, -⟩ := bump_one
  have h2 : 0 ≤ (x - y) * (x ^ 3 / 3 - y ^ 3 / 3) - (eb x - eb y) ^ 2 := by
    rcases eq_or_ne x y with e | e
    · rw [e]
      simp
    · linarith [seam e]
  rw [Gm]
  by_cases hX : X₀ = X₁
  · have := seam (h.resolve_left (not_not.2 hX))
    rw [hX, sub_self, zero_mul]
    linarith
  · have h3 : 0 < (X₀ - X₁) * (bR X₀ - bR X₁) := by
      rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
        first | exact absurd rfl hX | (rw [b1, b2]; norm_num)
    linarith

/-- **End and end.** -/
theorem end_end {X Y : ℝ} (hX : X ∈ Icc (-1 : ℝ) 1) (hY : Y ∈ Icc (-1 : ℝ) 1) (h : X ≠ Y) :
    0 < Gm X 0 (bf X) (bR X) 0 Y 0 (bf Y) (bR Y) 0 := by
  rw [Gm]
  rcases lt_or_gt_of_ne h with h | h
  · have := bump_chord hX.1 h hY.2
    linarith
  · have := bump_chord hY.1 h hX.2
    linarith

/-- **End and seam.** -/
theorem end_seam {X X₀ η : ℝ} (hX : X ∈ Icc (-1 : ℝ) 1) (h0 : X₀ = -1 ∨ X₀ = 1) (hη : 0 ≤ η)
    (h : X ≠ X₀ ∨ η ≠ 0) : 0 < Gm X 0 (bf X) (bR X) 0 X₀ η (eb η) (bR X₀) (η ^ 3 / 3) := by
  have hf := bf_nonneg X
  have e : Gm X 0 (bf X) (bR X) 0 X₀ η (eb η) (bR X₀) (η ^ 3 / 3) =
      (X - X₀) * (bR X - bR X₀) + η ^ 4 / 3 - (bf X - η ^ 2 / 2) ^ 2 := by
    rw [Gm, eb_pos hη]
    ring
  have h3 : 0 ≤ bf X * η ^ 2 := by positivity
  have h4 : (bf X - η ^ 2 / 2) ^ 2 = bf X ^ 2 + η ^ 4 / 4 - bf X * η ^ 2 := by ring
  have h5 : 0 ≤ η ^ 4 := by positivity
  rw [e, h4]
  by_cases hXX : X = X₀
  · have h6 : 0 < η ^ 4 := by
      have := h.resolve_left (not_not.2 hXX)
      positivity
    have h7 : bf X = 0 := bf_zero (by rcases h0 with h0 | h0 <;> simp [hXX, h0])
    rw [hXX, sub_self, zero_mul, ← hXX, h7]
    linarith
  · have := (to_seam hX h0 hXX).1
    linarith

/-- The scalar and the vector on the free side `η = 3`. -/
noncomputable def gf (X : ℝ) : ℝ := 9 / 2 + bf X / 2
noncomputable def wf (X : ℝ) : ℝ := 9 + 3 * bf X

/-- **Free side and seam.** -/
theorem free_seam {X X₀ η : ℝ} (hX : X ∈ Icc (-1 : ℝ) 1)
    (h0 : X₀ = -1 ∨ X₀ = 1) (hη : η ∈ Icc (-3 : ℝ) 3)
    (h : X ≠ X₀ ∨ η ≠ 3) : 0 < Gm X 3 (gf X) (Rm X) (wf X) X₀ η (eb η) (bR X₀) (η ^ 3 / 3) := by
  have hf := bf_nonneg X
  have hR : Rm X₀ = bR X₀ := by
    obtain ⟨-, -, b1, -, -, -, b2, -⟩ := bump_one
    rcases h0 with rfl | rfl
    · rw [Rm_one.2, b2]
    · rw [Rm_one.1, b1]
  have h1 : bf X ^ 2 / 4 ≤ (X - X₀) * (Rm X - Rm X₀) ∧
      (X ≠ X₀ → bf X ^ 2 / 4 < (X - X₀) * (Rm X - Rm X₀)) := by
    by_cases hXX : X = X₀
    · have h7 : bf X = 0 := bf_zero (by rcases h0 with h0 | h0 <;> simp [hXX, h0])
      refine ⟨?_, fun h ↦ absurd hXX h⟩
      rw [h7, hXX]
      simp
    · obtain ⟨h2, h3⟩ := to_seam hX h0 hXX
      have h4 : bf X ^ 2 / 4 < (X - X₀) * (Rm X - Rm X₀) := by
        rw [Rm, Rm]
        linarith
      exact ⟨h4.le, fun _ ↦ h4⟩
  have h2 : 0 ≤ 9 / 2 - 3 * η + eb η := by
    rcases le_total 0 η with h | h
    · rw [eb_pos h]
      nlinarith [sq_nonneg (3 - η)]
    · rw [eb, abs_of_nonpos h]
      nlinarith [hη.1]
  have h3 : 0 ≤ (3 - η) * (9 - η ^ 3 / 3) - (9 / 2 - eb η) ^ 2 ∧
      (η ≠ 3 → 0 < (3 - η) * (9 - η ^ 3 / 3) - (9 / 2 - eb η) ^ 2) := by
    have e3 : eb 3 = 9 / 2 := by
      rw [eb_pos (by norm_num)]
      norm_num
    by_cases hη3 : η = 3
    · refine ⟨?_, fun h ↦ absurd hη3 h⟩
      rw [hη3, e3]
      norm_num
    · have := seam hη3
      rw [e3] at this
      norm_num at this
      exact ⟨by linarith, fun _ ↦ by linarith⟩
  have e : Gm X 3 (gf X) (Rm X) (wf X) X₀ η (eb η) (bR X₀) (η ^ 3 / 3) =
      ((X - X₀) * (Rm X - Rm X₀) - bf X ^ 2 / 4) +
      ((3 - η) * (9 - η ^ 3 / 3) - (9 / 2 - eb η) ^ 2) + bf X * (9 / 2 - 3 * η + eb η) := by
    rw [Gm, hR, gf, wf]
    ring
  have h4 := mul_nonneg hf h2
  rw [e]
  rcases h with h | h
  · linarith [h1.2 h, h3.1]
  · linarith [h1.1, h3.2 h]

/-- **Free side and end.** -/
theorem free_end {X Y : ℝ} (hX : X ∈ Icc (-1 : ℝ) 1) (hY : Y ∈ Icc (-1 : ℝ) 1) :
    0 < Gm X 3 (gf X) (Rm X) (wf X) Y 0 (bf Y) (bR Y) 0 := by
  have hf := bf_nonneg X
  have hf' := bf_nonneg Y
  have hg := bf_le X
  have hg' := bf_le Y
  have h1 : Rm X ∈ Icc (0 : ℝ) (1 / 6) := ⟨Rm_one.2 ▸ Rm_mono hX.1, Rm_one.1 ▸ Rm_mono hX.2⟩
  obtain ⟨-, -, b1, -, -, -, b2, -⟩ := bump_one
  have h2 : bR Y ∈ Icc (0 : ℝ) (1 / 6) := ⟨b2 ▸ bR_mono hY.1, b1 ▸ bR_mono hY.2⟩
  have h3 : |(X - Y) * (Rm X - bR Y)| ≤ 2 * (1 / 6) := by
    rw [abs_mul]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (by norm_num) <;>
      linarith [hX.1, hX.2, hY.1, hY.2, h1.1, h1.2, h2.1, h2.2]
  have h4 := (abs_le.1 h3).1
  rw [Gm, gf, wf]
  nlinarith

/-- **Two points on the same free side.** -/
theorem free_free {X Y : ℝ} (hX : X ∈ Icc (-1 : ℝ) 1) (hY : Y ∈ Icc (-1 : ℝ) 1) (h : X ≠ Y) :
    0 < Gm X 3 (gf X) (Rm X) (wf X) Y 3 (gf Y) (Rm Y) (wf Y) := by
  wlog hXY : X < Y generalizing X Y
  · have := this hY hX h.symm (lt_of_le_of_ne (not_lt.1 hXY) h.symm)
    rw [Gm] at this ⊢
    linarith
  have h1 := bump_chord hX.1 hXY hY.2
  have h2 : 0 ≤ (Y - X) * (bF Y - bF X) := mul_nonneg (by linarith) (by linarith [bF_mono hXY.le])
  rw [Gm, gf, gf, Rm, Rm]
  linarith

/-- **Two points on different free sides**, in the second box. -/
theorem free_opp (X Y : ℝ) :
    0 < Gm X 3 (gf X) (Rm X) (wf X) Y (-3) (-gf Y) (Rm Y) (-wf Y) := by
  have hf := bf_nonneg X
  have hf' := bf_nonneg Y
  have hg := bf_le X
  have hg' := bf_le Y
  have h1 : 0 ≤ (X - Y) * (Rm X - Rm Y) := by
    rcases le_total X Y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [Rm_mono h])
    · exact mul_nonneg (by linarith) (by linarith [Rm_mono h])
  rw [Gm, gf, gf, wf, wf]
  nlinarith

/-- The reflection `η ↦ -η` in the second box. -/
lemma reflect (X η g v w X' η' g' v' w' : ℝ) :
    Gm X (-η) (-g) v (-w) X' (-η') (-g') v' (-w') = Gm X η g v w X' η' g' v' w' := by
  rw [Gm, Gm]
  ring

end Confinement.Box
