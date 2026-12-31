/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Frame

/-!
# The regions around a junction

[CM], Section 7.2, "Outside the cuts", inside of the ball around a junction. A triangle has the
corners `Q i` and the sides `L i • t i`, in positive order. Two lines start at each corner `Q i`:
the line `a i = 0`, which is almost orthogonal to the side which starts at `Q i`, and the line
`b (i + 2) = 0`, almost orthogonal to the side which ends there. The plane is the union of the
triangle, of the three corridors `0 ≤ a i`, `b i ≤ 0`, `ht i ≤ 0`, and of the three sectors
`a i ≤ 0`, `0 ≤ b (i + 2)` (`Fan.cover`). Different regions meet only at their common sides and
corners. The lines do not have to be exactly orthogonal; it suffices that the error is small,
depending on the angles of the triangle. This is robust, since only the signs of linear functions
are used.
-/

open Set
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Fan

/-! ### The angle at a corner

The numbers `p`, `r` are the coordinates of a vector in the frame of the side which starts at the
corner. In the frame of the side which ends there they are `κ p - σ r` and `σ p + κ r`. -/

section

variable {σ κ c ε p r n : ℝ}

lemma le_ones (h1 : σ ^ 2 + κ ^ 2 = 1) (hc : 0 < c)
    (hσ : c ≤ σ) : σ ≤ 1 ∧ -1 ≤ κ ∧ κ ≤ 1 ∧ c ^ 2 / 2 ≤ 1 - κ := by
  have h2 : σ ≤ 1 := by nlinarith [sq_nonneg κ]
  have h3 : -1 ≤ κ := by nlinarith [sq_nonneg σ]
  have h4 : κ ≤ 1 := by nlinarith [sq_nonneg σ]
  refine ⟨h2, h3, h4, ?_⟩
  have h5 : c ^ 2 ≤ σ ^ 2 := by gcongr
  nlinarith

/-- Both coordinates are small, so the vector vanishes. -/
lemma eq_zero_of (hc : 0 < c) (hεc : 12 * ε ≤ c ^ 2) (hn1 : n ≤ |p| + |r|) (hn : 0 ≤ n)
    (hp : c ^ 2 * |p| ≤ 4 * (ε * n)) (hr : c ^ 2 * |r| ≤ 4 * (ε * n)) : n = 0 := by
  have h2 : c ^ 2 * n ≤ 8 * (ε * n) := by nlinarith [mul_le_mul_of_nonneg_left hn1 (sq_nonneg c)]
  have h3 : 8 * (ε * n) ≤ c ^ 2 * n * (2 / 3) := by nlinarith
  have h4 : 0 < c ^ 2 := by positivity
  nlinarith

variable (h1 : σ ^ 2 + κ ^ 2 = 1) (hc : 0 < c) (hσ : c ≤ σ) (hε : 0 ≤ ε) (hεc : 12 * ε ≤ c ^ 2)
  (hn : 0 ≤ n) (hn1 : n ≤ |p| + |r|)

include h1 hc hσ hε hεc hn hn1

lemma corner_aux (hr : r ≤ 0) (h3 : -(σ * r) ≤ 2 * (ε * n))
    (h4 : |σ * p| ≤ |r| + 2 * (ε * n) ∨ |p| ≤ ε * n) : n = 0 := by
  obtain ⟨b1, b2, b3, -⟩ := le_ones h1 hc hσ
  have hc1 : c ≤ 1 := hσ.trans b1
  have he : 0 ≤ ε * n := by positivity
  have a1 : c * |r| ≤ 2 * (ε * n) := by
    rw [abs_of_nonpos hr]
    nlinarith
  have hcc : c ^ 2 ≤ c := by nlinarith
  have a2 : c ^ 2 * |r| ≤ 4 * (ε * n) := by nlinarith [abs_nonneg r]
  refine eq_zero_of hc hεc hn1 hn ?_ a2
  rcases h4 with h4 | h4
  · rw [abs_mul, abs_of_pos (hc.trans_le hσ)] at h4
    have a3 : c * |p| ≤ |r| + 2 * (ε * n) := (mul_le_mul_of_nonneg_right hσ (abs_nonneg p)).trans h4
    nlinarith
  · nlinarith [abs_nonneg p]

/-- Two adjacent corridors. -/
lemma corner₁ (g1 : -(ε * n) ≤ p) (g2 : r ≤ 0) (g3 : κ * p - σ * r ≤ ε * n)
    (g4 : σ * p + κ * r ≤ 0) : n = 0 := by
  obtain ⟨b1, b2, b3, -⟩ := le_ones h1 hc hσ
  have hs := hc.trans_le hσ
  have he : 0 ≤ ε * n := by positivity
  have a1 : -(σ * r) ≤ 2 * (ε * n) := by
    rcases le_total 0 p with hp | hp
    · -- then `κ ≥ 0` or `p = 0`
      have : 0 ≤ κ * p := by
        rcases le_total 0 κ with hk | hk
        · positivity
        · have h2 : σ * p ≤ 0 := by nlinarith
          have h3 : p ≤ 0 := nonpos_of_mul_nonpos_right h2 hs
          rw [le_antisymm h3 hp, mul_zero]
      linarith
    · nlinarith
  refine corner_aux h1 hc hσ hε hεc hn hn1 g2 a1 ?_
  rcases le_total 0 p with hp | hp
  · left
    rw [abs_of_nonneg (by positivity), abs_of_nonpos g2]
    nlinarith
  · right
    rw [abs_of_nonpos hp]
    linarith

/-- The triangle and the sector. -/
lemma corner₂ (g1 : p ≤ ε * n) (g2 : 0 ≤ r) (g3 : -(ε * n) ≤ κ * p - σ * r)
    (g4 : 0 ≤ σ * p + κ * r) : n = 0 := by
  obtain ⟨b1, b2, b3, -⟩ := le_ones h1 hc hσ
  have hs := hc.trans_le hσ
  have he : 0 ≤ ε * n := by positivity
  have hc1 : c ≤ 1 := hσ.trans b1
  have e1 : σ * (r + (σ * p + κ * r)) = (1 + κ) * (p - (κ * p - σ * r)) := by
    linear_combination p * h1
  have a1 : σ * (r + (σ * p + κ * r)) ≤ 4 * (ε * n) := by
    rw [e1]
    nlinarith
  have a2 : c * (r + (σ * p + κ * r)) ≤ 4 * (ε * n) :=
    (mul_le_mul_of_nonneg_right hσ (by linarith)).trans a1
  have hcc : c ^ 2 ≤ c := by nlinarith
  refine eq_zero_of hc hεc hn1 hn ?_ ?_
  · have a3 : c * |p| ≤ |σ * p| := by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_right hσ (abs_nonneg p)
    have a4 : |σ * p| ≤ r + (σ * p + κ * r) := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    calc c ^ 2 * |p| = c * (c * |p|) := by ring
      _ ≤ c * (r + (σ * p + κ * r)) := by gcongr; exact a3.trans a4
      _ ≤ _ := a2
  · rw [abs_of_nonneg g2]
    calc c ^ 2 * r ≤ c * (r + (σ * p + κ * r)) := by nlinarith
      _ ≤ _ := a2

/-- Beyond one corridor and outside of the triangle. -/
lemma corner₃ (g1 : p ≤ ε * n) (g2 : r ≤ 0) (g3 : κ * p - σ * r ≤ ε * n)
    (g4 : 0 ≤ σ * p + κ * r) : n = 0 := by
  obtain ⟨b1, b2, b3, -⟩ := le_ones h1 hc hσ
  have hs := hc.trans_le hσ
  have he : 0 ≤ ε * n := by positivity
  have a1 : -(σ * r) ≤ 2 * (ε * n) := by
    rcases le_total 0 κ with hk | hk
    · have h2 : 0 ≤ σ * p := by nlinarith
      have h3 : 0 ≤ p := nonneg_of_mul_nonneg_right h2 hs
      nlinarith
    · nlinarith
  refine corner_aux h1 hc hσ hε hεc hn hn1 g2 a1 (.inl ?_)
  rw [abs_of_nonpos g2]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end

/-! ### The same for vectors -/

section

variable {t t' m m' v : ℝ²} {c ε : ℝ} (ht : ‖t‖ = 1) (ht' : ‖t'‖ = 1) (hc : 0 < c)
  (hσ : c ≤ ⟪J t', t⟫) (hε : 0 ≤ ε) (hεc : 12 * ε ≤ c ^ 2) (hm : ‖m - t‖ ≤ ε) (hm' : ‖m' - t'‖ ≤ ε)

lemma sq_of_norm (ht : ‖t‖ = 1) : t 0 ^ 2 + t 1 ^ 2 = 1 := by
  have := real_inner_self_eq_norm_sq t
  rw [inner_two, ht] at this
  linarith

lemma near_inner (hm : ‖m - t‖ ≤ ε) (v : ℝ²) : |⟪m, v⟫ - ⟪t, v⟫| ≤ ε * ‖v‖ := by
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (by gcongr)

omit m m' ε in
/-- The coordinates in the two frames. -/
lemma coords (ht : ‖t‖ = 1) (ht' : ‖t'‖ = 1)
    (v : ℝ²) : ⟪J t', t⟫ ^ 2 + ⟪t', t⟫ ^ 2 = 1 ∧ ⟪t', v⟫ = ⟪t', t⟫ * ⟪t, v⟫ - ⟪J t', t⟫ * ⟪J t, v⟫ ∧
    ⟪J t', v⟫ = ⟪J t', t⟫ * ⟪t, v⟫ + ⟪t', t⟫ * ⟪J t, v⟫ ∧ ‖v‖ ≤ |⟪t, v⟫| + |⟪J t, v⟫| := by
  have a1 := sq_of_norm ht
  have a2 := sq_of_norm ht'
  have e : ∀ w : ℝ², J w 0 = -w 1 ∧ J w 1 = w 0 := fun w ↦ ⟨rfl, rfl⟩
  simp only [inner_two, e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (t 0 ^ 2 + t 1 ^ 2) * a2 + a1
  · linear_combination -(t' 0 * v 0 + t' 1 * v 1) * a1
  · linear_combination -(-t' 1 * v 0 + t' 0 * v 1) * a1
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [← real_inner_self_eq_norm_sq, inner_two]
    have h2 :
        v 0 * v 0 + v 1 * v 1 = |t 0 * v 0 + t 1 * v 1| ^ 2 + |-t 1 * v 0 + t 0 * v 1| ^ 2 := by
      rw [sq_abs, sq_abs]
      linear_combination -(v 0 ^ 2 + v 1 ^ 2) * a1
    rw [h2]
    nlinarith [mul_nonneg (abs_nonneg (t 0 * v 0 + t 1 * v 1))
      (abs_nonneg (-t 1 * v 0 + t 0 * v 1))]

include ht ht' hc hσ hε hεc hm hm'

/-- Two adjacent corridors meet only at the corner. -/
lemma vec₁ (g1 : 0 ≤ ⟪m, v⟫) (g2 : ⟪J t, v⟫ ≤ 0) (g3 : ⟪m', v⟫ ≤ 0)
    (g4 : ⟪J t', v⟫ ≤ 0) : v = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := coords ht ht' v
  have b1 := abs_le.1 (near_inner hm v)
  have b2 := abs_le.1 (near_inner hm' v)
  rw [a3] at g4
  rw [a2] at b2
  exact norm_eq_zero.1
    (corner₁ a1 hc hσ hε hεc (norm_nonneg v) a4 (by linarith) g2 (by linarith) g4)

/-- The triangle and the sector meet only at the corner. -/
lemma vec₂ (g1 : ⟪m, v⟫ ≤ 0) (g2 : 0 ≤ ⟪m', v⟫) (g3 : 0 ≤ ⟪J t, v⟫)
    (g4 : 0 ≤ ⟪J t', v⟫) : v = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := coords ht ht' v
  have b1 := abs_le.1 (near_inner hm v)
  have b2 := abs_le.1 (near_inner hm' v)
  rw [a3] at g4
  rw [a2] at b2
  exact norm_eq_zero.1
    (corner₂ a1 hc hσ hε hεc (norm_nonneg v) a4 (by linarith) g3 (by linarith) g4)

lemma vec₃ (g1 : ⟪m, v⟫ ≤ 0) (g2 : ⟪J t, v⟫ ≤ 0) (g3 : ⟪m', v⟫ ≤ 0)
    (g4 : 0 ≤ ⟪J t', v⟫) : v = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := coords ht ht' v
  have b1 := abs_le.1 (near_inner hm v)
  have b2 := abs_le.1 (near_inner hm' v)
  rw [a3] at g4
  rw [a2] at b2
  exact norm_eq_zero.1
    (corner₃ a1 hc hσ hε hεc (norm_nonneg v) a4 (by linarith) g2 (by linarith) g4)

/-- The mirror image of `vec₃`. -/
lemma vec₄ (g1 : 0 ≤ ⟪m', v⟫) (g2 : ⟪J t', v⟫ ≤ 0) (g3 : 0 ≤ ⟪m, v⟫)
    (g4 : 0 ≤ ⟪J t, v⟫) : v = 0 := by
  obtain ⟨a1, a2, a3, -⟩ := coords ht ht' v
  obtain ⟨-, -, -, a4⟩ := coords ht ht' v |> fun _ ↦ coords ht' ht v
  have b1 := abs_le.1 (near_inner hm v)
  have b2 := abs_le.1 (near_inner hm' v)
  have e1 : ⟪t', t⟫ * -⟪t', v⟫ - ⟪J t', t⟫ * ⟪J t', v⟫ = -⟪t, v⟫ := by
    rw [a2, a3]
    linear_combination -⟪t, v⟫ * a1
  have e2 : ⟪J t', t⟫ * -⟪t', v⟫ + ⟪t', t⟫ * ⟪J t', v⟫ = ⟪J t, v⟫ := by
    rw [a2, a3]
    linear_combination ⟪J t, v⟫ * a1
  rw [← abs_neg] at a4
  exact norm_eq_zero.1 (corner₃ a1 hc hσ hε hεc (norm_nonneg v) a4 (by linarith) g2
    (by rw [e1]; linarith) (by rwa [e2]))

end

/-! ### A corridor and the opposite sector -/

section

variable {σ₀ κ₀ σ₁ κ₁ σ₂ κ₂ L₀ L₁ L₂ c ε p r n : ℝ}

lemma far_sizes (hc : 0 < c) (s0 : c ≤ σ₀) (s1 : c ≤ σ₁) (s2 : c ≤ σ₂) (b0 : σ₀ ≤ 1)
    (b2 : σ₂ ≤ 1) (l0 : 0 < L₀) (l1 : 0 < L₁) (l2 : 0 < L₂) (e2 : L₀ * σ₀ = L₁ * σ₂)
    (e3 : L₁ * σ₁ = L₂ * σ₀) : c ^ 2 * L₁ ≤ min L₀ L₂ ∧ c ^ 2 * L₀ ≤ min L₀ L₂ := by
  have hc1 : c ≤ 1 := s0.trans b0
  have h1 : ∀ {L s : ℝ}, 0 < L → c ≤ s → c * L ≤ L * s := fun {L s} hL hs ↦ by
    rw [mul_comm]
    gcongr
  have h2 : ∀ {L s : ℝ}, 0 < L → s ≤ 1 → L * s ≤ L :=
    fun {L s} hL hs ↦ mul_le_of_le_one_right hL.le hs
  have f1 : c * L₁ ≤ L₀ := (h1 l1 s2).trans (e2.symm.le.trans (h2 l0 b0))
  have f2 : c * L₁ ≤ L₂ := (h1 l1 s1).trans (e3.le.trans (h2 l2 b0))
  have f3 : c * L₀ ≤ L₁ := (h1 l0 s0).trans (e2.le.trans (h2 l1 b2))
  have h3 : ∀ {L L' : ℝ}, 0 < L → c * L ≤ L' → c ^ 2 * L ≤ L' := fun {L L'} hL h ↦ by
    refine le_trans ?_ h
    gcongr
    exact pow_le_of_le_one hc.le hc1 two_ne_zero
  have h4 : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1
  refine ⟨le_min (h3 l1 f1) (h3 l1 f2), le_min (mul_le_of_le_one_left l0.le h4) ?_⟩
  calc c ^ 2 * L₀ = c * (c * L₀) := by ring
    _ ≤ c * L₁ := by gcongr
    _ ≤ _ := f2

/-- An affine function on the side, close to the side. -/
lemma far_side {k q' E M : ℝ} (hk : |k| ≤ 2) (l1 : 0 < L₁) {A B : ℝ}
    (hA : M ≤ A) (hB : M ≤ B) (hAB : A + L₁ * k = B) (hE : 0 ≤ E) (hp : -E ≤ q')
    (hp1 : q' - L₁ ≤ E) : M - 2 * E ≤ k * q' + A := by
  obtain ⟨q, q0, q1, hq⟩ : ∃ q, 0 ≤ q ∧ q ≤ L₁ ∧ |q' - q| ≤ E := by
    rcases le_total q' 0 with h | h
    · refine ⟨0, le_rfl, l1.le, ?_⟩
      rw [sub_zero, abs_of_nonpos h]
      linarith
    · rcases le_total q' L₁ with h' | h'
      · exact ⟨q', h, h', by rwa [sub_self, abs_zero]⟩
      · exact ⟨L₁, l1.le, le_rfl, by rwa [abs_of_nonneg (by linarith)]⟩
  have a4 : M ≤ k * q + A := by
    refine le_of_mul_le_mul_left ?_ l1
    have a3 : L₁ * (k * q + A) = (L₁ - q) * A + q * B := by linear_combination q * hAB
    rw [a3]
    linarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.2 q1), mul_le_mul_of_nonneg_left hB q0]
  have a5 : |k * (q' - q)| ≤ 2 * E := by
    rw [abs_mul]
    exact mul_le_mul hk hq (abs_nonneg _) (by norm_num)
  linarith [(abs_le.1 a5).1]

lemma far_err {M : ℝ} (hc : 0 < c) (hεc : 100 * ε ≤ c ^ 4) (hε : 0 ≤ ε) (m0 : 0 < M)
    (k1 : c ^ 2 * L₁ ≤ M) (k0 : c ^ 2 * L₀ ≤ M) : 2 * (ε * (L₀ + 5 * L₁)) < c ^ 2 / 2 * M := by
  have h3 : 0 < c ^ 2 := by positivity
  have g3 : c ^ 2 * (ε * (L₀ + 5 * L₁)) ≤ ε * (6 * M) := by
    calc _ = ε * (c ^ 2 * L₀ + 5 * (c ^ 2 * L₁)) := by ring
      _ ≤ _ := by gcongr; linarith
  have g4 : 100 * ε * M ≤ c ^ 4 * M := by gcongr
  have g5 : 0 < c ^ 4 * M := by positivity
  refine lt_of_mul_lt_mul_left ?_ h3.le
  have e : c ^ 2 * (c ^ 2 / 2 * M) = c ^ 4 * M / 2 := by ring
  rw [e]
  linarith

/-- The function `a i - b (i + 2)` is positive in the corridor `i + 1`. -/
lemma far (h0 : σ₀ ^ 2 + κ₀ ^ 2 = 1) (h1 : σ₁ ^ 2 + κ₁ ^ 2 = 1) (h2 : σ₂ ^ 2 + κ₂ ^ 2 = 1)
    (hc : 0 < c) (s0 : c ≤ σ₀) (s1 : c ≤ σ₁) (s2 : c ≤ σ₂) (hε : 0 ≤ ε) (hεc : 100 * ε ≤ c ^ 4)
    (l0 : 0 < L₀) (l1 : 0 < L₁) (l2 : 0 < L₂) (e1 : L₀ * (1 - κ₀) + L₁ * (κ₁ - κ₂) = L₂ * (1 - κ₀))
    (e2 : L₀ * σ₀ = L₁ * σ₂) (e3 : L₁ * σ₁ = L₂ * σ₀) (hn : 0 ≤ n) (hn1 : n ≤ |p| + |r|)
    (hr : r ≤ 0) (hp : -(ε * n) ≤ p) (hp1 : p - L₁ ≤ ε * (n + L₁)) :
    0 < (κ₁ * p - σ₁ * r + L₀ - ε * (n + L₀)) - (κ₂ * p + σ₂ * r + κ₀ * L₀ + ε * (n + L₀)) := by
  obtain ⟨b1, b2, b3, b4⟩ := le_ones h0 hc s0
  obtain ⟨-, c2, c3, -⟩ := le_ones h1 hc s1
  obtain ⟨d1, d2, d3, -⟩ := le_ones h2 hc s2
  have hc1 : c ≤ 1 := s0.trans b1
  have hc4 : c ^ 4 ≤ c := pow_le_of_le_one hc.le hc1 (by norm_num)
  have hε4 : ε ≤ 1 / 100 := by linarith
  obtain ⟨k1, k0⟩ := far_sizes hc s0 s1 s2 b1 d1 l0 l1 l2 e2 e3
  obtain ⟨M, hM⟩ : ∃ M, M = min L₀ L₂ := ⟨_, rfl⟩
  have m0 : 0 < M := hM ▸ lt_min l0 l2
  have m1 : M ≤ L₀ := hM ▸ min_le_left _ _
  have m2 : M ≤ L₂ := hM ▸ min_le_right _ _
  rw [← hM] at k1 k0
  have hk : 0 ≤ 1 - κ₀ := by linarith
  have hεn : ε * n ≤ 1 / 100 * n := by gcongr
  have hεL : ε * L₁ ≤ 1 / 100 * L₁ := by gcongr
  have hεn0 : 0 ≤ ε * n := by positivity
  have hεL0 : 0 ≤ ε * L₁ := by positivity
  have hE : ε * (n + L₁) = ε * n + ε * L₁ := by ring
  have hE0 : ε * (n + L₀) = ε * n + ε * L₀ := by ring
  have hpn : |p| ≤ L₁ + ε * (n + L₁) := abs_le.2 ⟨by linarith, by linarith⟩
  have hn2 : n ≤ 2 * L₁ + 2 * |r| := by linarith [abs_nonneg r]
  have g1 := far_side (q' := p) (E := ε * (n + L₁))
      (abs_le.2 ⟨by linarith, by linarith⟩ : |κ₁ - κ₂| ≤ 2) l1 (mul_le_mul_of_nonneg_left m1 hk)
      (mul_le_mul_of_nonneg_left m2 hk) (by linear_combination e1) (by linarith) (by linarith) hp1
  have g2 : c ^ 2 / 2 * M ≤ (1 - κ₀) * M := by gcongr
  have g5 := far_err hc hεc hε m0 k1 k0
  have g6 : 8 * ε * |r| ≤ (σ₁ + σ₂) * |r| := by
    gcongr
    linarith
  have g7 : ε * n ≤ ε * (2 * L₁ + 2 * |r|) := by gcongr
  have hrr : |r| = -r := abs_of_nonpos hr
  rw [hrr] at g6 g7
  linarith

end

end Fan

/-! ### The regions -/

/-- **The lines around a triangle.** The triangle has the corners `Q i` and the sides `L i • t i`.
-/
structure Fan (c ε : ℝ) (Q t na nb : Fin 3 → ℝ²) (L : Fin 3 → ℝ) : Prop where
  c_pos : 0 < c
  ε_nonneg : 0 ≤ ε
  ε_le : 100 * ε ≤ c ^ 4
  L_pos : ∀ i, 0 < L i
  corner : ∀ i, Q (i + 1) = Q i + L i • t i
  unit : ∀ i, ‖t i‖ = 1
  angle : ∀ i, c ≤ ⟪J (t i), t (i + 1)⟫
  near_a : ∀ i, ‖na i - t i‖ ≤ ε
  near_b : ∀ i, ‖nb i - t i‖ ≤ ε

namespace Fan

variable {c ε : ℝ} {Q t na nb : Fin 3 → ℝ²} {L : Fin 3 → ℝ}

/-- The line which starts at the first corner of a side. -/
noncomputable def a (Q na : Fin 3 → ℝ²) (i : Fin 3) (x : ℝ²) : ℝ := ⟪na i, x - Q i⟫

/-- The line which starts at the second corner of a side. -/
noncomputable def b (Q nb : Fin 3 → ℝ²) (i : Fin 3) (x : ℝ²) : ℝ := ⟪nb i, x - Q (i + 1)⟫

/-- The distance to the side, positive in the triangle. -/
noncomputable def ht (Q t : Fin 3 → ℝ²) (i : Fin 3) (x : ℝ²) : ℝ := ⟪J (t i), x - Q i⟫

lemma ht_next (S : Fan c ε Q t na nb L) (i : Fin 3)
    (x : ℝ²) : ht Q t i x = ⟪J (t i), x - Q (i + 1)⟫ := by
  have e : ∀ w : ℝ², J w 0 = -w 1 ∧ J w 1 = w 0 := fun w ↦ ⟨rfl, rfl⟩
  rw [ht, S.corner]
  simp only [inner_two, e, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma ε_le' (S : Fan c ε Q t na nb L) : 12 * ε ≤ c ^ 2 := by
  have h1 : c ≤ 1 := by
    exact (S.angle 0).trans (le_ones (coords (S.unit 1) (S.unit 0) 0).1 S.c_pos (S.angle 0)).1
  have hc := S.c_pos
  have h2 : c ^ 4 ≤ c ^ 2 := pow_le_pow_of_le_one hc.le h1 (by norm_num)
  linarith [S.ε_le, S.ε_nonneg]

variable (S : Fan c ε Q t na nb L) {i j : Fin 3} {x : ℝ²}

include S

/-- **Adjacent corridors** meet only at the common corner. -/
theorem corridors (hj : j + 1 = i) (h1 : 0 ≤ a Q na i x) (h2 : ht Q t i x ≤ 0) (h3 : b Q nb j x ≤ 0)
    (h4 : ht Q t j x ≤ 0) : x = Q i := by
  subst hj
  rw [ht_next S] at h4
  exact sub_eq_zero.1 (vec₁ (S.unit _) (S.unit j) S.c_pos (S.angle j) S.ε_nonneg S.ε_le'
    (S.near_a _) (S.near_b j) h1 h2 h3 h4)

/-- **The triangle and a sector** meet only at the corner. -/
theorem triangle_sector (hj : j + 1 = i) (h1 : a Q na i x ≤ 0) (h2 : 0 ≤ b Q nb j x)
    (h3 : ∀ i, 0 ≤ ht Q t i x) : x = Q i := by
  subst hj
  have h4 := h3 j
  rw [ht_next S] at h4
  exact sub_eq_zero.1 (vec₂ (S.unit _) (S.unit j) S.c_pos (S.angle j) S.ε_nonneg S.ε_le'
    (S.near_a _) (S.near_b j) h1 h2 (h3 _) h4)

lemma down (hj : j + 1 = i) (h1 : a Q na i x < 0) (h2 : ht Q t i x ≤ 0)
    (h3 : b Q nb j x ≤ 0) : ht Q t j x ≤ 0 := by
  subst hj
  by_contra! h4
  rw [ht_next S] at h4
  have := vec₃ (S.unit _) (S.unit j) S.c_pos (S.angle j) S.ε_nonneg S.ε_le' (S.near_a _)
      (S.near_b j) h1.le h2 h3 h4.le
  rw [a, this, inner_zero_right] at h1
  exact h1.false

lemma up (hj : j + 1 = i) (h1 : 0 < b Q nb j x) (h2 : ht Q t j x ≤ 0)
    (h3 : 0 ≤ a Q na i x) : ht Q t i x ≤ 0 := by
  subst hj
  by_contra! h4
  rw [ht_next S] at h2
  have := vec₄ (S.unit _) (S.unit j) S.c_pos (S.angle j) S.ε_nonneg S.ε_le' (S.near_a _)
      (S.near_b j) h1.le h2 h3 h4.le
  rw [b, this, inner_zero_right] at h1
  exact h1.false

/-- A point cannot be on the outer side of all three sides. -/
lemma not_all (h : ∀ i, ht Q t i x ≤ 0) : False := by
  have e : ∀ w : ℝ², J w 0 = -w 1 ∧ J w 1 = w 0 := fun w ↦ ⟨rfl, rfl⟩
  have a0 := S.corner 0
  have a1 := S.corner 1
  have a2 := S.corner 2
  have l := S.L_pos
  have h0 := mul_nonpos_of_nonneg_of_nonpos (l 0).le (h 0)
  have h1 := mul_nonpos_of_nonneg_of_nonpos (l 1).le (h 1)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (l 2).le (h 2)
  have hs := mul_pos (mul_pos (l 0) (l 1)) (S.c_pos.trans_le (S.angle 0))
  have b0 : ∀ k : Fin 2, Q 1 k = Q 0 k + L 0 * t 0 k := fun k ↦ congrArg (· k) a0
  have b1 : ∀ k : Fin 2, Q 2 k = Q 1 k + L 1 * t 1 k := fun k ↦ congrArg (· k) a1
  have b2 : ∀ k : Fin 2, Q 0 k = Q 2 k + L 2 * t 2 k := fun k ↦ congrArg (· k) a2
  simp only [ht, inner_two, e, PiLp.sub_apply] at h0 h1 h2
  change 0 < L 0 * L 1 * ⟪J (t 0), t 1⟫ at hs
  rw [inner_two, (e _).1, (e _).2] at hs
  have e0 : L 2 * t 2 0 = -(L 0 * t 0 0 + L 1 * t 1 0) := by linarith [b0 0, b1 0, b2 0]
  have e1 : L 2 * t 2 1 = -(L 0 * t 0 1 + L 1 * t 1 1) := by linarith [b0 1, b1 1, b2 1]
  have key : L 0 * (-t 0 1 * (x 0 - Q 0 0) + t 0 0 * (x 1 - Q 0 1)) +
      L 1 * (-t 1 1 * (x 0 - Q 1 0) + t 1 0 * (x 1 - Q 1 1)) + L 2 * (-t 2 1 * (x 0 - Q 2 0) +
      t 2 0 * (x 1 - Q 2 1)) = L 0 * L 1 * (-t 0 1 * t 1 0 + t 0 0 * t 1 1) := by
    rw [b1 0, b1 1, b0 0, b0 1]
    linear_combination (-(x 0 - (Q 0 0 + L 0 * t 0 0 + L 1 * t 1 0))) * e1 +
      (x 1 - (Q 0 1 + L 0 * t 0 1 + L 1 * t 1 1)) * e0
  linarith

/-- The triangle is close to a point if the corners are. -/
lemma triangle_near (h : ∀ i, 0 ≤ ht Q t i x) {z : ℝ²} {r : ℝ}
    (hr : ∀ i, ‖Q i - z‖ ≤ r) : ‖x - z‖ ≤ r := by
  have e : ∀ w : ℝ², J w 0 = -w 1 ∧ J w 1 = w 0 := fun w ↦ ⟨rfl, rfl⟩
  have l := S.L_pos
  have hs := mul_pos (mul_pos (l 0) (l 1)) (S.c_pos.trans_le (S.angle 0))
  have b0 : ∀ k : Fin 2, Q 1 k = Q 0 k + L 0 * t 0 k := fun k ↦ congrArg (· k) (S.corner 0)
  have b1 : ∀ k : Fin 2, Q 2 k = Q 1 k + L 1 * t 1 k := fun k ↦ congrArg (· k) (S.corner 1)
  have b2 : ∀ k : Fin 2, Q 0 k = Q 2 k + L 2 * t 2 k := fun k ↦ congrArg (· k) (S.corner 2)
  have e0 : L 2 * t 2 0 = -(L 0 * t 0 0 + L 1 * t 1 0) := by linarith [b0 0, b1 0, b2 0]
  have e1 : L 2 * t 2 1 = -(L 0 * t 0 1 + L 1 * t 1 1) := by linarith [b0 1, b1 1, b2 1]
  have h0 := mul_nonneg (l 0).le (h 0)
  have h1 := mul_nonneg (l 1).le (h 1)
  have h2 := mul_nonneg (l 2).le (h 2)
  obtain ⟨u, hu⟩ : ∃ u, u = L 0 * ht Q t 0 x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = L 1 * ht Q t 1 x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = L 2 * ht Q t 2 x := ⟨_, rfl⟩
  rw [← hu] at h0
  rw [← hv] at h1
  rw [← hw] at h2
  simp only [ht, inner_two, e, PiLp.sub_apply] at hu hv hw
  change 0 < L 0 * L 1 * ⟪J (t 0), t 1⟫ at hs
  rw [inner_two, (e _).1, (e _).2] at hs
  have key : u + v + w = L 0 * L 1 * (-t 0 1 * t 1 0 + t 0 0 * t 1 1) := by
    rw [hu, hv, hw, b1 0, b1 1, b0 0, b0 1]
    linear_combination (-(x 0 - (Q 0 0 + L 0 * t 0 0 + L 1 * t 1 0))) * e1 +
      (x 1 - (Q 0 1 + L 0 * t 0 1 + L 1 * t 1 1)) * e0
  have hp : 0 < u + v + w := by rw [key]; exact hs
  have hb : (u + v + w) • (x - z) = u • (Q 2 - z) + v • (Q 0 - z) + w • (Q 1 - z) := by
    ext k
    have hw' : w = -(-(L 0 * t 0 1 + L 1 * t 1 1)) * (x 0 - Q 2 0) +
        -(L 0 * t 0 0 + L 1 * t 1 0) * (x 1 - Q 2 1) := by
      rw [hw, ← e0, ← e1]
      ring
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hu, hv, hw', b1 0, b1 1, b0 0, b0 1]
    fin_cases k
    · change _ * (x 0 - z 0) = _ * (Q 2 0 - z 0) + _ * (Q 0 0 - z 0) + _ * (Q 1 0 - z 0)
      rw [b1 0, b0 0]
      ring
    · change _ * (x 1 - z 1) = _ * (Q 2 1 - z 1) + _ * (Q 0 1 - z 1) + _ * (Q 1 1 - z 1)
      rw [b1 1, b0 1]
      ring
  have hn : (u + v + w) * ‖x - z‖ ≤ (u + v + w) * r := by
    rw [← Real.norm_of_nonneg hp.le, ← norm_smul, hb, Real.norm_of_nonneg hp.le]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1,
      Real.norm_of_nonneg h2]
    have := mul_le_mul_of_nonneg_left (hr 2) h0
    have := mul_le_mul_of_nonneg_left (hr 0) h1
    have := mul_le_mul_of_nonneg_left (hr 1) h2
    linarith
  exact le_of_mul_le_mul_left hn hp

/-- **The regions cover the plane.** -/
theorem cover (x : ℝ²) : (∀ i, 0 ≤ ht Q t i x) ∨ (∃ i, 0 ≤ a Q na i x ∧
    b Q nb i x ≤ 0 ∧ ht Q t i x ≤ 0) ∨ ∃ i, a Q na (i + 1) x ≤ 0 ∧ 0 ≤ b Q nb i x := by
  by_contra! hne
  obtain ⟨⟨i, hi⟩, h2, h3⟩ := hne
  -- go around the triangle in one of the two directions
  have hd : ∀ i, ht Q t (i + 1) x ≤ 0 → a Q na (i + 1) x < 0 → ht Q t i x ≤ 0 ∧ a Q na i x < 0 :=
    fun i g1 g2 ↦ by
    have g3 := h3 i g2.le
    have g4 := down S rfl g2 g1 g3.le
    refine ⟨g4, ?_⟩
    by_contra! g5
    exact (h2 i g5 g3.le).not_ge g4
  have hu : ∀ i, ht Q t i x ≤ 0 → 0 < b Q nb i x → ht Q t (i + 1) x ≤ 0 ∧ 0 < b Q nb (i + 1) x :=
    fun i g1 g2 ↦ by
    have g3 : 0 < a Q na (i + 1) x := by
      by_contra! g3
      exact (h3 i g3).not_gt g2
    have g4 := up S rfl g2 g1 g3.le
    refine ⟨g4, ?_⟩
    by_contra! g5
    exact (h2 _ g3.le g5).not_ge g4
  have hall : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by decide
  have hthree : ∀ i : Fin 3, i + 1 + 1 + 1 = i := by decide
  refine not_all S (x := x) fun j ↦ ?_
  by_cases ha : a Q na i x < 0
  · have k0 := hd (i + 1 + 1) (by rw [hthree]; exact hi.le) (by rwa [hthree])
    have k1 := hd _ k0.1 k0.2
    rcases hall i j with rfl | rfl | rfl
    exacts [hi.le, k1.1, k0.1]
  · have hb : 0 < b Q nb i x := by
      by_contra! hb
      exact (h2 i (not_lt.1 ha) hb).not_ge hi.le
    have k0 := hu i hi.le hb
    have k1 := hu _ k0.1 k0.2
    rcases hall i j with rfl | rfl | rfl
    exacts [hi.le, k0.1, k1.1]

/-- **A corridor and the opposite sector** are disjoint. -/
theorem corridor_sector (hj : j + 1 = i) (h1 : a Q na i x ≤ 0)
    (h2 : 0 ≤ b Q nb j x) (h3 : 0 ≤ a Q na (i + 1) x) (h4 : b Q nb (i + 1) x ≤ 0)
    (h5 : ht Q t (i + 1) x ≤ 0) : False := by
  have hthree : ∀ i : Fin 3, i + 1 + 1 + 1 = i := by decide
  have hji : j = i + 1 + 1 := by
    subst hj
    exact (hthree j).symm
  have hQ : Q i = Q (i + 1 + 1) + L (i + 1 + 1) • t (i + 1 + 1) := by
    rw [← S.corner, hthree]
  have q0 := S.corner i
  have q1 := S.corner (i + 1)
  have u0 := S.unit i
  have u1 := S.unit (i + 1)
  have u2 := S.unit (i + 1 + 1)
  have s1 := S.angle i
  have s2 := S.angle (i + 1)
  have s0 := S.angle (i + 1 + 1)
  rw [hthree] at s0
  subst hji
  rw [b, hthree] at h2
  rw [b] at h4
  rw [a] at h1 h3
  rw [ht] at h5
  have na0 := S.near_a i
  have na1 := S.near_a (i + 1)
  have nb1 := S.near_b (i + 1)
  have nb2 := S.near_b (i + 1 + 1)
  have l0 := S.L_pos i
  have l1 := S.L_pos (i + 1)
  have l2 := S.L_pos (i + 1 + 1)
  generalize t (i + 1 + 1) = t₂ at *
  generalize nb (i + 1 + 1) = m₂ at *
  generalize L (i + 1 + 1) = L₂ at *
  generalize t (i + 1) = t₁ at *
  generalize na (i + 1) = n₁ at *
  generalize nb (i + 1) = m₁ at *
  generalize L (i + 1) = L₁ at *
  generalize Q (i + 1 + 1) = Q₂ at *
  generalize Q (i + 1) = Q₁ at *
  generalize t i = t₀ at *
  generalize na i = n₀ at *
  generalize L i = L₀ at *
  generalize Q i = Q₀ at *
  obtain ⟨w, hw⟩ : ∃ w, w = x - Q₁ := ⟨_, rfl⟩
  have e0 : x - Q₀ = w + L₀ • t₀ := by rw [hw, q0]; abel
  have e2 : x - Q₂ = w - L₁ • t₁ := by rw [hw, q1]; abel
  rw [← hw] at h3 h5
  rw [e0] at h1 h2
  rw [e2] at h4
  -- the closed polygon
  have hcl : ∀ k : Fin 2, L₀ * t₀ k + L₁ * t₁ k + L₂ * t₂ k = 0 := fun k ↦ by
    have k0 : Q₁ k = Q₀ k + L₀ * t₀ k := congrArg (· k) q0
    have k1 : Q₂ k = Q₁ k + L₁ * t₁ k := congrArg (· k) q1
    have k2 : Q₀ k = Q₂ k + L₂ * t₂ k := congrArg (· k) hQ
    linarith
  obtain ⟨c1, c2, c3, c4⟩ := coords u1 u0 w
  obtain ⟨d1, -, -, -⟩ := coords u2 u1 w
  obtain ⟨f1, -, -, -⟩ := coords u0 u2 w
  have r0 := sq_of_norm u0
  have r1 := sq_of_norm u1
  have r2 := sq_of_norm u2
  have e : ∀ w : ℝ², J w 0 = -w 1 ∧ J w 1 = w 0 := fun w ↦ ⟨rfl, rfl⟩
  have hA := abs_le.1 (near_inner na0 (w + L₀ • t₀))
  have hB := abs_le.1 (near_inner nb2 (w + L₀ • t₀))
  have hC := abs_le.1 (near_inner na1 w)
  have hD := abs_le.1 (near_inner nb1 (w - L₁ • t₁))
  have hε := S.ε_nonneg
  have n0 : ε * ‖w + L₀ • t₀‖ ≤ ε * (‖w‖ + L₀) := by
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, u0, mul_one, Real.norm_of_nonneg l0.le]
  have n1 : ε * ‖w - L₁ • t₁‖ ≤ ε * (‖w‖ + L₁) := by
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, u1, mul_one, Real.norm_of_nonneg l1.le]
  have i0 : ⟪t₀, w + L₀ • t₀⟫ = ⟪t₀, w⟫ + L₀ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, u0]
    ring
  have i1 : ⟪t₁, w - L₁ • t₁⟫ = ⟪t₁, w⟫ - L₁ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, u1]
    ring
  have i2 : ⟪t₂, w + L₀ • t₀⟫ = ⟪t₁, t₂⟫ * ⟪t₁, w⟫ + ⟪J t₁, t₂⟫ * ⟪J t₁, w⟫ + ⟪t₂, t₀⟫ * L₀ := by
    simp only [inner_two, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(t₂ 0 * w 0 + t₂ 1 * w 1) * r1
  rw [i0, c2] at hA
  rw [i2] at hB
  rw [i1] at hD
  have := far (σ₀ := ⟪J t₂, t₀⟫) (κ₀ := ⟪t₂, t₀⟫) (σ₁ := ⟪J t₀, t₁⟫) (κ₁ := ⟪t₀, t₁⟫)
      (σ₂ := ⟪J t₁, t₂⟫) (κ₂ := ⟪t₁, t₂⟫) (L₀ := L₀) (L₁ := L₁) (L₂ := L₂)
      f1 c1 d1 S.c_pos s0 s1 s2 hε S.ε_le l0 l1 l2 (by
      simp only [inner_two]
      linear_combination (t₀ 0 - t₂ 0) * hcl 0 + (t₀ 1 - t₂ 1) * hcl 1 - L₀ * r0 + L₂ * r2)
    (by
      simp only [inner_two, e]
      linear_combination t₂ 0 * hcl 1 - t₂ 1 * hcl 0)
    (by
      simp only [inner_two, e]
      linear_combination t₀ 0 * hcl 1 - t₀ 1 * hcl 0)
    (norm_nonneg w) c4 h5 (by linarith [hC.2]) (by linarith [hD.1])
  linarith [hA.1, hB.2]

end Fan

end Confinement
