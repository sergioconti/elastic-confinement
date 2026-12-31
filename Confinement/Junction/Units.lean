/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# The units of the edges

[CM], Sections 6.1 and 6.4. For an edge with `2 n + 1` teeth and translation `u` we set
`l = (6 K u)^{1/6}`, `ε = l³ / (K (2 n + 1))` and `w = ε l`. So the product `(2 n + 1) w = l⁴ / K`,
which is the width of the strip, and `l` do not depend on the number of teeth. If
`u = τ (1 + O(ζ))`, then they agree with the values for `τ`, up to factors `1 + O(ζ)`.
-/

namespace Confinement.Unit

/-- The slope of the teeth. -/
noncomputable def l (K u : ℝ) : ℝ := (6 * K * u) ^ (1 / 6 : ℝ)
/-- The width of the crease. -/
noncomputable def ε (K : ℝ) (n : ℕ) (u : ℝ) : ℝ := l K u ^ 3 / (K * (2 * n + 1))
/-- Half the width of a tooth. -/
noncomputable def w (K : ℝ) (n : ℕ) (u : ℝ) : ℝ := l K u ^ 4 / (K * (2 * n + 1))
/-- Half the width of a strip. It does not depend on the number of teeth. -/
noncomputable def W (K u : ℝ) : ℝ := l K u ^ 4 / K

variable {K u : ℝ}

lemma l_pos (hK : 0 < K) (hu : 0 < u) : 0 < l K u := by
  rw [l]
  positivity

lemma l_six (hK : 0 < K) (hu : 0 < u) : l K u ^ 6 = 6 * K * u := by
  rw [l, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma l_le (hK : 0 < K) (hu : 0 < u) {δ : ℝ} (hδ : 0 ≤ δ) (h : 6 * K * u ≤ δ ^ 6) : l K u ≤ δ := by
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hδ ?_
  rwa [l_six hK hu]

/-- **The sizes satisfy the conditions for the strips and the cap.** -/
theorem spec (hK : 0 < K) (hu : 0 < u) (n : ℕ) :
    0 < ε K n u ∧ 0 < w K n u ∧ w K n u = ε K n u * l K u ∧
    ε K n u / l K u ^ 3 = 1 / (K * (2 * n + 1)) ∧ u = (2 * n + 1) / 6 * (w K n u * l K u ^ 2) ∧
    (2 * n + 1) * w K n u = W K u ∧ 0 < W K u ∧ W K u * l K u ^ 2 = 6 * u := by
  have hl := l_pos hK hu
  have h6 := l_six hK hu
  refine ⟨by rw [ε]; positivity, by rw [w]; positivity, by rw [w, ε]; ring, ?_, ?_,
    ?_, by rw [W]; positivity, ?_⟩
  · rw [ε]
    field_simp
  · rw [w]
    field_simp
    linarith
  · rw [w, W]
    field_simp
  · rw [W]
    field_simp
    linarith

lemma pow_near {x ζ : ℝ} (hx : 0 ≤ x)
    (h : |x ^ 6 - 1| ≤ ζ) : |x - 1| ≤ ζ ∧ |x ^ 4 - 1| ≤ ζ ∧ |x ^ 5 - 1| ≤ ζ := by
  have h2 : 0 ≤ x ^ 2 := by positivity
  have h3 : 0 ≤ x ^ 3 := by positivity
  have h4 : 0 ≤ x ^ 4 := by positivity
  have h5 : 0 ≤ x ^ 5 := by positivity
  have key : ∀ s, 0 ≤ s → s ≤ 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 → |(x - 1) * s| ≤ ζ :=
    fun s hs hs' ↦ by
    refine le_trans ?_ h
    rw [show x ^ 6 - 1 = (x - 1) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5) by ring, abs_mul,
      abs_mul, abs_of_nonneg hs, abs_of_nonneg (hs.trans hs')]
    gcongr
  refine ⟨?_, ?_, ?_⟩
  · have := key 1 (by norm_num) (by linarith)
    rwa [mul_one] at this
  · have := key (1 + x + x ^ 2 + x ^ 3) (by positivity) (by linarith)
    rwa [show (x - 1) * (1 + x + x ^ 2 + x ^ 3) = x ^ 4 - 1 by ring] at this
  · have := key (1 + x + x ^ 2 + x ^ 3 + x ^ 4) (by positivity) (by linarith)
    rwa [show (x - 1) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4) = x ^ 5 - 1 by ring] at this

/-- **The units of the edges of a triangle are comparable.** -/
theorem compare (hK : 0 < K) (hu : 0 < u) {τ ζ : ℝ} (hτ : 0 < τ) (h : |u - τ| ≤ ζ * τ) :
    ∃ x : ℝ, 0 < x ∧ l K u = x * l K τ ∧ W K u = x ^ 4 * W K τ ∧
    x ^ 6 = u / τ ∧ |x - 1| ≤ ζ ∧ |x ^ 4 - 1| ≤ ζ ∧ |x ^ 5 - 1| ≤ ζ ∧ |x ^ 6 - 1| ≤ ζ := by
  have h1 := l_pos hK hu
  have h2 := l_pos hK hτ
  obtain ⟨x, hx⟩ : ∃ x, x = l K u / l K τ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have h6 : x ^ 6 = u / τ := by
    rw [hx, div_pow, l_six hK hu, l_six hK hτ]
    field_simp
  have h6' : |x ^ 6 - 1| ≤ ζ := by
    rw [h6, show u / τ - 1 = (u - τ) / τ by field_simp, abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
    exact h
  have e : l K u = x * l K τ := by
    rw [hx]
    field_simp
  obtain ⟨p1, p2, p3⟩ := pow_near hx0.le h6'
  exact ⟨x, hx0, e, by rw [W, W, e]; ring, h6, p1, p2, p3, h6'⟩

/-- The translation is small with respect to the width of the strip. -/
theorem τ_le_w (hK : 0 < K) (hu : 0 < u) (n : ℕ) {τ : ℝ} (h1 : 6 * K * τ ≤ 1)
    (h2 : |u - τ| ≤ 1 / 4 * τ) : τ ≤ (2 * n + 1) * w K n u := by
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  have h5 : u ≤ 5 / 4 * τ := by linarith
  have l0 := l_pos hK hu
  obtain ⟨-, w0, -, -, w5, -, -, -⟩ := spec hK hu n
  have hl : l K u ≤ 5 / 4 := by
    refine l_le hK hu (by norm_num) ?_
    calc 6 * K * u ≤ 6 * K * (5 / 4 * τ) := by gcongr
      _ = 5 / 4 * (6 * K * τ) := by ring
      _ ≤ 5 / 4 * 1 := by gcongr
      _ ≤ _ := by norm_num
  have h6 : l K u ^ 2 ≤ 2 := by
    calc l K u ^ 2 ≤ (5 / 4) ^ 2 := by gcongr
      _ ≤ 2 := by norm_num
  have h7 : 0 < (2 * n + 1) * w K n u := by positivity
  calc τ ≤ 2 * u := by linarith
    _ = (2 * n + 1) / 3 * (w K n u * l K u ^ 2) := by linear_combination 2 * w5
    _ ≤ (2 * n + 1) / 3 * (w K n u * 2) := by gcongr
    _ ≤ _ := by linarith

end Confinement.Unit
