/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Bump
import Confinement.Strips.Ruled

/-!
# The profile of the rounded crease

[CM], (6.3). The derivative `A'` is odd and piecewise linear, with `A'' = ∓1/d` on short
intervals of length `h` at the point `1/2`, where `A''` changes sign, and at `1`. The value `M` of
`A'` at `1/2` is determined by `∫₀¹ A'² = 1`, which is a quadratic equation. The sign `σ` is the one
of `A''` on `(1/2, 1)`.
-/

open Set MeasureTheory intervalIntegral

namespace Confinement

namespace Prf

variable (σ ε h M : ℝ)

/-- The values of `A'` at `1/2 ± h` and at `1 - h`; here `ε = h / d`. -/
def v₁ : ℝ := M + σ * ε
def v₂ : ℝ := 1 - σ * ε

/-- The integral of `A'²` over `(0, 1)`. -/
noncomputable def Q : ℝ :=
  ((1 / 2 - h) * v₁ σ ε M ^ 2 + 2 * h * (v₁ σ ε M ^ 2 + v₁ σ ε M * M + M ^ 2) + (1 / 2 - 2 * h) *
    (v₁ σ ε M ^ 2 + v₁ σ ε M * v₂ σ ε + v₂ σ ε ^ 2) + h * (v₂ σ ε ^ 2 + v₂ σ ε + 1)) / 3

lemma continuous_Q : Continuous (Q σ ε h) := by
  unfold Q v₁
  fun_prop

variable {σ ε h M}

/-- The choice of `M` for `σ = 1`. -/
lemma exists_M_pos (hh : 0 < h) (hh1 : h ≤ 1 / 64) (hε : 0 < ε) (hε1 : ε ≤ 1 / 64) :
    ∃ M ∈ Icc (-10) (-(2 * ε)), Q 1 ε h M = 1 := by
  have h1 : Q 1 ε h (-(2 * ε)) ≤ 1 := by
    have e : Q 1 ε h (-(2 * ε)) = ((1 / 2 - h) * ε ^ 2 + 14 * h * ε ^ 2 +
      (1 / 2 - 2 * h) * (1 - 3 * ε + 3 * ε ^ 2) + h * (3 - 3 * ε + ε ^ 2)) / 3 := by
      rw [Q, v₁, v₂]
      ring
    have e2 : ε ^ 2 ≤ 1 := by nlinarith
    have e3 : h * ε ^ 2 ≤ h := mul_le_of_le_one_right hh.le e2
    have e4 : 0 ≤ h * ε := by positivity
    have e5 : 0 ≤ h * ε ^ 2 := by positivity
    rw [e]
    nlinarith
  have h2 : 1 ≤ Q 1 ε h (-10) := by
    have e : Q 1 ε h (-10) = ((1 / 2 - h) * (10 - ε) ^ 2 + 2 * h * ((10 - ε) ^ 2 + (10 - ε) * 10 +
        100) + (1 / 2 - 2 * h) * ((10 - ε) ^ 2 - (10 - ε) * (1 - ε) + (1 - ε) ^ 2) +
        h * ((1 - ε) ^ 2 + (1 - ε) + 1)) / 3 := by
      rw [Q, v₁, v₂]
      ring
    have p1 : 81 ≤ (10 - ε) ^ 2 := by nlinarith
    have p2 : (1 / 4 : ℝ) * 81 ≤ (1 / 2 - h) * (10 - ε) ^ 2 :=
      mul_le_mul (by linarith) p1 (by norm_num) (by linarith)
    have p3 : 0 ≤ 2 * h * ((10 - ε) ^ 2 + (10 - ε) * 10 + 100) := by
      have : 0 ≤ (10 - ε) * 10 := by linarith
      positivity
    have p4 : 0 ≤ (1 / 2 - 2 * h) * ((10 - ε) ^ 2 - (10 - ε) * (1 - ε) + (1 - ε) ^ 2) :=
      mul_nonneg (by linarith)
        (by nlinarith [sq_nonneg ((10 - ε) - (1 - ε)), sq_nonneg (10 - ε), sq_nonneg (1 - ε)])
    have p5 : 0 ≤ h * ((1 - ε) ^ 2 + (1 - ε) + 1) :=
      mul_nonneg hh.le (by nlinarith [sq_nonneg (1 - ε)])
    rw [e]
    linarith
  exact intermediate_value_Icc' (by linarith) (continuous_Q 1 ε h).continuousOn ⟨h1, h2⟩

/-- The choice of `M` for `σ = -1`. -/
lemma exists_M_neg (hh : 0 < h) (hh1 : h ≤ 1 / 64) (hε : 0 < ε) (hε1 : ε ≤ 1 / 64) :
    ∃ M ∈ Icc (1 + 3 * ε) 10, Q (-1) ε h M = 1 := by
  have h1 : Q (-1) ε h (1 + 3 * ε) ≤ 1 := by
    have e : Q (-1) ε h (1 + 3 * ε) = ((1 / 2 - h) * (1 + 2 * ε) ^ 2 +
      2 * h * ((1 + 2 * ε) ^ 2 + (1 + 2 * ε) * (1 + 3 * ε) + (1 + 3 * ε) ^ 2) +
      (1 / 2 - 2 * h) * ((1 + 2 * ε) ^ 2 + (1 + 2 * ε) * (1 + ε) + (1 + ε) ^ 2) +
      h * ((1 + ε) ^ 2 + (1 + ε) + 1)) / 3 := by
      rw [Q, v₁, v₂]
      ring
    have p : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 + 1 / 16 → 0 ≤ y → y ≤ 1 + 1 / 16 → x * y ≤ 5 / 4 :=
      fun x y a b c d ↦ (mul_le_mul b d c (by norm_num)).trans (by norm_num)
    have q1 := p (1 + 2 * ε) (1 + 2 * ε) (by linarith) (by linarith) (by linarith) (by linarith)
    have q2 := p (1 + 2 * ε) (1 + 3 * ε) (by linarith) (by linarith) (by linarith) (by linarith)
    have q3 := p (1 + 3 * ε) (1 + 3 * ε) (by linarith) (by linarith) (by linarith) (by linarith)
    have q4 := p (1 + 2 * ε) (1 + ε) (by linarith) (by linarith) (by linarith) (by linarith)
    have q5 := p (1 + ε) (1 + ε) (by linarith) (by linarith) (by linarith) (by linarith)
    have r1 : (1 / 2 - h) * (1 + 2 * ε) ^ 2 ≤ (1 / 2 - h) * (5 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have r2 : 2 * h * ((1 + 2 * ε) ^ 2 + (1 + 2 * ε) * (1 + 3 * ε) + (1 + 3 * ε) ^ 2) ≤
        2 * h * (15 / 4) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have r3 : (1 / 2 - 2 * h) * ((1 + 2 * ε) ^ 2 + (1 + 2 * ε) * (1 + ε) + (1 + ε) ^ 2) ≤
        (1 / 2 - 2 * h) * (15 / 4) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have r4 : h * ((1 + ε) ^ 2 + (1 + ε) + 1) ≤ h * 4 :=
      mul_le_mul_of_nonneg_left (by linarith) hh.le
    rw [e]
    linarith
  have h2 : 1 ≤ Q (-1) ε h 10 := by
    have e : Q (-1) ε h 10 = ((1 / 2 - h) * (10 - ε) ^ 2 + 2 * h * ((10 - ε) ^ 2 + (10 - ε) * 10 +
        100) + (1 / 2 - 2 * h) * ((10 - ε) ^ 2 + (10 - ε) * (1 + ε) + (1 + ε) ^ 2) +
        h * ((1 + ε) ^ 2 + (1 + ε) + 1)) / 3 := by
      rw [Q, v₁, v₂]
      ring
    have p0 : 0 ≤ 10 - ε := by linarith
    have p1 : 81 ≤ (10 - ε) ^ 2 := by nlinarith
    have p2 : (1 / 4 : ℝ) * 81 ≤ (1 / 2 - h) * (10 - ε) ^ 2 :=
      mul_le_mul (by linarith) p1 (by norm_num) (by linarith)
    have p3 : 0 ≤ 1 / 2 - 2 * h := by linarith
    have p4 : 0 ≤ 2 * h * ((10 - ε) ^ 2 + (10 - ε) * 10 + 100) + (1 / 2 - 2 * h) * ((10 - ε) ^ 2 +
      (10 - ε) * (1 + ε) + (1 + ε) ^ 2) + h * ((1 + ε) ^ 2 + (1 + ε) + 1) := by positivity
    rw [e]
    linarith
  exact intermediate_value_Icc (by linarith) (continuous_Q (-1) ε h).continuousOn ⟨h1, h2⟩

/-- The integral of the square of a linear function. -/
lemma int_sq_lin (p k u l : ℝ) : ∫ t in u..u + l, (p + k * (t - u)) ^ 2 =
    l * (p ^ 2 + p * (p + k * l) + (p + k * l) ^ 2) / 3 := by
  have hd : ∀ t ∈ uIcc u (u + l), HasDerivAt (fun t ↦ p ^ 2 * (t - u) + p * k * (t - u) ^ 2 +
      k ^ 2 * (t - u) ^ 3 / 3) ((p + k * (t - u)) ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun t ↦ t - u) 1 t := (hasDerivAt_id' t).sub_const u
    refine (((h1.const_mul (p ^ 2)).add ((h1.pow 2).const_mul (p * k))).add
      (((h1.pow 3).const_mul (k ^ 2)).div_const 3)).congr_deriv ?_
    norm_num
    ring
  rw [integral_eq_sub_of_hasDerivAt hd (by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop)]
  ring

/-- A combination of positive parts, with slopes `a₁`, `-σκ`, `σκ`, `a₂`, `σκ`, `0` for `t > 0`. -/
noncomputable def g (h a₁ a₂ k t : ℝ) : ℝ :=
  a₁ * pp (t + 0) - (k + a₁) * pp (t - (1 / 2 - h)) + 2 * k * pp (t - 1 / 2) +
    (a₂ - k) * pp (t - (1 / 2 + h)) + (k - a₂) * pp (t - (1 - h)) - k * pp (t - 1)

/-- Its primitive. -/
noncomputable def gi (h a₁ a₂ k t : ℝ) : ℝ :=
  1 / 2 * (a₁ * pp (t + 0) ^ 2 - (k + a₁) * pp (t - (1 / 2 - h)) ^ 2 + 2 * k * pp (t - 1 / 2) ^ 2 +
    (a₂ - k) * pp (t - (1 / 2 + h)) ^ 2 + (k - a₂) * pp (t - (1 - h)) ^ 2 - k * pp (t - 1) ^ 2)

/-- The second derivative, for `t > 0`. -/
noncomputable def st (h a₁ a₂ k t : ℝ) : ℝ := if t < 1 / 2 - h then a₁ else if t < 1 / 2 then -k
    else if t < 1 / 2 + h then k else if t < 1 - h then a₂ else if t ≤ 1 then k else 0

variable {a₁ a₂ k : ℝ}

lemma gi_deriv (t : ℝ) : HasDerivAt (gi h a₁ a₂ k) (g h a₁ a₂ k t) t := by
  have h1 := (pp_shift 0 0 t).const_mul a₁
  have h2 := (pp_shift' 0 (1 / 2 - h) t).const_mul (k + a₁)
  have h3 := (pp_shift' 0 (1 / 2) t).const_mul (2 * k)
  have h4 := (pp_shift' 0 (1 / 2 + h) t).const_mul (a₂ - k)
  have h5 := (pp_shift' 0 (1 - h) t).const_mul (k - a₂)
  have h6 := (pp_shift' 0 1 t).const_mul k
  refine ((((((h1.sub h2).add h3).add h4).add h5).sub h6).const_mul (1 / 2)).congr_deriv ?_
  rw [g]
  norm_num
  ring

lemma g_continuous : Continuous (g h a₁ a₂ k) := by
  unfold g pp
  fun_prop

/-- The six intervals. -/
lemma g_cases (hh : 0 < h) (hh1 : h ≤ 1 / 64) (t : ℝ) : (t ≤ 0 →
    g h a₁ a₂ k t = 0 ∧ gi h a₁ a₂ k t = 0) ∧ (0 ≤ t → t ≤ 1 / 2 - h → g h a₁ a₂ k t = a₁ * t) ∧
    (1 / 2 - h ≤ t → t ≤ 1 / 2 → g h a₁ a₂ k t = a₁ * (1 / 2 - h) - k * (t - (1 / 2 - h))) ∧
    (1 / 2 ≤ t → t ≤ 1 / 2 + h → g h a₁ a₂ k t = a₁ * (1 / 2 - h) - k * h + k * (t - 1 / 2)) ∧
    (1 / 2 + h ≤ t → t ≤ 1 - h → g h a₁ a₂ k t = a₁ * (1 / 2 - h) + a₂ * (t - (1 / 2 + h))) ∧ (1 -
    h ≤ t → t ≤ 1 → g h a₁ a₂ k t = a₁ * (1 / 2 - h) + a₂ * (1 / 2 - 2 * h) + k * (t - (1 - h))) ∧
    (1 ≤ t → g h a₁ a₂ k t = a₁ * (1 / 2 - h) + a₂ * (1 / 2 - 2 * h) + k * h) := by
  refine ⟨fun h1 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_,
    fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [g, gi, pp_neg (by linarith : t + 0 ≤ 0), pp_neg (by linarith : t - (1 / 2 - h) ≤ 0),
      pp_neg (by linarith : t - 1 / 2 ≤ 0), pp_neg (by linarith : t - (1 / 2 + h) ≤ 0),
      pp_neg (by linarith : t - (1 - h) ≤ 0), pp_neg (by linarith : t - 1 ≤ 0)]
    constructor <;> ring
  · rw [g, pp_pos (by linarith : 0 ≤ t + 0), pp_neg (by linarith : t - (1 / 2 - h) ≤ 0),
      pp_neg (by linarith : t - 1 / 2 ≤ 0), pp_neg (by linarith : t - (1 / 2 + h) ≤ 0),
      pp_neg (by linarith : t - (1 - h) ≤ 0), pp_neg (by linarith : t - 1 ≤ 0)]
    ring
  · rw [g, pp_pos (by linarith : 0 ≤ t + 0), pp_pos (by linarith : 0 ≤ t - (1 / 2 - h)),
      pp_neg (by linarith : t - 1 / 2 ≤ 0), pp_neg (by linarith : t - (1 / 2 + h) ≤ 0),
      pp_neg (by linarith : t - (1 - h) ≤ 0), pp_neg (by linarith : t - 1 ≤ 0)]
    ring
  · rw [g, pp_pos (by linarith : 0 ≤ t + 0), pp_pos (by linarith : 0 ≤ t - (1 / 2 - h)),
      pp_pos (by linarith : 0 ≤ t - 1 / 2), pp_neg (by linarith : t - (1 / 2 + h) ≤ 0),
      pp_neg (by linarith : t - (1 - h) ≤ 0), pp_neg (by linarith : t - 1 ≤ 0)]
    ring
  · rw [g, pp_pos (by linarith : 0 ≤ t + 0), pp_pos (by linarith : 0 ≤ t - (1 / 2 - h)),
      pp_pos (by linarith : 0 ≤ t - 1 / 2), pp_pos (by linarith : 0 ≤ t - (1 / 2 + h)),
      pp_neg (by linarith : t - (1 - h) ≤ 0), pp_neg (by linarith : t - 1 ≤ 0)]
    ring
  · rw [g, pp_pos (by linarith : 0 ≤ t + 0), pp_pos (by linarith : 0 ≤ t - (1 / 2 - h)),
      pp_pos (by linarith : 0 ≤ t - 1 / 2), pp_pos (by linarith : 0 ≤ t - (1 / 2 + h)),
      pp_pos (by linarith : 0 ≤ t - (1 - h)), pp_neg (by linarith : t - 1 ≤ 0)]
    ring
  · rw [g, pp_pos (by linarith : 0 ≤ t + 0), pp_pos (by linarith : 0 ≤ t - (1 / 2 - h)),
      pp_pos (by linarith : 0 ≤ t - 1 / 2), pp_pos (by linarith : 0 ≤ t - (1 / 2 + h)),
      pp_pos (by linarith : 0 ≤ t - (1 - h)), pp_pos (by linarith : 0 ≤ t - 1)]
    ring

/-- The integral of the square. -/
lemma g_sq (hh : 0 < h) (hh1 : h ≤ 1 / 64) (e1 : a₁ * (1 / 2 - h) = v₁ σ ε M) (e2 : k * h = σ * ε)
    (e3 : a₂ * (1 / 2 - 2 * h) = v₂ σ ε - v₁ σ ε M) :
    ∫ t in (0 : ℝ)..1, g h a₁ a₂ k t ^ 2 = Q σ ε h M := by
  have hi : ∀ a b, IntervalIntegrable (fun t ↦ g h a₁ a₂ k t ^ 2) volume a b := fun a b ↦
    (g_continuous.pow 2).intervalIntegrable a b
  have piece :
      ∀ p s u v l, 0 ≤ l → v = u + l → (∀ t, u ≤ t → t ≤ v → g h a₁ a₂ k t = p + s * (t - u)) →
      ∫ t in u..v, g h a₁ a₂ k t ^ 2 = l * (p ^ 2 + p * (p + s * l) + (p + s * l) ^ 2) / 3 := by
    intro p s u v l hl hv hg
    rw [← int_sq_lin p s u l, ← hv]
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by linarith)] at ht
    simp only [hg t ht.1 ht.2]
  have c := g_cases (a₁ := a₁) (a₂ := a₂) (k := k) hh hh1
  have i1 := piece 0 a₁ 0 (1 / 2 - h) (1 / 2 - h) (by linarith) (by ring) fun t h1 h2 ↦ by
    rw [(c t).2.1 h1 h2]
    ring
  have i2 := piece (v₁ σ ε M) (-k) (1 / 2 - h) (1 / 2) h hh.le (by ring) fun t h1 h2 ↦ by
    rw [(c t).2.2.1 h1 h2, e1]
    ring
  have i3 := piece (v₁ σ ε M - σ * ε) k (1 / 2) (1 / 2 + h) h hh.le rfl fun t h1 h2 ↦ by
    rw [(c t).2.2.2.1 h1 h2, e1, e2]
  have i4 :=
    piece (v₁ σ ε M) a₂ (1 / 2 + h) (1 - h) (1 / 2 - 2 * h) (by linarith) (by ring) fun t h1 h2 ↦ by
    rw [(c t).2.2.2.2.1 h1 h2, e1]
  have i5 := piece (v₂ σ ε) k (1 - h) 1 h hh.le (by ring) fun t h1 h2 ↦ by
    rw [(c t).2.2.2.2.2.1 h1 h2, e1, e3]
    ring
  rw [← integral_add_adjacent_intervals (hi 0 (1 - h)) (hi _ 1),
    ← integral_add_adjacent_intervals (hi 0 (1 / 2 + h)) (hi _ _),
    ← integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi _ _),
    ← integral_add_adjacent_intervals (hi 0 (1 / 2 - h)) (hi _ _),
    i1, i2, i3, i4, i5, e1, neg_mul, e2, e3, Q]
  simp only [v₁, v₂]
  ring

/-- The derivative, for `t > 0`. -/
lemma g_deriv (hh : 0 < h) (hh1 : h ≤ 1 / 64) {t : ℝ} (h0 : 0 < t)
    (ht : t ∉ ({0, 1 / 2 - h, 1 / 2, 1 / 2 + h, 1 - h, 1} : Set ℝ)) :
    HasDerivAt (g h a₁ a₂ k) (st h a₁ a₂ k t) t := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
  obtain ⟨-, n1, n2, n3, n4, n5⟩ := ht
  have c := g_cases (a₁ := a₁) (a₂ := a₂) (k := k) hh hh1
  have aff : ∀ (p s u l r : ℝ), l < t → t < r → (∀ x ∈ Ioo l r, g h a₁ a₂ k x = p + (x - u) * s) →
      HasDerivAt (g h a₁ a₂ k) s t := fun p s u l r hl hr H ↦
    ((((hasDerivAt_id' t).sub_const u).mul_const s).const_add p).congr_deriv (one_mul s)
      |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hl hr) H)
  rcases lt_or_gt_of_ne n1 with h1 | h1
  · rw [st, ite_eq_left h1]
    exact aff 0 a₁ 0 0 (1 / 2 - h) h0 h1 fun x hx ↦ by
      rw [(c x).2.1 hx.1.le hx.2.le]
      ring
  rcases lt_or_gt_of_ne n2 with h2 | h2
  · rw [st, ite_eq_right (by linarith), ite_eq_left h2]
    exact aff (a₁ * (1 / 2 - h)) (-k) (1 / 2 - h) _ _ h1 h2 fun x hx ↦ by
      rw [(c x).2.2.1 hx.1.le hx.2.le]
      ring
  rcases lt_or_gt_of_ne n3 with h3 | h3
  · rw [st, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h3]
    exact aff (a₁ * (1 / 2 - h) - k * h) k (1 / 2) _ _ h2 h3 fun x hx ↦ by
      rw [(c x).2.2.2.1 hx.1.le hx.2.le]
      ring
  rcases lt_or_gt_of_ne n4 with h4 | h4
  · rw [st, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_left h4]
    exact aff (a₁ * (1 / 2 - h)) a₂ (1 / 2 + h) _ _ h3 h4 fun x hx ↦ by
      rw [(c x).2.2.2.2.1 hx.1.le hx.2.le]
      ring
  rcases lt_or_gt_of_ne n5 with h5 | h5
  · rw [st, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_left h5.le]
    exact aff (a₁ * (1 / 2 - h) + a₂ * (1 / 2 - 2 * h)) k (1 - h) _ _ h4 h5 fun x hx ↦ by
      rw [(c x).2.2.2.2.2.1 hx.1.le hx.2.le]
      ring
  · rw [st, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
    exact aff (a₁ * (1 / 2 - h) + a₂ * (1 / 2 - 2 * h) + k * h) 0 0 1 (t + 1) h5
        (by linarith) fun x hx ↦ by
      rw [(c x).2.2.2.2.2.2 hx.1.le]
      ring

/-- A bound for `t` in `[0, 1]`. -/
lemma g_bound (hh : 0 < h) (hh1 : h ≤ 1 / 64) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1) :
    |g h a₁ a₂ k t| ≤ |a₁| + |a₂| + 2 * |k| := by
  have c := g_cases (a₁ := a₁) (a₂ := a₂) (k := k) hh hh1 t
  have m : ∀ x y : ℝ, |y| ≤ 1 → |x * y| ≤ |x| := fun x y hy ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  have n1 := abs_nonneg a₁
  have n2 := abs_nonneg a₂
  have n3 := abs_nonneg k
  have w1 := abs_le.1 (m a₁ (1 / 2 - h) (abs_le.2 ⟨by linarith, by linarith⟩))
  have w2 := abs_le.1 (m a₂ (1 / 2 - 2 * h) (abs_le.2 ⟨by linarith, by linarith⟩))
  have w3 := abs_le.1 (m k h (abs_le.2 ⟨by linarith, by linarith⟩))
  rcases le_total t (1 / 2 - h) with h1 | h1
  · rw [c.2.1 h0 h1]
    linarith [m a₁ t (abs_le.2 ⟨by linarith, ht⟩)]
  rcases le_total t (1 / 2) with h2 | h2
  · rw [c.2.2.1 h1 h2, abs_le]
    have := abs_le.1 (m k (t - (1 / 2 - h)) (abs_le.2 ⟨by linarith, by linarith⟩))
    constructor <;> linarith
  rcases le_total t (1 / 2 + h) with h3 | h3
  · rw [c.2.2.2.1 h2 h3, abs_le]
    have := abs_le.1 (m k (t - 1 / 2) (abs_le.2 ⟨by linarith, by linarith⟩))
    constructor <;> linarith
  rcases le_total t (1 - h) with h4 | h4
  · rw [c.2.2.2.2.1 h3 h4, abs_le]
    have := abs_le.1 (m a₂ (t - (1 / 2 + h)) (abs_le.2 ⟨by linarith, by linarith⟩))
    constructor <;> linarith
  · rw [c.2.2.2.2.2.1 h4 ht, abs_le]
    have := abs_le.1 (m k (t - (1 - h)) (abs_le.2 ⟨by linarith, by linarith⟩))
    constructor <;> linarith

lemma st_bound (t : ℝ) : |st h a₁ a₂ k t| ≤ |a₁| + |a₂| + 2 * |k| := by
  have n1 := abs_nonneg a₁
  have n2 := abs_nonneg a₂
  have n3 := abs_nonneg k
  rw [st]
  split_ifs <;> (try rw [abs_neg]) <;> (try rw [abs_zero]) <;> linarith

/-- The choice of `M`, for both signs. -/
lemma exists_M (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (hh1 : h ≤ 1 / 64) (hε : 0 < ε) (hε1 : ε ≤ 1 / 64) :
    ∃ M, Q σ ε h M = 1 ∧ |M| ≤ 10 ∧ σ * v₁ σ ε M ≤ -ε ∧ ε ≤ σ * (v₂ σ ε - v₁ σ ε M) := by
  rcases hσ with rfl | rfl
  · obtain ⟨M, ⟨h1, h2⟩, h3⟩ := exists_M_pos hh hh1 hε hε1
    refine ⟨M, h3, abs_le.2 ⟨h1, by linarith⟩, ?_, ?_⟩ <;> rw [v₁] <;> [skip; rw [v₂]] <;> linarith
  · obtain ⟨M, ⟨h1, h2⟩, h3⟩ := exists_M_neg hh hh1 hε hε1
    refine ⟨M, h3, abs_le.2 ⟨by linarith, h2⟩, ?_, ?_⟩ <;> rw [v₁] <;> [skip; rw [v₂]] <;> linarith

end Prf

/-- **The profile**, [CM], (6.3), for the jump `2 d` and the sign `σ`. `A₁`, `A₂` are the
derivatives; `A₂` is given up to finitely many points. The change of sign is at `s = 1/2`, and
`|A''| = 1/d` at distance less than `h` from `1/2` and `1`. -/
structure Profile (σ d h c K : ℝ) (A A₁ A₂ Ψ : ℝ → ℝ) : Prop where
  deriv : ∀ t, HasDerivAt A (A₁ t) t
  deriv₁ : ∀ t, |t| ∉ ({0, 1 / 2 - h, 1 / 2, 1 / 2 + h, 1 - h, 1} : Set ℝ) → HasDerivAt A₁ (A₂ t) t
  derivΨ : ∀ t, HasDerivAt Ψ (A₁ t ^ 2 - 1) t
  cont₁ : Continuous A₁
  even : ∀ t, A (-t) = A t
  oddΨ : ∀ t, Ψ (-t) = -Ψ t
  out : ∀ t, 1 ≤ |t| → A t = |t| ∧ Ψ t = 0
  even₂ : ∀ t, A₂ t = A₂ |t|
  out₂ : ∀ t, 1 < t → A₂ t = 0
  near₁ : ∀ t, 1 / 2 - h < t → t < 1 / 2 → d * A₂ t = -σ
  near₂ : ∀ t, 1 / 2 < t → t < 1 / 2 + h → d * A₂ t = σ
  near₃ : ∀ t, 1 - h < t → t < 1 → d * A₂ t = σ
  sign₁ : ∀ t, 0 ≤ t → t < 1 / 2 → c ≤ -σ * A₂ t
  sign₂ : ∀ t, 1 / 2 < t → t < 1 → c ≤ σ * A₂ t
  bound : ∀ t, |t| ≤ 1 → |A t| ≤ K ∧ |A₁ t| ≤ K ∧ |A₂ t| ≤ K ∧ |Ψ t| ≤ K

open Prf in
/-- **The profile exists**, with uniform constants for `d` in a compact subset of `(0, ∞)`. -/
theorem exists_profile {d₀ d₁ : ℝ} (h0 : 0 < d₀)
    (h1 : d₀ ≤ d₁) : ∃ h c K : ℝ, 0 < h ∧ h ≤ 1 / 64 ∧ 0 < c ∧ 1 ≤ K ∧
    ∀ σ d : ℝ, (σ = 1 ∨ σ = -1) → d₀ ≤ d → d ≤ d₁ → ∃ A A₁ A₂ Ψ, Profile σ d h c K A A₁ A₂ Ψ := by
  obtain ⟨h, hdef⟩ : ∃ h, h = min 1 d₀ / 64 := ⟨_, rfl⟩
  have hh : 0 < h := by
    rw [hdef]
    positivity
  have hh1 : h ≤ 1 / 64 := by
    rw [hdef]
    linarith [min_le_left 1 d₀]
  have hhd : h ≤ d₀ / 64 := by
    rw [hdef]
    linarith [min_le_right 1 d₀]
  have hd₁ : 0 < d₁ := by linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 100 + 2 / d₀ := ⟨_, rfl⟩
  have hK0 : 100 ≤ K₁ := by
    have : 0 ≤ 2 / d₀ := by positivity
    linarith
  refine ⟨h, h / d₁, 2 * (K₁ + 1) ^ 2, hh, hh1, by positivity, by nlinarith, fun σ d hσ hd hd' ↦ ?_⟩
  have hdp : 0 < d := by linarith
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨ε, hε⟩ : ∃ ε, ε = h / d := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  have hε1 : ε ≤ 1 / 64 := by
    rw [hε, div_le_iff₀ hdp]
    linarith
  have hcε : h / d₁ ≤ ε := by
    rw [hε]
    gcongr
  obtain ⟨M, hQ, hM, m1, m2⟩ := exists_M hσ hh hh1 hε0 hε1
  obtain ⟨k, hk⟩ : ∃ k, k = σ / d := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = v₁ σ ε M / (1 / 2 - h) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ = (v₂ σ ε - v₁ σ ε M) / (1 / 2 - 2 * h) := ⟨_, rfl⟩
  have e1 : a₁ * (1 / 2 - h) = v₁ σ ε M := by rw [ha₁, div_mul_cancel₀ _ (by linarith)]
  have e2 : k * h = σ * ε := by
    rw [hk, hε]
    ring
  have e3 : a₂ * (1 / 2 - 2 * h) = v₂ σ ε - v₁ σ ε M := by rw [ha₂, div_mul_cancel₀ _ (by linarith)]
  have hdk : d * k = σ := by rw [hk, mul_div_cancel₀ _ hdp.ne']
  -- the signs
  have low : ∀ x y : ℝ, 0 < y → y ≤ 1 → ε ≤ x * y → ε ≤ x := fun x y hy hy1 hxy ↦ by
    have hx : 0 < x := (mul_pos_iff_of_pos_right hy).1 (by linarith)
    exact hxy.trans (mul_le_of_le_one_right hx.le hy1)
  have s1 : ε ≤ -σ * a₁ :=
    low _ (1 / 2 - h) (by linarith) (by linarith) (by rw [mul_assoc, e1]; linarith)
  have s2 : ε ≤ σ * a₂ :=
    low _ (1 / 2 - 2 * h) (by linarith) (by linarith) (by rw [mul_assoc, e3]; exact m2)
  have s3 : ε ≤ σ * k := low _ h hh (by linarith) (by
    rw [mul_assoc, e2, ← mul_assoc, hσ2, one_mul])
  -- the bounds
  have hσε : |σ * ε| ≤ 1 := by
    rw [abs_mul, hσa, one_mul, abs_of_pos hε0]
    linarith
  have hv₁ : |v₁ σ ε M| ≤ 11 := (abs_add_le _ _).trans (by linarith)
  have hv₂ : |v₂ σ ε| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
  have b1 : |a₁| ≤ 44 := by
    rw [ha₁, abs_div, abs_of_pos (by linarith : 0 < 1 / 2 - h), div_le_iff₀ (by linarith)]
    linarith
  have b2 : |a₂| ≤ 52 := by
    rw [ha₂, abs_div, abs_of_pos (by linarith : 0 < 1 / 2 - 2 * h), div_le_iff₀ (by linarith)]
    linarith [abs_sub (v₂ σ ε) (v₁ σ ε M)]
  have b3 : |k| ≤ 1 / d₀ := by
    rw [hk, abs_div, hσa, abs_of_pos hdp]
    gcongr
  have bK : |a₁| + |a₂| + 2 * |k| ≤ K₁ := by
    rw [hK₁, show 2 / d₀ = 2 * (1 / d₀) by ring]
    linarith
  have c := g_cases (a₁ := a₁) (a₂ := a₂) (k := k) hh hh1
  have hone : ∀ t, 1 ≤ t → g h a₁ a₂ k t = 1 := fun t ht ↦ by
    rw [(c t).2.2.2.2.2.2 ht, e1, e2, e3, v₂]
    ring
  -- the functions
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ → ℝ, A₁ = fun t ↦ g h a₁ a₂ k t - g h a₁ a₂ k (-t) := ⟨_, rfl⟩
  have hpos : ∀ t, 0 ≤ t → A₁ t = g h a₁ a₂ k t := fun t ht ↦ by
    simp only [hA₁]
    rw [((c (-t)).1 (by linarith)).1, sub_zero]
  have hodd : ∀ t, A₁ (-t) = -A₁ t := fun t ↦ by
    simp only [hA₁, neg_neg]
    ring
  have hcont : Continuous A₁ := by
    rw [hA₁]
    exact g_continuous.sub (g_continuous.comp continuous_neg)
  obtain ⟨A, hA⟩ :
      ∃ A : ℝ → ℝ, A = fun t ↦ gi h a₁ a₂ k t + gi h a₁ a₂ k (-t) + (1 - gi h a₁ a₂ k 1) := ⟨_, rfl⟩
  have hdA : ∀ t, HasDerivAt A (A₁ t) t := fun t ↦ by
    have h2 :=
      HasDerivAt.comp t (gi_deriv (h := h) (a₁ := a₁) (a₂ := a₂) (k := k) (-t)) (hasDerivAt_neg t)
    rw [hA, hA₁]
    refine (((gi_deriv t).add h2).add_const _).congr_deriv ?_
    ring
  have hevenA : ∀ t, A (-t) = A t := fun t ↦ by
    simp only [hA, neg_neg]
    ring
  have hA1 : A 1 = 1 := by
    simp only [hA]
    rw [((c (-1)).1 (by norm_num)).2]
    ring
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun t ↦ ∫ x in (0 : ℝ)..t, (A₁ x ^ 2 - 1) := ⟨_, rfl⟩
  have hcΨ : Continuous fun x ↦ A₁ x ^ 2 - 1 := (hcont.pow 2).sub continuous_const
  have hdΨ : ∀ t, HasDerivAt Ψ (A₁ t ^ 2 - 1) t := fun t ↦ by
    rw [hΨ]
    exact integral_hasDerivAt_right (hcΨ.intervalIntegrable _ _)
      (hcΨ.stronglyMeasurableAtFilter _ _) hcΨ.continuousAt
  have hoddΨ : ∀ t, Ψ (-t) = -Ψ t := fun t ↦ by
    have h2 := integral_comp_neg (a := 0) (b := t) fun x ↦ A₁ x ^ 2 - 1
    have h3 : ∫ x in (0 : ℝ)..t, (A₁ (-x) ^ 2 - 1) = ∫ x in (0 : ℝ)..t, (A₁ x ^ 2 - 1) := by
      simp only [hodd, neg_sq]
    have h4 := integral_symm (μ := volume) (f := fun x ↦ A₁ x ^ 2 - 1) 0 (-t)
    rw [neg_zero] at h2
    simp only [hΨ]
    linarith
  have hΨ1 : Ψ 1 = 0 := by
    have h2 : ∫ x in (0 : ℝ)..1, A₁ x ^ 2 = 1 := by
      refine Eq.trans (integral_congr fun x hx ↦ ?_) ((g_sq hh hh1 e1 e2 e3).trans hQ)
      rw [uIcc_of_le zero_le_one] at hx
      simp only [hpos x hx.1]
    simp only [hΨ]
    rw [intervalIntegral.integral_sub (f := fun x ↦ A₁ x ^ 2) ((hcont.pow 2).intervalIntegrable _ _)
        intervalIntegrable_const, h2]
    simp
  have hout : ∀ t, 1 ≤ t → A t = t ∧ Ψ t = 0 := fun t ht ↦ by
    have hz : ∀ (f : ℝ → ℝ), (∀ x, 1 ≤ x → HasDerivAt f 0 x) → f t = f 1 := fun f hf ↦ by
      refine (constant_of_has_deriv_right_zero (a := 1) (b := t) (f := f)
          (fun x hx ↦ (hf x hx.1).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hf x hx.1).hasDerivWithinAt)) t (right_mem_Icc.2 ht)
    have hA1x : ∀ x, 1 ≤ x → A₁ x = 1 := fun x hx ↦ by rw [hpos x (by linarith), hone x hx]
    refine ⟨?_, ?_⟩
    · have := hz (fun x ↦ A x - x)
          fun x hx ↦ ((hdA x).sub (hasDerivAt_id' x)).congr_deriv (by rw [hA1x x hx, sub_self])
      linarith
    · rw [← hΨ1]
      exact hz Ψ fun x hx ↦ (hdΨ x).congr_deriv (by rw [hA1x x hx]; norm_num)
  have hA₁b : ∀ t, |t| ≤ 1 → |A₁ t| ≤ K₁ := fun t ht ↦ by
    have key : ∀ t, 0 ≤ t → t ≤ 1 → |A₁ t| ≤ K₁ := fun t h2 h3 ↦ by
      rw [hpos t h2]
      exact (g_bound hh hh1 h2 h3).trans bK
    have ht' := abs_le.1 ht
    rcases le_total 0 t with h2 | h2
    · exact key t h2 ht'.2
    · have := key (-t) (by linarith) (by linarith)
      rwa [hodd, abs_neg] at this
  have hmv : ∀ (f f' : ℝ → ℝ) (C : ℝ), (∀ x, HasDerivAt f (f' x) x) → (∀ x, |x| ≤ 1 → |f' x| ≤ C) →
      ∀ x, |x| ≤ 1 → |f x - f 1| ≤ C * 2 := fun f f' C hf hb x hx ↦ by
    have hC : 0 ≤ C := (abs_nonneg _).trans (hb 1 (by simp))
    have h2 := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
        (f' := f') (C := C) (fun y _ ↦ (hf y).hasDerivWithinAt) (fun y hy ↦ hb y (abs_le.2 hy))
        (right_mem_Icc.2 (by norm_num)) (abs_le.1 hx)
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := abs_le.1 hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hbound : ∀ t, |t| ≤ 1 → |A t| ≤ 2 * (K₁ + 1) ^ 2 ∧ |A₁ t| ≤ 2 * (K₁ + 1) ^ 2 ∧
      |(st h a₁ a₂ k |t|)| ≤ 2 * (K₁ + 1) ^ 2 ∧ |Ψ t| ≤ 2 * (K₁ + 1) ^ 2 := fun t ht ↦ by
    have w1 := hA₁b t ht
    have w2 := hmv A A₁ K₁ hdA hA₁b t ht
    have w5 := (st_bound (h := h) (a₁ := a₁) (a₂ := a₂) (k := k) |t|).trans bK
    have hsq : ∀ x, |x| ≤ 1 → |A₁ x ^ 2 - 1| ≤ K₁ ^ 2 + 1 := fun x hx ↦ by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (hA₁b x hx) 2
      rw [sq_abs] at h2
      have h3 := sq_nonneg (A₁ x)
      rw [abs_le]
      constructor <;> linarith
    have w3 := hmv Ψ _ (K₁ ^ 2 + 1) hdΨ hsq t ht
    rw [hA1] at w2
    rw [hΨ1, sub_zero] at w3
    have w4 := abs_sub_abs_le_abs_sub (A t) 1
    rw [abs_one] at w4
    have w6 : 2 * (K₁ + 1) ^ 2 = 2 * K₁ ^ 2 + 4 * K₁ + 2 := by ring
    have w7 := sq_nonneg K₁
    rw [w6]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨A, A₁, fun t ↦ st h a₁ a₂ k |t|, Ψ, ⟨hdA, fun t ht ↦ ?_, hdΨ, hcont, hevenA,
    hoddΨ, fun t ht ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_, fun t h2 h3 ↦ ?_, fun t h2 h3 ↦ ?_,
    fun t h2 h3 ↦ ?_, fun t h2 h3 ↦ ?_, fun t h2 h3 ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have key : ∀ t, 0 < t → t ∉ ({0, 1 / 2 - h, 1 / 2, 1 / 2 + h, 1 - h, 1} : Set ℝ) →
        HasDerivAt A₁ (st h a₁ a₂ k t) t :=
      fun t h2 h3 ↦ (g_deriv hh hh1 h2 h3).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds h2) fun x hx ↦ hpos x (le_of_lt hx))
    rcases lt_trichotomy t 0 with h2 | h2 | h2
    · rw [abs_of_neg h2] at ht ⊢
      have h3 := (HasDerivAt.comp t (key (-t) (by linarith) ht) (hasDerivAt_neg t)).neg
      refine (h3.congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
      change A₁ x = -A₁ (-x)
      rw [hodd, neg_neg]
    · rw [h2, abs_zero] at ht
      exact absurd (mem_insert 0 _) ht
    · rw [abs_of_pos h2] at ht ⊢
      exact key t h2 ht
  · rcases le_abs.1 ht with h2 | h2
    · rw [abs_of_nonneg (by linarith)]
      exact hout t h2
    · obtain ⟨h3, h4⟩ := hout (-t) h2
      rw [hevenA] at h3
      rw [hoddΨ, neg_eq_zero] at h4
      rw [abs_of_nonpos (by linarith)]
      exact ⟨h3, h4⟩
  · rw [abs_abs]
  · rw [abs_of_pos (by linarith), st, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · rw [abs_of_pos (by linarith), st, ite_eq_right (by linarith), ite_eq_left h3, mul_neg, hdk]
  · rw [abs_of_pos (by linarith), st, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_left h3, hdk]
  · rw [abs_of_pos (by linarith), st, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h3.le, hdk]
  · refine hcε.trans ?_
    rw [abs_of_nonneg h2, st]
    split_ifs
    · exact s1
    · rw [neg_mul_neg]
      exact s3
  · refine hcε.trans ?_
    rw [abs_of_pos (by linarith), st, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    split_ifs
    · exact s3
    · exact s2
    · exact s3
    · linarith
  · exact hbound t ht

end Confinement
