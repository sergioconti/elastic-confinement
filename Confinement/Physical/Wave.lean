/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# The wave

[CM], Section 2.3. We construct a smooth `1`-periodic function `w` with `|w'| ≤ k < 1`, such that
the integral `α` of `w'²` over one period is as close to `1` as we like. We take
`w(s) = arcsin(k sin(2πs)) / (2π)`.
-/

open Real Set
open scoped ContDiff

namespace Confinement

/-- A smooth periodic function `w`, with slope at most `k`, and `P' = w'²`, `P(1) - P(0) = α`. -/
structure IsWave (w P : ℝ → ℝ) (k α D : ℝ) : Prop where
  k_nonneg : 0 ≤ k
  smooth_w : ContDiff ℝ ∞ w
  smooth_P : ContDiff ℝ ∞ P
  per_w : ∀ s, w (s + 1) = w s
  per_P : ∀ s, P (s + 1) = P s + α
  bdd : ∀ s, |w s| ≤ 1
  slope : ∀ s, |deriv w s| ≤ k
  deriv_P : ∀ s, deriv P s = deriv w s ^ 2
  curv : ∀ s, |deriv (deriv w) s| ≤ D

/-- The primitive of `w'²`. -/
private lemma exists_primitive {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hp : ∀ s, w (s + 1) = w s) :
    ∃ (P : ℝ → ℝ) (α : ℝ), ContDiff ℝ ∞ P ∧ (∀ s, deriv P s = deriv w s ^ 2) ∧
      ∀ s, P (s + 1) = P s + α := by
  have hd : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.1 hw).2
  have hg : ContDiff ℝ ∞ fun s ↦ deriv w s ^ 2 := hd.pow 2
  set P : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, deriv w t ^ 2 with hP
  have h1 : ∀ s, HasDerivAt P (deriv w s ^ 2) s := fun s ↦
    hg.continuous.integral_hasStrictDerivAt 0 s |>.hasDerivAt
  have h2 : deriv P = fun s ↦ deriv w s ^ 2 := funext fun s ↦ (h1 s).deriv
  have hdp : ∀ s, deriv w (s + 1) = deriv w s := fun s ↦ by
    rw [← deriv_comp_add_const, funext hp]
  refine ⟨P, P 1, contDiff_infty_iff_deriv.2 ⟨fun s ↦ (h1 s).differentiableAt, h2 ▸ hg⟩,
    fun s ↦ (h1 s).deriv, fun s ↦ ?_⟩
  have h3 : ∀ s, HasDerivAt (fun s ↦ P (s + 1) - P s) 0 s := fun s ↦ by
    have := ((h1 (s + 1)).comp_add_const s 1).sub (h1 s)
    rw [hdp, sub_self] at this
    exact this
  have h4 := is_const_of_deriv_eq_zero (fun s ↦ (h3 s).differentiableAt) (fun s ↦ (h3 s).deriv) s 0
  have h5 : P 0 = 0 := by simp [hP]
  simp only [zero_add, h5, sub_zero] at h4
  linarith

/-- If `w` oscillates between `a` and `-a` in a period then the integral of `w'²` is at least
`8a - 1`. -/
private lemma alpha_ge {w P : ℝ → ℝ} {α a : ℝ} (hw : Differentiable ℝ w) (hP : Differentiable ℝ P)
    (hd : ∀ s, deriv P s = deriv w s ^ 2) (hp : ∀ s, P (s + 1) = P s + α)
    (h0 : w (-(1 / 4)) = -a) (h1 : w (1 / 4) = a) (h2 : w (3 / 4) = -a) : 8 * a - 1 ≤ α := by
  have m1 : Monotone fun s ↦ P s - 2 * w s + s := by
    refine monotone_of_deriv_nonneg (by fun_prop) fun s ↦ ?_
    have := (((hP s).hasDerivAt.sub ((hw s).hasDerivAt.const_mul 2)).add (hasDerivAt_id s)).deriv
    refine le_of_le_of_eq (sq_nonneg (deriv w s - 1)) (Eq.trans ?_ this.symm)
    rw [hd]
    ring
  have m2 : Monotone fun s ↦ P s + 2 * w s + s := by
    refine monotone_of_deriv_nonneg (by fun_prop) fun s ↦ ?_
    have := (((hP s).hasDerivAt.add ((hw s).hasDerivAt.const_mul 2)).add (hasDerivAt_id s)).deriv
    refine le_of_le_of_eq (sq_nonneg (deriv w s + 1)) (Eq.trans ?_ this.symm)
    rw [hd]
    ring
  have h3 := m1 (show (-(1 / 4) : ℝ) ≤ 1 / 4 by norm_num)
  have h4 := m2 (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num)
  have h5 := hp (-(1 / 4))
  norm_num at h3 h4 h5 h0 h1 h2
  rw [h0, h1] at h3
  rw [h1, h2, h5] at h4
  linarith

private lemma alpha_le {w P : ℝ → ℝ} {k α : ℝ} (hk : k < 1) (hP : Differentiable ℝ P)
    (hd : ∀ s, deriv P s = deriv w s ^ 2) (hp : ∀ s, P (s + 1) = P s + α)
    (hs : ∀ s, |deriv w s| ≤ k) : α ≤ 1 := by
  have m1 : Monotone fun s ↦ s - P s := by
    refine monotone_of_deriv_nonneg (by fun_prop) fun s ↦ ?_
    refine le_of_le_of_eq ?_ ((hasDerivAt_id s).sub (hP s).hasDerivAt).deriv.symm
    rw [hd, ← sq_abs]
    nlinarith [hs s, abs_nonneg (deriv w s)]
  have h3 := m1 (show (0 : ℝ) ≤ 0 + 1 by norm_num)
  simp only [hp] at h3
  linarith

private lemma contDiff_arcsin_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h : ∀ s, |g s| < 1) :
    ContDiff ℝ ∞ fun s ↦ arcsin (g s) :=
  contDiff_iff_contDiffAt.2 fun s ↦ ContDiffAt.comp (g := arcsin) s
    (contDiffAt_arcsin (abs_lt.1 (h s)).1.ne' (abs_lt.1 (h s)).2.ne) hg.contDiffAt

private lemma abs_mul_sin_lt {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (t : ℝ) : |k * sin t| < 1 := by
  rw [abs_mul, abs_of_nonneg hk0]
  exact (mul_le_of_le_one_right hk0 (abs_sin_le_one _)).trans_lt hk1

/-- The function `arcsin(k sin(2πs)) / (2π)`. -/
private noncomputable def wv (k s : ℝ) : ℝ := (2 * π)⁻¹ * arcsin (k * sin (2 * π * s))

private lemma smooth_wv {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) : ContDiff ℝ ∞ (wv k) :=
  contDiff_const.mul (contDiff_arcsin_comp (g := fun s ↦ k * sin (2 * π * s))
    (contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    fun _ ↦ abs_mul_sin_lt hk0 hk1 _)

private lemma deriv_wv {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (s : ℝ) : deriv (wv k) s =
    k * cos (2 * π * s) / √(1 - (k * sin (2 * π * s)) ^ 2) := by
  have hlt := abs_lt.1 (abs_mul_sin_lt hk0 hk1 (2 * π * s))
  have h1 : HasDerivAt (fun s ↦ k * sin (2 * π * s)) (k * (cos (2 * π * s) * (2 * π))) s := by
    have h2 : HasDerivAt (fun s ↦ 2 * π * s) (2 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * π)
    exact h2.sin.const_mul k
  have h3 := ((HasDerivAt.comp (h₂ := arcsin) s (hasDerivAt_arcsin hlt.1.ne' hlt.2.ne)
    h1).const_mul (2 * π)⁻¹).deriv
  refine h3.trans ?_
  have := pi_pos
  field_simp

private lemma slope_wv {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (s : ℝ) : |deriv (wv k) s| ≤ k := by
  have h1 : 0 < 1 - (k * sin (2 * π * s)) ^ 2 := by
    have := pow_lt_one₀ (abs_nonneg _) (abs_mul_sin_lt hk0 hk1 (2 * π * s)) two_ne_zero
    rw [sq_abs] at this
    linarith
  have h2 : |cos (2 * π * s)| ≤ √(1 - (k * sin (2 * π * s)) ^ 2) := by
    refine abs_le_sqrt ?_
    have h3 : k ^ 2 ≤ 1 := pow_le_one₀ hk0 hk1.le
    nlinarith [sin_sq_add_cos_sq (2 * π * s), sq_nonneg (sin (2 * π * s))]
  rw [deriv_wv hk0 hk1, abs_div, abs_mul, abs_of_nonneg hk0, abs_of_pos (sqrt_pos.2 h1),
    div_le_iff₀ (sqrt_pos.2 h1)]
  gcongr

private lemma wv_values (k : ℝ) : wv k (-(1 / 4)) = -((2 * π)⁻¹ * arcsin k) ∧
    wv k (1 / 4) = (2 * π)⁻¹ * arcsin k ∧ wv k (3 / 4) = -((2 * π)⁻¹ * arcsin k) := by
  have h34 : sin (2 * π * (3 / 4)) = -1 := by
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  have h14 : sin (2 * π * (1 / 4)) = 1 := by
    rw [show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [wv, mul_neg, sin_neg, h14, mul_neg, mul_one, arcsin_neg, mul_neg]
  · rw [wv, h14, mul_one]
  · rw [wv, h34, mul_neg, mul_one, arcsin_neg, mul_neg]

private lemma abs_wv_le (k s : ℝ) : |wv k s| ≤ 1 := by
  have hπ := pi_pos
  rw [wv, abs_mul, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (abs_le.2 ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩).trans (by linarith)

/-- The second derivative is bounded, since it is periodic. -/
private lemma exists_curv {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hp : ∀ s, w (s + 1) = w s) :
    ∃ D, ∀ s, |deriv (deriv w) s| ≤ D := by
  have hdd : Continuous (deriv (deriv w)) :=
    ((contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hw).2).2).continuous
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hdd.continuousOn
  have hddp : Function.Periodic (deriv (deriv w)) 1 := fun s ↦ by
    have h1 : ∀ s, deriv w (s + 1) = deriv w s := fun s ↦ by
      rw [← deriv_comp_add_const, funext hp]
    rw [← deriv_comp_add_const, funext h1]
  refine ⟨D, fun s ↦ ?_⟩
  obtain ⟨y, hy, hy'⟩ := hddp.exists_mem_Ico₀ one_pos s
  rw [hy']
  exact hD y ⟨hy.1, hy.2.le⟩

theorem exists_wave {m : ℝ} (hm : 0 < m) :
    ∃ w P k α D, IsWave w P k α D ∧ k < 1 ∧ |1 - α| ≤ m := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min m 1 * (π / 4) := ⟨_, rfl⟩
  have hπ := pi_pos
  have hm0 : 0 < min m 1 := lt_min hm one_pos
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ π / 4 := hδ ▸ mul_le_of_le_one_left (by positivity) (min_le_right _ _)
  obtain ⟨k, hk⟩ : ∃ k, k = cos δ := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := hk ▸ cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hk1 : k < 1 := by
    rw [hk, ← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi (le_refl _) (by linarith) hδ0
  have hark : arcsin k = π / 2 - δ := by
    rw [hk, ← sin_pi_div_two_sub, arcsin_sin (by linarith) (by linarith)]
  have hsm := smooth_wv hk0 hk1
  have hper : ∀ s, wv k (s + 1) = wv k s := fun s ↦ by
    rw [wv, wv, mul_add, mul_one, sin_add_two_pi]
  obtain ⟨P, α, hP, hPd, hPp⟩ := exists_primitive hsm hper
  obtain ⟨D, hD⟩ := exists_curv hsm hper
  obtain ⟨v1, v2, v3⟩ := wv_values k
  have hα := alpha_ge (hsm.differentiable (by simp)) (hP.differentiable (by simp)) hPd hPp v1 v2 v3
  have hα' := alpha_le hk1 (hP.differentiable (by simp)) hPd hPp (slope_wv hk0 hk1)
  refine ⟨wv k, P, k, α, D, ⟨hk0, hsm, hP, hper, hPp, abs_wv_le k, slope_wv hk0 hk1, hPd,
    hD⟩, hk1, ?_⟩
  have h1 : 8 * ((2 * π)⁻¹ * arcsin k) - 1 = 1 - min m 1 := by
    rw [hark, hδ]
    field_simp
    ring
  rw [h1] at hα
  rw [abs_of_nonneg (by linarith)]
  linarith [min_le_left m 1]

/-- The wave in [CM], Theorem 1.2 (i). It is a sine, and the integral of `w'²` over a period is
exactly `a`. The slope can be larger than one. -/
theorem exists_sin_wave {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : ∃ w P D, IsWave w P 2 a D := by
  have hπ := pi_pos
  obtain ⟨A, hA⟩ : ∃ A, A = √(2 * a) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ sqrt_nonneg _
  have hA2 : A ^ 2 = 2 * a := hA ▸ sq_sqrt (by positivity)
  have hA1 : A ≤ 2 := by nlinarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun s ↦ A / (2 * π) * sin (2 * π * s) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun s ↦ a * (s + (4 * π)⁻¹ * sin (4 * π * s)) := ⟨_, rfl⟩
  have hws : ContDiff ℝ ∞ w := by rw [hw]; fun_prop
  have hPs : ContDiff ℝ ∞ P := by rw [hP]; fun_prop
  have hlin : ∀ c s : ℝ, HasDerivAt (fun s ↦ c * s) c s := fun c s ↦ by
    simpa using (hasDerivAt_id s).const_mul c
  have hdw : ∀ s, deriv w s = A * cos (2 * π * s) := fun s ↦ by
    rw [hw, (((hlin (2 * π) s).sin).const_mul (A / (2 * π))).deriv]
    field_simp
  have hper : ∀ s, w (s + 1) = w s := fun s ↦ by
    simp only [hw]
    rw [mul_add, mul_one, sin_add_two_pi]
  obtain ⟨D, hD⟩ := exists_curv hws hper
  refine ⟨w, P, D, by norm_num, hws, hPs, hper, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, hD⟩
  · simp only [hP]
    rw [show 4 * π * (s + 1) = 4 * π * s + 2 * π + 2 * π by ring, sin_add_two_pi, sin_add_two_pi]
    ring
  · simp only [hw]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans ?_
    rw [div_le_one (by positivity)]
    linarith [pi_gt_three]
  · rw [hdw, abs_mul, abs_of_nonneg hA0]
    exact (mul_le_of_le_one_right hA0 (abs_cos_le_one _)).trans hA1
  · have h1 : HasDerivAt (fun s ↦ a * (s + (4 * π)⁻¹ * sin (4 * π * s)))
        (a * (1 + (4 * π)⁻¹ * (cos (4 * π * s) * (4 * π)))) s :=
      ((hasDerivAt_id s).add (((hlin (4 * π) s).sin).const_mul (4 * π)⁻¹)).const_mul a
    rw [hdw, hP, h1.deriv, mul_pow, hA2, show 4 * π * s = 2 * (2 * π * s) by ring, cos_two_mul]
    field_simp
    ring

end Confinement
