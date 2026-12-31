/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# Integration over the levels

A nonnegative function `u ≤ D` with `∫ (u - t)₊ ≤ A / t` for all `t > 0` satisfies
`∫ u² ≤ 2 s² μ(X) + 4 A log (D / s)` and `∫ u⁴ ≤ 6 A D²`. This is the only place where the logarithm
appears.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Confinement

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma lintegral_levels {u : X → ℝ} {A s D : ℝ} {w : ℝ → ℝ} [SFinite μ]
    (hu : Measurable u) (hw : Measurable w)
    (hA : ∀ t, 0 < t → ∫⁻ x, ENNReal.ofReal (u x - t) ∂μ ≤ ENNReal.ofReal (A / t)) (hs : 0 ≤ s) :
    ∫⁻ x, (∫⁻ t in Ioc s D, ENNReal.ofReal (w t) * ENNReal.ofReal (u x - t)) ∂μ ≤
      ∫⁻ t in Ioc s D, ENNReal.ofReal (w t) * ENNReal.ofReal (A / t) := by
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  gcongr
  exact hA t (hs.trans_lt ht.1)

/-- The inner integral over the levels, for a continuous weight. -/
private lemma le_levels {v s D : ℝ} {w : ℝ → ℝ} (hw : Continuous w) (hw0 : ∀ t, s ≤ t → 0 ≤ w t)
    (hsv : s ≤ v) (hvD : v ≤ D) :
    ENNReal.ofReal (∫ t in s..v, w t * (v - t)) ≤
      ∫⁻ t in Ioc s D, ENNReal.ofReal (w t) * ENNReal.ofReal (v - t) := by
  rw [intervalIntegral.integral_of_le hsv, ofReal_integral_eq_lintegral_ofReal]
  · refine (lintegral_mono_set (Ioc_subset_Ioc_right hvD)).trans' ?_
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    rw [ENNReal.ofReal_mul (hw0 t ht.1.le)]
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦ ?_)
    exact mul_nonneg (hw0 t ht.1.le) (sub_nonneg.2 ht.2)

theorem lintegral_sq_le_of_levels {u : X → ℝ} {A s D : ℝ} [SFinite μ] (hu : Measurable u)
    (h0 : ∀ x, 0 ≤ u x) (hD : ∀ x, u x ≤ D) (hs : 0 < s) (hsD : s ≤ D) (hA0 : 0 ≤ A)
    (hA : ∀ t, 0 < t → ∫⁻ x, ENNReal.ofReal (u x - t) ∂μ ≤ ENNReal.ofReal (A / t)) :
    ∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * s ^ 2) * μ univ + ENNReal.ofReal (4 * A * Real.log (D / s)) := by
  have hpt : ∀ x, ENNReal.ofReal (u x ^ 2) ≤ ENNReal.ofReal (2 * s ^ 2) +
      ∫⁻ t in Ioc s D, ENNReal.ofReal 4 * ENNReal.ofReal (u x - t) := by
    intro x
    rcases le_total (u x) s with h | h
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [h0 x]
    · have h2 := le_levels (w := fun _ ↦ 4) continuous_const (fun _ _ ↦ by norm_num) h (hD x)
      refine le_trans ?_ (add_le_add_right h2 _)
      have : ∫ t in s..u x, 4 * (u x - t) = 2 * (u x - s) ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp)]
        simp
        ring
      rw [this, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg (u x - 2 * s)]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const]
  gcongr
  refine (lintegral_levels (w := fun _ ↦ 4) hu measurable_const hA hs.le).trans ?_
  have hint : IntervalIntegrable (fun t ↦ 4 * (A / t)) volume s D := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hsD]
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
      fun t ht ↦ (hs.trans_le ht.1).ne')
  have : ∫ t in s..D, 4 * (A / t) = 4 * A * Real.log (D / s) := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hs (hs.trans_le hsD), div_eq_mul_inv]
    ring
  rw [← this, intervalIntegral.integral_of_le hsD, ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsD).1 hint)]
  · refine lintegral_mono fun t ↦ ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦ ?_)
    have := hs.trans ht.1
    change 0 ≤ 4 * (A / t)
    positivity

theorem lintegral_pow_four_le_of_levels {u : X → ℝ} {A D : ℝ} [SFinite μ] (hu : Measurable u)
    (h0 : ∀ x, 0 ≤ u x) (hD : ∀ x, u x ≤ D) (hD0 : 0 ≤ D) (hA0 : 0 ≤ A)
    (hA : ∀ t, 0 < t → ∫⁻ x, ENNReal.ofReal (u x - t) ∂μ ≤ ENNReal.ofReal (A / t)) :
    ∫⁻ x, ENNReal.ofReal (u x ^ 4) ∂μ ≤ ENNReal.ofReal (6 * A * D ^ 2) := by
  have hpt : ∀ x, ENNReal.ofReal (u x ^ 4) ≤
      ∫⁻ t in Ioc 0 D, ENNReal.ofReal (12 * t ^ 2) * ENNReal.ofReal (u x - t) := by
    intro x
    have h2 := le_levels (w := fun t ↦ 12 * t ^ 2) (by fun_prop) (fun _ _ ↦ by positivity)
      (h0 x) (hD x)
    refine le_trans (le_of_eq ?_) h2
    have : ∫ t in 0..u x, 12 * t ^ 2 * (u x - t) = u x ^ 4 := by
      have h3 : ∀ t, 12 * t ^ 2 * (u x - t) = 12 * u x * t ^ 2 - 12 * t ^ 3 := fun t ↦ by ring
      simp_rw [h3]
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      norm_num
      ring
    rw [this]
  refine (lintegral_mono hpt).trans ((lintegral_levels (w := fun t ↦ 12 * t ^ 2) hu
    (by fun_prop) hA le_rfl).trans ?_)
  have : ∫ t in 0..D, 12 * A * t = 6 * A * D ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [← this, intervalIntegral.integral_of_le hD0, ofReal_integral_eq_lintegral_ofReal
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)]
  · refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have := ht.1.ne'
    field_simp
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦ ?_)
    have := ht.1
    change 0 ≤ 12 * A * t
    positivity

end Confinement
