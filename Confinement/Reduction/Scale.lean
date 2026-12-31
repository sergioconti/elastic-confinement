/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.Periodic

/-!
# Rescaled periodic functions

The integral over the unit disk of `G(L x / l)`, with `G ≥ 0` periodic and `l ≤ 1`, is bounded by
the integral of `G` over the unit cell, uniformly in `l`.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem exists_lintegral_ball_le (L : ℝ² →L[ℝ] ℝ²) (hL : L.det ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ G : ℝ² → ℝ≥0∞, Measurable G →
      (∀ (i : Fin 2) x, G (x + EuclideanSpace.single i 1) = G x) →
      ∫⁻ x in ball (0 : ℝ²) 1, G (l⁻¹ • L x) ≤ c * ∫⁻ x in cell, G x := by
  refine ⟨ENNReal.ofReal (|L.det|⁻¹ * (2 * (‖L‖ + 2)) ^ 2), by finiteness,
    fun l hl hl1 G hG hper ↦ ?_⟩
  set T : ℝ² →ₗ[ℝ] ℝ² := l⁻¹ • (L : ℝ² →ₗ[ℝ] ℝ²) with hT
  have hTd : LinearMap.det T = (l ^ 2)⁻¹ * L.det := by
    rw [hT, LinearMap.det_smul]
    simp [ContinuousLinearMap.det]
  have hTd0 : LinearMap.det T ≠ 0 := by
    rw [hTd]
    positivity
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, ‖L‖ / l < n ∧ (n : ℝ) ≤ (‖L‖ + 2) / l := by
    refine ⟨⌊‖L‖ / l⌋₊ + 1, by exact_mod_cast Nat.lt_floor_add_one _, ?_⟩
    have h1 := Nat.floor_le (a := ‖L‖ / l) (by positivity)
    have h2 : 1 ≤ 1 / l := one_le_one_div hl hl1
    have h3 : (‖L‖ + 2) / l = ‖L‖ / l + 2 * (1 / l) := by ring
    push_cast
    rw [h3]
    linarith
  set Q : Set ℝ² := {x : ℝ² | ∀ i, x i ∈ Ico (-n : ℝ) n}
  have hQ : MeasurableSet Q := by
    simp only [Q, ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage (by fun_prop)
  have hTm : Measurable T := T.continuous_of_finiteDimensional.measurable
  have hsub : ball (0 : ℝ²) 1 ⊆ T ⁻¹' Q := by
    intro x hx i
    have h1 : ‖T x‖ ≤ ‖L‖ / l := by
      have h2 : ‖T x‖ = l⁻¹ * ‖L x‖ := by
        simp [hT, norm_smul, abs_of_pos hl]
      rw [h2, div_eq_inv_mul]
      gcongr
      exact (L.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _)
        (mem_ball_zero_iff.1 hx).le)
    have h3 := abs_lt.1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (T x) i).trans h1).trans_lt hn1)
    exact ⟨h3.1.le, h3.2⟩
  calc _ ≤ ∫⁻ x in T ⁻¹' Q, G (T x) := lintegral_mono_set hsub
    _ = ENNReal.ofReal |(LinearMap.det T)⁻¹| * ∫⁻ x in Q, G x := by
        rw [← setLIntegral_map hQ hG hTm, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hTd0,
          Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ ≤ ENNReal.ofReal |(LinearMap.det T)⁻¹| * ((2 * n) ^ 2 * ∫⁻ x in cell, G x) := by
        gcongr
        exact setLIntegral_box_le (fun i ↦ .of_forall (hper i)) n
    _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        rw [show ((2 : ℝ≥0∞) * n) ^ 2 = ENNReal.ofReal ((2 * n) ^ 2) by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num)]; simp,
          ← ENNReal.ofReal_mul (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |(LinearMap.det T)⁻¹| * (2 * (n : ℝ)) ^ 2
            ≤ |(LinearMap.det T)⁻¹| * (2 * ((‖L‖ + 2) / l)) ^ 2 := by gcongr
          _ = _ := by
            rw [hTd, mul_inv, inv_inv, abs_mul, abs_of_pos (by positivity : 0 < l ^ 2), abs_inv]
            field_simp

/-- A bound for a Bochner integral from one for the lower integral. -/
theorem integral_le_of_lintegral_le {s : Set ℝ²} {g : ℝ² → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, 0 ≤ g x) (h : ∫⁻ x in s, ENNReal.ofReal (g x) ≤ ENNReal.ofReal B) :
    ∫ x in s, g x ≤ B := by
  by_cases hm : AEStronglyMeasurable g (volume.restrict s)
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hg) hm]
    exact ENNReal.toReal_le_of_le_ofReal hB h
  · rw [integral_undef fun hi ↦ hm hi.aestronglyMeasurable]
    exact hB

end Confinement
