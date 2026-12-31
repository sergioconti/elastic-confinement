/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Units
import Confinement.Regions.Rulings
import Confinement.Strips.SidedLines

/-!
# The outermost rulings of the strips of the mesh

In edge units, and in the coordinates in which the strips are constructed, the outermost rulings are
`|x| = W`, orthogonal to the edge. In the original coordinates they are still straight lines
(`Sided.left_line`, `Sided.right_line` in `Strips/SidedLines.lean`), since the change of coordinates
is affine where the pair is the one of a site. The coefficients are small, so these lines satisfy
the assumptions in `Rulings` (`exists_rulings`).
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- **The coefficients of the lines are small.** -/
lemma line_num {ζ τ u u₂ p₁ p₂ ω h d D ν : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1 / 4) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hu : |u - τ| ≤ ζ * τ) (h1 : |p₁| ≤ ζ * τ) (h2 : |p₂| ≤ ζ * τ)
    (h3 : |ω| ≤ ζ * τ) (h4 : |u₂| ≤ ζ * τ) (h5 : |h| ≤ ζ * τ) (hd : |d| ≤ D) (hν : |ν| = 1) :
    |u₂ / u - ν * Lift.cc u h * d| ≤ (2 + 3 * D) * ζ ∧
    |Lift.T₀ p₁ u h ^ 2 - 1| ≤ ζ * τ ∧ |Lift.D₀ u h| ≤ ζ * τ ∧
    |Lift.mR d p₁ p₂ ω u u₂ h ν - (u₂ / u - ν * Lift.cc u h * d)| ≤ (2 + D) * (ζ * τ) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hd
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have hzt : ζ * τ ≤ 1 / 4 * τ := by gcongr
  have hu0 : 3 / 4 * τ ≤ u := by linarith
  have up : 0 < u := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = ζ * τ := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have E1 : E ≤ 1 / 4 := by linarith
  rw [← hE] at h1 h2 h3 h4 h5 ⊢
  obtain ⟨c, hc⟩ : ∃ c, c = Lift.cc u h := ⟨_, rfl⟩
  have c3 : |c| ≤ 3 * ζ := by
    rw [hc, Lift.cc, abs_div, abs_of_pos up, div_le_iff₀ up, abs_mul, abs_two]
    have : 3 * ζ * (3 / 4 * τ) ≤ 3 * ζ * u := by gcongr
    linarith
  have c1 : |c| ≤ 3 / 4 := by linarith
  have T1 : |Lift.T₀ p₁ u h - 1| ≤ 3 / 8 * E := by
    have e : Lift.T₀ p₁ u h - 1 = -(c * p₁) / 2 := by rw [Lift.T₀, ← hc]; ring
    rw [e, abs_div, abs_neg, abs_mul, abs_two]
    have := mul_le_mul c1 h1 (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = Lift.T₀ p₁ u h - 1 := ⟨_, rfl⟩
  have eT : Lift.T₀ p₁ u h = 1 + t := by rw [ht]; ring
  rw [← ht] at T1
  rw [Lift.mR, Lift.a', Lift.D₀, ← hc, eT]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have k1 : |u₂ / u| ≤ 2 * ζ := by
      rw [abs_div, abs_of_pos up, div_le_iff₀ up]
      have : 2 * ζ * (3 / 4 * τ) ≤ 2 * ζ * u := by gcongr
      have : 0 ≤ ζ * τ := by positivity
      linarith
    have k2 : |ν * c * d| ≤ 3 * ζ * D := by
      rw [abs_mul, abs_mul, hν, one_mul]
      gcongr
    refine (abs_sub _ _).trans ((add_le_add k1 k2).trans (le_of_eq (by ring)))
  · have e : (1 + t) ^ 2 - 1 = t * (2 + t) := by ring
    have h2t : |2 + t| ≤ 5 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_two]
      linarith
    rw [e, abs_mul]
    have := mul_le_mul T1 h2t (abs_nonneg _) (by positivity)
    linarith
  · rw [abs_div, abs_of_pos up, div_le_iff₀ up, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h6 : |h| ^ 2 ≤ E ^ 2 := by gcongr
    have h7 : E ≤ u := by linarith
    calc _ ≤ E ^ 2 := h6
      _ = E * E := by ring
      _ ≤ E * u := by gcongr
  · have e : u₂ / u - c * p₂ + c ^ 2 * (p₁ * p₂ - ω) / 4 - ν * (c * d * (1 + t)) -
        (u₂ / u - ν * c * d) = -(c * p₂) + c ^ 2 / 4 * (p₁ * p₂ - ω) - ν * (c * d * t) := by ring
    have k1 : |-(c * p₂)| ≤ 3 / 4 * E := by
      rw [abs_neg, abs_mul]
      exact mul_le_mul c1 h2 (abs_nonneg _) (by norm_num)
    have k2 : |c ^ 2 / 4 * (p₁ * p₂ - ω)| ≤ 1 / 4 * (2 * E) := by
      have a1 : c ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (by linarith)
      have a2 : |p₁ * p₂ - ω| ≤ 2 * E := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        have := mul_le_mul h1 h2 (abs_nonneg _) E0
        nlinarith
      rw [abs_mul, abs_of_nonneg (by positivity)]
      gcongr
    have k3 : |ν * (c * d * t)| ≤ D * E := by
      rw [abs_mul, abs_mul, abs_mul, hν, one_mul]
      calc |c| * |d| * |t| ≤ 1 * D * (3 / 8 * E) := by gcongr; linarith
        _ ≤ D * E := by nlinarith [mul_nonneg hD E0]
    rw [e]
    refine (abs_sub _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) k3).trans ?_)
    linarith

end Confinement
