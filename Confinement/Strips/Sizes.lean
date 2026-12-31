/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Lift

/-!
# The sizes of the pair on the right

[CM], (6.7). After the change of coordinates (6.6) and the change of gauge with the slope of
the background, the pair on the right of the crease is affine. Its slope and its skew part are at
most `C ζ u`, and its constants differ from `(u, 0)` by at most `C ζ³ u²`, where `u` is the offset
along the edge and `ζ u` bounds the other differences between the two pairs.
-/

namespace Confinement.Lift

private lemma am {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma aa {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le _ _).trans (add_le_add ha hb)

private lemma as {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub _ _).trans (add_le_add ha hb)

variable (d ν p₁ p₂ ω u u₂ h : ℝ)

/-- The skew part `ω₊` of the reduced vector, on the side `ν` of the crease. -/
noncomputable def ωp : ℝ := ω' p₁ p₂ ω u u₂ h - 2 * ν * d * P₁ p₁ u h

/-- The constant `A₊` of the reduced scalar. -/
noncomputable def Ap : ℝ := P₁ p₁ u h * D₀ u h

/-- The constants `C₊ - (u, 0)` of the reduced vector. -/
noncomputable def Cp₁ : ℝ := P₁ p₁ u h ^ 2 * D₀ u h
noncomputable def Cp₂ : ℝ :=
  (p₁ * p₂ + ω - u₂ / u * p₁ ^ 2) * D₀ u h / T₀ p₁ u h ^ 2 - 2 * ν * d * Ap p₁ u h

variable {d ν p₁ p₂ ω u u₂ h}

/-- **The reduced fields**, [CM], (6.7): on the right the scalar and the vector are affine,
with symmetric part `P ⊗ P`. Here `ν = ± 1` is the side of the crease, thus `|y| = ν y`. -/
theorem reduced (hu : u ≠ 0) (hT : T₀ p₁ u h ≠ 0) (x y : ℝ) {X' : ℝ}
    (hX : X' = X (u₂ / u) (cc u h) x y (gR d p₁ p₂ h (ν * y) x y) (vR₁ d p₁ p₂ ω u (ν * y) x y)) :
    H (cc u h) (gR d p₁ p₂ h (ν * y) x y) (vR₁ d p₁ p₂ ω u (ν * y) x y) =
    ν * d * y + (P₁ p₁ u h * X' + P₂ p₁ p₂ ω u u₂ h * y + Ap p₁ u h) ∧ vR₁ d p₁ p₂ ω u (ν * y) x y =
    P₁ p₁ u h ^ 2 * X' + (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h - ωp d ν p₁ p₂ ω u u₂ h) * y +
    (u + Cp₁ p₁ u h) ∧ Z₂ (u₂ / u) (vR₁ d p₁ p₂ ω u (ν * y) x y) (vR₂ d p₁ p₂ ω u₂ (ν * y) x y) =
    2 * ν * d * (P₁ p₁ u h * X' + P₂ p₁ p₂ ω u u₂ h * y + Ap p₁ u h) + d ^ 2 * y +
    ((P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h + ωp d ν p₁ p₂ ω u u₂ h) * X' + P₂ p₁ p₂ ω u u₂ h ^ 2 * y +
    Cp₂ d ν p₁ p₂ ω u u₂ h) := by
  obtain ⟨h2, h3⟩ := Z_right hu hT _ _ _ hX
  refine ⟨?_, ?_, ?_⟩
  · rw [H_right hu hT _ _ _ hX, Ap]
    ring
  · rw [h2, ωp, Cp₁]
    ring
  · rw [h3, ωp, Cp₂]
    ring

/-- **[CM], (6.7): the sizes.** -/
theorem sizes {ζ D : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 4)
    (hd : |d| ≤ D) (hν : |ν| = 1) (h1 : |p₁| ≤ ζ * u) (h2 : |p₂| ≤ ζ * u)
    (h3 : |ω| ≤ ζ * u) (h4 : |u₂| ≤ ζ * u) (h5 : |h| ≤ ζ * u) : 15 / 16 ≤ T₀ p₁ u h ∧
    |a' p₁ p₂ ω u u₂ h| ≤ 2 * ζ ∧ |P₁ p₁ u h| ≤ 2 * (ζ * u) ∧ |P₂ p₁ p₂ ω u u₂ h| ≤ 3 * (ζ * u) ∧
    |ωp d ν p₁ p₂ ω u u₂ h| ≤ (4 + 4 * D) * (ζ * u) ∧ |Ap p₁ u h| ≤ 2 * (ζ ^ 3 * u ^ 2) ∧
    |Cp₁ p₁ u h| ≤ ζ ^ 3 * u ^ 2 ∧ |Cp₂ d ν p₁ p₂ ω u u₂ h| ≤ (8 + 4 * D) * (ζ ^ 3 * u ^ 2) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hd
  obtain ⟨m, hm⟩ : ∃ m, m = ζ * u := ⟨_, rfl⟩
  rw [← hm] at h1 h2 h3 h4 h5 ⊢
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have m1 : m ≤ ζ := by rw [hm]; exact mul_le_of_le_one_right hζ hu1
  have m2 : m * m ≤ 1 / 4 * m := mul_le_mul_of_nonneg_right (m1.trans hζ1) m0
  have m3 : ζ * m ≤ 1 / 4 * m := mul_le_mul_of_nonneg_right hζ1 m0
  have m4 : ζ * ζ ≤ 1 / 4 * ζ := mul_le_mul_of_nonneg_right hζ1 hζ
  have m5 : ζ * m ≤ 1 / 4 * ζ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (m1.trans hζ1) hζ
  have hc : |cc u h| ≤ 2 * ζ := by
    rw [cc, abs_div, abs_mul, abs_two, abs_of_pos hu, div_le_iff₀ hu]
    rw [hm] at h5
    linarith
  have hq : |u₂ / u| ≤ ζ := by
    rw [abs_div, abs_of_pos hu, div_le_iff₀ hu, ← hm]
    exact h4
  have hD0 : |D₀ u h| ≤ ζ * m := by
    rw [D₀, abs_div, abs_of_pos hu, div_le_iff₀ hu, abs_pow]
    calc |h| ^ 2 ≤ m ^ 2 := by gcongr
      _ = _ := by rw [hm]; ring
  have hT : 15 / 16 ≤ T₀ p₁ u h := by
    have := (abs_le.1 (am hc h1)).2
    rw [T₀]
    linarith
  have hT0 : 0 < T₀ p₁ u h := by linarith
  have hw : |p₁ * p₂ - ω| ≤ 5 / 4 * m := (as (am h1 h2) h3).trans (by linarith)
  have hP1 : |P₁ p₁ u h| ≤ 2 * m := by
    rw [P₁, abs_div, abs_of_pos hT0, div_le_iff₀ hT0]
    nlinarith
  have ha : |a' p₁ p₂ ω u u₂ h| ≤ 2 * ζ := by
    have k1 := am hc h2
    have k2 := am (am hc hc) hw
    have e : a' p₁ p₂ ω u u₂ h = u₂ / u - cc u h * p₂ + cc u h * cc u h * (p₁ * p₂ - ω) / 4 := by
      rw [a']; ring
    have k3 : |cc u h * cc u h * (p₁ * p₂ - ω) / 4| ≤ 1 / 4 * ζ := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
      refine k2.trans ?_
      have : ζ * (ζ * m) ≤ 1 / 4 * (1 / 4 * ζ) := mul_le_mul hζ1 m5 (by positivity) (by norm_num)
      linarith
    rw [e]
    exact (aa (as hq k1) k3).trans (by linarith)
  have hP2 : |P₂ p₁ p₂ ω u u₂ h| ≤ 3 * m := by
    have k1 := am hc hw
    have k2 := am hP1 ha
    have k3 : |cc u h * (p₁ * p₂ - ω) / 2| ≤ 5 / 16 * m := by
      rw [abs_div, abs_two, div_le_iff₀ two_pos]
      linarith
    rw [P₂]
    exact (as (as h2 k3) k2).trans (by linarith)
  have hA : |Ap p₁ u h| ≤ 2 * (ζ ^ 3 * u ^ 2) := (am hP1 hD0).trans (le_of_eq (by rw [hm]; ring))
  have hdν : |2 * ν * d| ≤ 2 * D := by
    rw [abs_mul, abs_mul, abs_two, hν]
    linarith
  refine ⟨hT, ha, hP1, hP2, ?_, hA, ?_, ?_⟩
  · have k1 := am hP1 hP2
    have k2 := am (am hP1 hP1) ha
    have k3 := am hdν hP1
    have e : ωp d ν p₁ p₂ ω u u₂ h = P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h +
        P₁ p₁ u h * P₁ p₁ u h * a' p₁ p₂ ω u u₂ h - (p₁ * p₂ - ω) - 2 * ν * d * P₁ p₁ u h := by
      rw [ωp, ω']
      ring
    have k4 : m * m * ζ ≤ 1 / 4 * m * (1 / 4) := mul_le_mul m2 hζ1 hζ (by positivity)
    rw [e]
    exact (as (as (aa k1 k2) hw) k3).trans (by linarith)
  · have k1 := am hP1 hA
    have e : Cp₁ p₁ u h = P₁ p₁ u h * Ap p₁ u h := by
      rw [Cp₁, Ap]
      ring
    rw [e]
    have : 0 ≤ ζ ^ 3 * u ^ 2 := by positivity
    refine k1.trans ?_
    calc 2 * m * (2 * (ζ ^ 3 * u ^ 2)) = 4 * m * (ζ ^ 3 * u ^ 2) := by ring
      _ ≤ 1 * (ζ ^ 3 * u ^ 2) := by gcongr; linarith
      _ = _ := one_mul _
  · have k1 : |p₁ * p₂ + ω - u₂ / u * (p₁ * p₁)| ≤ 2 * m :=
      (as (aa (am h1 h2) h3) (am hq (am h1 h1))).trans (by
      have : ζ * (m * m) ≤ 1 / 4 * (1 / 4 * m) := mul_le_mul hζ1 m2 (by positivity) (by norm_num)
      linarith)
    have k2 : |(p₁ * p₂ + ω - u₂ / u * p₁ ^ 2) * D₀ u h / T₀ p₁ u h ^ 2| ≤ 8 * (ζ ^ 3 * u ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < T₀ p₁ u h ^ 2), div_le_iff₀ (by positivity),
        pow_two p₁]
      have hT2 : 1 / 4 ≤ T₀ p₁ u h ^ 2 := by nlinarith
      calc _ ≤ 2 * m * (ζ * m) := am k1 hD0
        _ = 8 * (ζ ^ 3 * u ^ 2) * (1 / 4) := by rw [hm]; ring
        _ ≤ _ := by gcongr
    rw [Cp₂]
    exact (as k2 (am hdν hA)).trans (le_of_eq (by ring))

end Confinement.Lift
