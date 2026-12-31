/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Physical.InitialPair
import Confinement.ThreeD.KirchhoffLove

/-!
# Confinement of thin plates

[CM], Theorem 1.2 (i). The periodic pair with `α = 1` gives a periodic map `U`, and we use the
Kirchhoff-Love ansatz for `l U(x / l)` with `l = a r`. The pair is mollified at the scale
`σ = A h / l`, where `A` is chosen after the pair, so that the second derivatives are small with
respect to `1/h`.
-/

open Set Metric Real
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- `FreeConfinement3d` in the units with `r₀ = 1`. -/
def FreeConfinement3dUnit : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C c : ℝ, 0 < c ∧
    ∀ r h : ℝ, 0 < r → r < 1 → 0 < h → h < c * r →
      ∃ ψ : ℝ³ → ℝ³, ContDiff ℝ ∞ ψ ∧ (∀ z ∈ closedPlate 1 h, ‖ψ z‖ < r) ∧
        (∀ z ∈ closedPlate 1 h, distSqSO3 (grad ψ z) ≤ δ ^ 2) ∧
        energy3d 1 h (grad ψ) ≤ ENNReal.ofReal (C * (h ^ 2 / r ^ 2) * (1 + log (r / h)))

theorem freeConfinement3d_unit (hcorr : Correction) : FreeConfinement3dUnit := by
  intro δ hδ hδ1
  obtain ⟨η, hη, hstr⟩ := exists_strain_le (show 0 < δ ^ 2 / 24 by positivity)
  obtain ⟨F, V, σ₀, hex, hσ₀, hosc⟩ := exists_periodic_pair hcorr hη
  obtain ⟨C, hC, hpair⟩ := hex.exists_smooth_pair
  obtain ⟨c, hc, hmap⟩ := exists_map hC
  obtain ⟨k, hk, hball⟩ := exists_rescale_le
  obtain ⟨a, ha⟩ : ∃ a, a = (1 + 2 * c)⁻¹ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := ha ▸ inv_le_one_of_one_le₀ (by linarith)
  have hac : a * c ≤ 1 / 2 := by
    rw [ha, inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + 12 * c / δ ^ 2 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith [show 0 ≤ 12 * c / δ ^ 2 by positivity]
  have hA0 : 0 < A := by linarith
  have hAc : 12 * c ≤ A ^ 2 * δ ^ 2 := by
    calc 12 * c = 12 * c / δ ^ 2 * δ ^ 2 := by field_simp
      _ ≤ A ^ 2 * δ ^ 2 := by
          gcongr
          nlinarith
  refine ⟨k * c / a ^ 2 * (12 * A ^ 2 + 12), min (a * min σ₀ 1 / A) (1 / 4), by positivity,
    fun r h hr hr1 hh hhr ↦ ?_⟩
  have hh1 : h < 1 / 4 * r := hhr.trans_le (by gcongr; exact min_le_right _ _)
  have hh2 : A * h ≤ min σ₀ 1 * (a * r) := by
    have h1 : h ≤ a * min σ₀ 1 / A * r := hhr.le.trans (by gcongr; exact min_le_left _ _)
    calc A * h ≤ A * (a * min σ₀ 1 / A * r) := by gcongr
      _ = _ := by field_simp
  obtain ⟨l, hl⟩ : ∃ l, l = a * r := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hl1 : l ≤ 1 := hl ▸ (mul_le_of_le_one_left hr.le ha1).trans hr1.le
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = A * h / l := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσm : σ ≤ min σ₀ 1 := by rw [hσ, div_le_iff₀ hl0, hl]; exact hh2
  have hσ1 : σ ≤ 1 := hσm.trans (min_le_right _ _)
  obtain ⟨f, v, hp, -, hdef⟩ := hpair σ hσ0 hσ1
  obtain ⟨U, hU, hUs, hUb⟩ := hmap σ hσ0 hσ1 f v hp
  obtain ⟨hS, hB⟩ := hball c σ l U hc hσ0 hσ1 hl0 hl1 hU
  obtain ⟨u, hu⟩ : ∃ u : ℝ² → ℝ³, u = fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x) :=
    ⟨_, rfl⟩
  rw [← hu] at hS hB
  have husm : ContDiff ℝ ∞ u := by
    have := hU.smooth
    rw [hu]
    fun_prop
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1.le
  have hs : ∀ x, strSq u x ≤ δ ^ 2 / 24 := fun x ↦ by
    rw [hu, strSq_rescale hU.smooth hl0]
    obtain ⟨q, hq⟩ := hUs (l⁻¹ • x)
    exact hq.trans (hstr f v (hdef η (hosc σ (hσm.trans (min_le_left _ _)))) q)
  have hs4 : ∀ x, strSq u x ≤ 1 / 4 := fun x ↦ (hs x).trans (by linarith)
  have hb : ∀ x, 12 * h ^ 2 * benSq u x ≤ δ ^ 2 := fun x ↦ by
    rw [hu, benSq_rescale hU.smooth hl0]
    calc _ ≤ 12 * h ^ 2 * ((l ^ 2)⁻¹ * (c / σ ^ 2)) := by gcongr; exact hUb _
      _ = 12 * c / A ^ 2 := by rw [hσ]; field_simp
      _ ≤ _ := by rwa [div_le_iff₀' (by positivity)]
  refine ⟨klMap u, contDiff_klMap husm, fun z hz ↦ ?_,
    fun z hz ↦ distSqSO3_klMap_le_sq husm hδ hδ1 hs hb hz,
    (energy3d_klMap_le husm hh hs4).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have h1 : ‖u (horiz z)‖ ≤ l * c := by
      rw [hu]
      simp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
      gcongr
      exact hU.bdd _
    have h2 : |z 2| ≤ h := abs_le.2 hz.2
    have h3 : l * c ≤ 1 / 2 * r := by
      calc l * c = a * c * r := by rw [hl]; ring
        _ ≤ _ := by gcongr
    linarith [norm_klMap_le (hs4 (horiz z))]
  · have hlog : 0 ≤ log (r / h) := log_nonneg ((one_le_div hh).2 (by linarith))
    have hlogσ : log (1 / σ) ≤ log (r / h) := by
      refine log_le_log (by positivity) ?_
      rw [hσ, one_div_div]
      gcongr
      · exact hl ▸ mul_le_of_le_one_left hr.le ha1
      · exact le_mul_of_one_le_left hh.le hA1
    have hσ2 : σ ^ 2 = A ^ 2 / a ^ 2 * (h ^ 2 / r ^ 2) := by rw [hσ, hl]; field_simp
    have hhl : h ^ 2 * (l ^ 2)⁻¹ = 1 / a ^ 2 * (h ^ 2 / r ^ 2) := by rw [hl]; field_simp
    calc _ ≤ 12 * (k * (c * σ ^ 2)) +
          6 * h ^ 2 * ((l ^ 2)⁻¹ * (k * (c * (1 + log (1 / σ))))) := by gcongr
      _ = k * c / a ^ 2 * (h ^ 2 / r ^ 2) * (12 * A ^ 2 + 6 * (1 + log (1 / σ))) := by
          rw [mul_assoc 6, ← mul_assoc (h ^ 2), hhl, hσ2]
          ring
      _ ≤ k * c / a ^ 2 * (h ^ 2 / r ^ 2) * ((12 * A ^ 2 + 12) * (1 + log (r / h))) := by
          gcongr
          have : 0 ≤ 12 * A ^ 2 * log (r / h) := by positivity
          linarith
      _ = _ := by ring

theorem freeConfinement3d_of_correction (hcorr : Correction) : FreeConfinement3d := by
  intro δ hδ hδ1
  obtain ⟨C, c, hc, H⟩ := freeConfinement3d_unit hcorr δ hδ hδ1
  refine ⟨C, c, hc, fun η r₀ h hη hη1 hh hhr ↦ ?_⟩
  have hr : 0 < r₀ := pos_of_mul_pos_right (pos_of_mul_pos_right (hh.trans hhr) hc.le) hη.le
  obtain ⟨ψ, hψ, hψr, hd, hE⟩ := H η (h / r₀) hη hη1 (by positivity)
    (by rwa [div_lt_iff₀ hr, mul_assoc])
  have hD := hψ.differentiable (by simp)
  refine ⟨dil r₀ ψ, contDiff_dil hψ, fun z hz ↦
    mem_ball_zero_iff.2 (norm_dil_lt hr (hψr _ (mem_closedPlate_dil hr hz))), fun z hz ↦ ?_, ?_⟩
  · rw [grad_dil hD hr.ne']
    exact hd _ (mem_closedPlate_dil hr hz)
  · rw [energy3d_dil hψ hr hh]
    calc _ ≤ ENNReal.ofReal (r₀ ^ 2) *
          ENNReal.ofReal (C * ((h / r₀) ^ 2 / η ^ 2) * (1 + log (η / (h / r₀)))) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), div_div_eq_mul_div]
        congr 1
        field_simp

end Confinement
