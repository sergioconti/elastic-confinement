/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Physical.Disk
import Confinement.ThreeD.KirchhoffLove

/-!
# Confinement of embedded plates

[CM], Theorem 1.2 (ii). We use the Kirchhoff-Love ansatz for the physical disks. The bounds which
show that a disk of thickness `4h` does not meet itself also show that the ansatz is injective on
the plate of thickness `2h`.
-/

open Set Metric Real
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- `PhysicalConfinement3d` in the units with `r₀ = 1`. -/
def PhysicalConfinement3dUnit : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ r : ℝ, 0 < r → r < 1 → ∃ C h₀ : ℝ, 0 < h₀ ∧
    ∀ h : ℝ, 0 < h → h < h₀ →
      ∃ ψ : ℝ³ → ℝ³, ContDiff ℝ ∞ ψ ∧ (∀ z ∈ closedPlate 1 h, ‖ψ z‖ < r) ∧
        Set.InjOn ψ (closedPlate 1 h) ∧
        (∀ z ∈ closedPlate 1 h, Function.Injective (fderiv ℝ ψ z)) ∧
        (∀ z ∈ closedPlate 1 h, distSqSO3 (grad ψ z) ≤ δ ^ 2) ∧
        energy3d 1 h (grad ψ) ≤ ENNReal.ofReal (C * h ^ 2 * log (1 / h))

theorem physicalConfinement3d_unit (hcorr : Correction) : PhysicalConfinement3dUnit := by
  intro δ hδ hδ1 r hr hr1
  obtain ⟨c, K, E, σ₀, hc, hK, hE, hσ₀, hfam⟩ := exists_family hcorr (half_pos hr) (by linarith)
    (show 0 < δ ^ 2 / 24 by positivity)
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + (4 * K / c ^ 2 + 48 * K ^ 2 / δ ^ 2) := ⟨_, rfl⟩
  have hK1 : 0 ≤ 4 * K / c ^ 2 := by positivity
  have hK2 : 0 ≤ 48 * K ^ 2 / δ ^ 2 := by positivity
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  refine ⟨12 * E * A ^ 2 + 12 * E, min (min σ₀ (exp (-1)) / A) (r / 4), by positivity,
    fun h hh hh0 ↦ ?_⟩
  have hhr : h < r / 4 := hh0.trans_le (min_le_right _ _)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = A * h := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσm : σ < min σ₀ (exp (-1)) := by
    have := hh0.trans_le (min_le_left _ _)
    rwa [lt_div_iff₀' hA0, ← hσ] at this
  have he : exp (-1) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.2 (by norm_num)
  have hσe : σ < exp (-1) := hσm.trans_le (min_le_right _ _)
  have hσ1 : σ ≤ 1 := (hσe.trans he).le
  have hhσ : h ≤ σ := hσ ▸ le_mul_of_one_le_left hh.le hA1
  have hlog : 1 ≤ log (1 / h) := by
    rw [one_div, log_inv, le_neg]
    exact (log_le_iff_le_exp hh).2 (hhσ.trans hσe.le)
  have hlogσ : log (1 / σ) ≤ log (1 / h) := by gcongr
  have hδ2 : δ ^ 2 < 1 := pow_lt_one₀ hδ.le hδ1 two_ne_zero
  obtain ⟨u, hu, hur, h1, h2, hS, hB, hs⟩ := hfam σ hσ0 hσ1
  replace hs := hs (hσm.trans_le (min_le_left _ _)).le
  have hs4 : ∀ x, strSq u x ≤ 1 / 4 := fun x ↦ (hs x).trans (by linarith)
  have hKc : 2 * (2 * h) * (K / σ) ≤ c ^ 2 := by
    calc 2 * (2 * h) * (K / σ) = 4 * K / c ^ 2 * c ^ 2 / A := by rw [hσ]; field_simp; ring
      _ ≤ A * c ^ 2 / A := by gcongr; linarith
      _ = c ^ 2 := by field_simp
  have hb : ∀ x, 12 * h ^ 2 * benSq u x ≤ δ ^ 2 := fun x ↦ by
    calc _ ≤ 12 * h ^ 2 * (4 * (K / σ) ^ 2) := by gcongr; exact benSq_le_of_norm (h2 x)
      _ = 48 * K ^ 2 / δ ^ 2 * δ ^ 2 / A ^ 2 := by rw [hσ]; field_simp; ring
      _ ≤ A ^ 2 * δ ^ 2 / A ^ 2 := by gcongr; nlinarith
      _ = δ ^ 2 := by field_simp
  have hd : ∀ z ∈ closedPlate 1 h, distSqSO3 (grad (klMap u) z) ≤ δ ^ 2 := fun z hz ↦
    distSqSO3_klMap_le_sq hu hδ hδ1 hs hb hz
  refine ⟨klMap u, contDiff_klMap hu, fun z hz ↦ ?_,
    injOn_klMap hc hs4 h1 (tangent_balls hu (by positivity) hc (by linarith) h2 h1 hKc),
    fun z hz ↦ injective_of_distSqSO3_lt ((hd z hz).trans_lt hδ2), hd,
    (energy3d_klMap_le hu hh hs4).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have h3 : |z 2| ≤ h := abs_le.2 hz.2
    linarith [norm_klMap_le (hs4 (horiz z)), hur _ hz.1]
  · calc _ ≤ 12 * (E * σ ^ 2) + 6 * h ^ 2 * (E * (1 + log (1 / σ))) := by gcongr
      _ ≤ 12 * (E * σ ^ 2) * log (1 / h) + 6 * h ^ 2 * (E * (2 * log (1 / h))) := by
          gcongr ?_ + 6 * h ^ 2 * (E * ?_)
          · exact le_mul_of_one_le_right (by positivity) hlog
          · linarith
      _ = _ := by rw [hσ]; ring

theorem physicalConfinement3d_of_correction (hcorr : Correction) : PhysicalConfinement3d := by
  intro δ hδ hδ1 η hη hη1
  obtain ⟨C, c, hc, H⟩ := physicalConfinement3d_unit hcorr δ hδ hδ1 η hη hη1
  refine ⟨C, c, hc, fun r₀ h hh hhr ↦ ?_⟩
  have hr : 0 < r₀ := pos_of_mul_pos_right (hh.trans hhr) hc.le
  obtain ⟨ψ, hψ, hψr, hinj, himm, hd, hE⟩ := H (h / r₀) (by positivity) (by rwa [div_lt_iff₀ hr])
  have hD := hψ.differentiable (by simp)
  have hm := fun z (hz : z ∈ closedPlate r₀ h) ↦ mem_closedPlate_dil hr hz
  refine ⟨dil r₀ ψ, contDiff_dil hψ,
    fun z hz ↦ mem_ball_zero_iff.2 (norm_dil_lt hr (hψr _ (hm z hz))),
    fun z hz w hw hzw ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · exact smul_right_injective _ (inv_pos.2 hr).ne'
      (hinj (hm z hz) (hm w hw) (smul_right_injective _ hr.ne' hzw))
  · rw [fderiv_dil hD hr.ne']
    exact himm _ (hm z hz)
  · rw [grad_dil hD hr.ne']
    exact hd _ (hm z hz)
  · rw [energy3d_dil hψ hr hh]
    calc _ ≤ ENNReal.ofReal (r₀ ^ 2) * ENNReal.ofReal (C * (h / r₀) ^ 2 * log (1 / (h / r₀))) := by
          gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), one_div_div]
        congr 1
        field_simp

end Confinement
