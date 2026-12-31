/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Tools.Index
import LogConfinement.ThreeD.StatementBridge
import Sobolev.Scaling

/-!
# The lower bound for confined plates

The lower bound in three dimensions is the theorem on confined sheets by S. Conti and P. Dondl,
`LogConfinementThreeD.confinedSheet3d` in the library `logconfinement`. There the plate has radius
`1` and thickness `h`, here it has thickness `2h`. So we rescale, and restrict the map to the
smaller plate `D × (-h/2, h/2)`. This changes the constant by a factor `2`, and it gives the
estimate for all `h ≤ r₀`.
-/

open MeasureTheory Set Metric Real
open scoped ENNReal Matrix

namespace Confinement

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma preimage_plate {r₀ : ℝ} (hr : 0 < r₀) (h : ℝ) :
    Sobolev.affMap (d := 3) 0 r₀ ⁻¹' plate r₀ (h / 2) = LogConfinementThreeD.cyl 1 (h / r₀) := by
  ext z
  have h1 : horiz (r₀ • z) = r₀ • LogConfinementThreeD.horiz z := by
    ext i
    fin_cases i <;> simp [horiz, LogConfinementThreeD.horiz]
  simp only [Sobolev.affMap, plate, LogConfinementThreeD.cyl, mem_preimage, mem_ofPred_eq, h1,
    mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, mem_Ioo, zero_add, PiLp.smul_apply,
    smul_eq_mul]
  have h2 : h / r₀ / 2 = h / 2 / r₀ := by ring
  rw [h2, ← neg_div r₀ (h / 2), div_lt_iff₀' hr, lt_div_iff₀' hr]
  exact and_congr_left fun _ ↦ mul_lt_iff_lt_one_right hr

/-- The scaling of the energy. The right-hand side is the energy per unit thickness of the plate
`D × (-h/2, h/2)`. -/
private lemma energy3d_dil_half {r₀ h : ℝ} (hr : 0 < r₀) (hh : 0 < h)
    (G : ℝ³ → Matrix (Fin 3) (Fin 3) ℝ) :
    ENNReal.ofReal (r₀ ^ 2) * LogConfinementThreeD.energy3d (h / r₀)
      (fun α k z ↦ G (0 + r₀ • z) α k) =
    ENNReal.ofReal h⁻¹ * ∫⁻ z in plate r₀ (h / 2), ENNReal.ofReal (distSqSO3 (G z)) := by
  let g : ℝ³ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    (sInf {d | ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧
      d = ∑ α, ∑ k, (G z α k - R α k) ^ 2})
  have hT := Sobolev.affMap_measurableEmbedding (d := 3) (x₀ := 0) hr
  have h1 : LogConfinementThreeD.energy3d (h / r₀) (fun α k z ↦ G (0 + r₀ • z) α k) =
      ENNReal.ofReal (h / r₀)⁻¹ *
        ∫⁻ z in LogConfinementThreeD.cyl 1 (h / r₀), g (Sobolev.affMap 0 r₀ z) := rfl
  simp_rw [distSqSO3_eq]
  change _ = ENNReal.ofReal h⁻¹ * ∫⁻ z in plate r₀ (h / 2), g z
  rw [h1, ← preimage_plate hr, ← hT.lintegral_map, ← hT.restrict_map,
    Sobolev.affMap_map_volume hr, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), finrank_euclideanSpace, Fintype.card_fin,
    abs_of_pos (by positivity)]
  congr 2
  field_simp

private lemma plate_subset {r₀ h : ℝ} (hh : 0 < h) : plate r₀ (h / 2) ⊆ plate r₀ h :=
  fun _ hz ↦ ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩

private lemma isOpen_plate (r₀ h : ℝ) : IsOpen (plate r₀ h) := by
  have h1 : Continuous horiz := by unfold horiz; fun_prop
  exact (isOpen_ball.preimage h1).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : ℝ³ ↦ z 2))

/-- The restriction to the plate `D × (-h/2, h/2)`. -/
private lemma IsW12Plate.half {r₀ h : ℝ} (hh : 0 < h) {ψ : ℝ³ → ℝ³}
    {G : ℝ³ → Matrix (Fin 3) (Fin 3) ℝ} (hψ : IsW12Plate r₀ h ψ G) :
    IsW12Plate r₀ (h / 2) ψ G := by
  have hs := Measure.restrict_mono_set volume (plate_subset (r₀ := r₀) hh)
  exact ⟨fun α k ↦ DeGiorgi.HasWeakPartialDeriv.restrict (isOpen_plate _ _) (plate_subset hh)
    (hψ.grad α k), fun α ↦ (hψ.memLp α).mono_measure hs,
    fun α k ↦ (hψ.grad_L2 α k).mono_measure hs⟩

/-- The scaling of Sobolev maps. -/
private lemma IsW12Plate.dil {r₀ h : ℝ} (hr : 0 < r₀) {ψ : ℝ³ → ℝ³}
    {G : ℝ³ → Matrix (Fin 3) (Fin 3) ℝ} (hψ : IsW12Plate r₀ (h / 2) ψ G) :
    LogConfinementThreeD.IsW12Cyl (h / r₀) (fun z ↦ r₀⁻¹ • ψ (0 + r₀ • z))
      (fun α k z ↦ G (0 + r₀ • z) α k) := by
  have hb := preimage_plate hr h
  refine ⟨fun α k ↦ ?_, fun α ↦ ?_, fun α k ↦ ?_⟩
  · have h1 := Sobolev.HasWeakPartialDeriv.comp_affine (d := 3) (x₀ := 0) hr (hψ.grad α k)
    rw [hb] at h1
    intro φ p1 p2 p3
    have h2 := congrArg (fun t ↦ r₀⁻¹ * t) (h1 φ p1 p2 p3)
    simp only [mul_neg, ← integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at h2
    exact h2
  · have h1 := Sobolev.MemLp.comp_affMap (d := 3) (x₀ := 0) hr (hψ.memLp α)
    rw [hb] at h1
    exact h1.const_mul r₀⁻¹
  · have h1 := Sobolev.MemLp.comp_affMap (d := 3) (x₀ := 0) hr (hψ.grad_L2 α k)
    rwa [hb] at h1

/-- **The lower bound in three dimensions**, from the theorem of S. Conti and P. Dondl. -/
theorem confinementLowerBound3d_of_logConfinement
    (hLC : LogConfinementThreeD.ConfinedSheet3d) : ConfinementLowerBound3d := by
  intro η h0 h1
  obtain ⟨c, hc, hLC⟩ := hLC η h0 h1
  refine ⟨c / 2, by positivity, fun r₀ h hh hr ψ G hψ hb ↦ ?_⟩
  have hr0 : 0 < r₀ := hh.trans_le hr
  have hT := Sobolev.affMap_measurableEmbedding (d := 3) (x₀ := 0) hr0
  have hb' : ∀ᵐ z, Sobolev.affMap 0 r₀ z ∈ plate r₀ h →
      ψ (Sobolev.affMap 0 r₀ z) ∈ closedBall 0 (η * r₀) := by
    refine ae_of_ae_map hT.measurable.aemeasurable 
      (p := fun z ↦ z ∈ plate r₀ h → ψ z ∈ closedBall 0 (η * r₀)) ?_
    rw [Sobolev.affMap_map_volume hr0]
    exact Measure.ae_smul_measure hb _
  have h2 := hLC (h / r₀) (by positivity) ((div_le_one hr0).2 hr) _ _ ((hψ.half hh).dil hr0) (by
    filter_upwards [hb'] with z hz hz'
    rw [← preimage_plate hr0] at hz'
    have h3 := mem_closedBall_zero_iff.1 (hz (plate_subset hh hz'))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le), inv_mul_le_iff₀ hr0, mul_comm]
    exact h3)
  have h4 : ENNReal.ofReal (c / 2 * h ^ 2 * log (r₀ / h)) = ENNReal.ofReal (r₀ ^ 2 / 2) *
      ENNReal.ofReal (c * (h / r₀) ^ 2 * log (1 / (h / r₀))) := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_div]
    congr 1
    field_simp
  have h5 : ENNReal.ofReal (r₀ ^ 2 / 2) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (r₀ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have h6 : ENNReal.ofReal (2 * h)⁻¹ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal h⁻¹ := by
    rw [← ENNReal.ofReal_mul (by norm_num), mul_inv, one_div]
  rw [h4, h5, mul_assoc (ENNReal.ofReal (1 / 2)), energy3d, h6, mul_assoc (ENNReal.ofReal (1 / 2))]
  refine mul_le_mul_right ((mul_le_mul_right h2 _).trans ?_) _
  rw [energy3d_dil_half hr0 hh]
  exact mul_le_mul_right (lintegral_mono_set (plate_subset hh)) _

end Confinement
