/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Physical.Embedding
import Confinement.Physical.InitialPair

/-!
# Confinement of physical disks

[CM], Section 2.3: Proposition 2.1 implies the upper bound in (1.3), Theorem 1.1. For given `r` we
fix the exact pair and the period `l`. The thickness enters only in the mollification scale
`σ = A h`.
-/

open MeasureTheory Set Metric Real
open scoped ENNReal ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma lintegral_ball_rescale {H : ℝ² → ℝ≥0∞} (hH : Measurable H) {l : ℝ} (hl : 0 < l)
    (hl1 : l ≤ 1) :
    ∫⁻ x in ball (0 : ℝ²) 1, H (l⁻¹ • x) ≤ ∫⁻ y in ball (0 : ℝ²) l⁻¹, H y := by
  have hm : Measurable fun x : ℝ² ↦ l⁻¹ • x := measurable_const_smul _
  have hsub : ball (0 : ℝ²) 1 ⊆ (fun x : ℝ² ↦ l⁻¹ • x) ⁻¹' ball (0 : ℝ²) l⁻¹ := fun x hx ↦ by
    rw [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl)]
    exact mul_lt_of_lt_one_right (inv_pos.2 hl) (mem_ball_zero_iff.1 hx)
  have hdet : ENNReal.ofReal |((l⁻¹) ^ Module.finrank ℝ ℝ²)⁻¹| ≤ 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (by positivity)]
    exact ENNReal.ofReal_le_one.2 (pow_le_one₀ hl.le hl1)
  calc _ ≤ ∫⁻ x in (fun x : ℝ² ↦ l⁻¹ • x) ⁻¹' ball (0 : ℝ²) l⁻¹, H (l⁻¹ • x) :=
        lintegral_mono_set hsub
    _ = ENNReal.ofReal |((l⁻¹) ^ Module.finrank ℝ ℝ²)⁻¹| * ∫⁻ y in ball (0 : ℝ²) l⁻¹, H y := by
        rw [← setLIntegral_map measurableSet_ball hH hm,
          Measure.map_addHaar_smul _ (inv_pos.2 hl).ne', Measure.restrict_smul,
          lintegral_smul_measure, smul_eq_mul]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hdet

/-- Integrals over the unit disk of functions of `X⁻¹(x / l)`. -/
private lemma exists_integral_le (C : ℝ) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (σ α : ℝ) (f : ℝ² → ℝ) (v Z : ℝ² → ℝ²), IsSmoothPair C σ α f v →
      ContDiff ℝ ∞ Z → (∀ q, Z (chX v q) = q) → (∀ x, chX v (Z x) = x) →
      ∀ (G : ℝ² → ℝ) (B : ℝ), Continuous G → (∀ (i : Fin 2) q, G (q + e i) = G q) → 0 ≤ B →
        ∫⁻ q in cell, ENNReal.ofReal (G q) ≤ ENNReal.ofReal B →
        ∀ g : ℝ² → ℝ, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ G (Z (l⁻¹ • x))) →
          ∫ x in ball 0 1, g x ≤ k * B := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * l⁻¹ + C)
  refine ⟨2 * (1 + C) ^ 2 * (2 * n) ^ 2, by positivity,
    fun σ α f v Z h hZ hZX hXZ G B hG hper hB hGB g hg0 hg ↦ ?_⟩
  refine integral_le_of_lintegral_le (by positivity) hg0 ?_
  have hbox : ∀ q, chX v q ∈ ball (0 : ℝ²) l⁻¹ → ∀ i, q i ∈ Ico (-n : ℝ) n := fun q hq i ↦ by
    have h1 := h.norm_le_X q
    have h2 := mem_ball_zero_iff.1 hq
    have h3 := abs_lt.1 ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans_lt
      (show ‖q‖ < n by linarith))
    exact ⟨h3.1.le, h3.2⟩
  calc _ ≤ ∫⁻ x in ball (0 : ℝ²) 1, ENNReal.ofReal (G (Z (l⁻¹ • x))) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hg x)
    _ ≤ ∫⁻ y in ball (0 : ℝ²) l⁻¹, ENNReal.ofReal (G (Z y)) :=
        lintegral_ball_rescale (H := fun y ↦ ENNReal.ofReal (G (Z y)))
          (hG.comp hZ.continuous).measurable.ennreal_ofReal hl hl1
    _ ≤ ENNReal.ofReal (2 * (1 + C) ^ 2) *
          ((2 * n) ^ 2 * ∫⁻ q in cell, ENNReal.ofReal (G q)) :=
        h.setLIntegral_comp_Z_le (G := fun q ↦ ENNReal.ofReal (G q)) hZX hXZ measurableSet_ball
          hbox fun i x ↦ congrArg ENNReal.ofReal (hper i x)
    _ ≤ ENNReal.ofReal (2 * (1 + C) ^ 2) * ((2 * n) ^ 2 * ENNReal.ofReal B) := by gcongr
    _ = _ := by
        rw [show ((2 : ℝ≥0∞) * n) ^ 2 = ENNReal.ofReal ((2 * n) ^ 2) by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num)]; simp,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- The family of maps with parameter `σ`, before the choice of `σ`. For small `σ` the strain is
everywhere smaller than a given `ε`. -/
lemma exists_family (hcorr : Correction) {r ε : ℝ} (hr : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ c K E σ₀ : ℝ, 0 < c ∧ 0 ≤ K ∧ 0 ≤ E ∧ 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ 1 → ∃ u : ℝ² → ℝ³,
      ContDiff ℝ ∞ u ∧ (∀ x ∈ closedBall 0 1, ‖u x‖ < r) ∧
      (∀ x y, c * ‖y - x‖ ≤ ‖u y - u x‖) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K / σ) ∧
      stretching 1 u ≤ E * σ ^ 2 ∧ bending 1 u ≤ E * (1 + log (1 / σ)) ∧
      (σ ≤ σ₀ → ∀ x, strSq u x ≤ ε) := by
  obtain ⟨η, hη, hstr⟩ := exists_strain_le hε
  obtain ⟨α, c, Λ, F, V, hc, hΛ, hα, hex, hexp, σ₀, hσ₀, hosc⟩ := exists_exact_pair hcorr
    (show 0 < r / 4 by positivity) hη
  obtain ⟨C, hC, hpair⟩ := hex.exists_smooth_pair
  obtain ⟨l, hl⟩ : ∃ l, l = r / (4 * (C + 1)) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one (by positivity)]
    linarith
  have hlC : l * (4 * (C + 1)) = r := by rw [hl]; field_simp
  obtain ⟨k, hk, hint⟩ := exists_integral_le C hl0 hl1
  have hΛ0 : 0 < 1 + Λ := by linarith
  refine ⟨c / (2 * (1 + Λ) * (1 + C)), l⁻¹ * (4 * (4 * (32 * C + 1))),
    k * (64 * C) + (l ^ 2)⁻¹ * (k * (128 * C)), σ₀, by positivity, by positivity, by positivity,
    hσ₀,
    fun σ hσ hσ1 ↦ ?_⟩
  obtain ⟨f, v, h, hlin, hdef⟩ := hpair σ hσ hσ1
  have hexp' : Expands c Λ v := fun q z ↦ by
    have h1 := hlin (fun i j ↦ z i * (![1, Λ] j * z j))
      (z 0 ^ 2 + Λ * z 1 ^ 2 - c * ‖z‖ ^ 2) (by
        filter_upwards [hexp] with q hq
        have h2 := hq z
        rw [clm_basis (fderiv ℝ V q) z] at h2
        simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h2 ⊢
        linarith) q
    rw [clm_basis (fderiv ℝ v q) z]
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1 ⊢
    linarith
  obtain ⟨Z, hZ, hZX, hXZ⟩ := h.exists_Z
  set U : ℝ² → ℝ³ := fun x ↦ chY f v (Z x) with hU
  have hUs : ContDiff ℝ ∞ U := h.smooth_Y.comp hZ
  have hlog : 0 ≤ log (1 / σ) := log_nonneg (one_le_one_div hσ hσ1)
  refine ⟨fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x), by fun_prop, fun x hx ↦ ?_,
    fun x y ↦ ?_, fun x ↦ ?_, ?_, ?_, fun hσσ x ↦ (strSq_rescale hUs hl0 x).le.trans
      ((h.stretch_le hZ hXZ _).trans (hstr f v (hdef η (hosc σ hσσ)) _))⟩
  · have h1 := h.norm_U_le hXZ hα (by linarith) (l⁻¹ • x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl0)] at h1
    have h2 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    simp only [ContinuousLinearMap.id_apply]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
    calc _ ≤ l * (r / 4 * (l⁻¹ * ‖x‖) + 2 * C) := by gcongr
      _ = r / 4 * ‖x‖ + 2 * (l * C) := by field_simp
      _ < r := by nlinarith
  · have h1 := h.chord_le hXZ hc hΛ hexp' (l⁻¹ • x) (l⁻¹ • y)
    simp only [ContinuousLinearMap.id_apply]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl0)] at h1
    calc _ = l * (c / (2 * (1 + Λ) * (1 + C)) * (l⁻¹ * ‖y - x‖)) := by field_simp
      _ ≤ _ := by gcongr
  · have h1 := h.norm_hess_U_le hσ hZ hZX hXZ (l⁻¹ • x)
    have h2 : ∀ i j : Fin 2, ‖fderiv ℝ (fderiv ℝ
        fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x)) x (e i) (e j)‖ ≤
        l⁻¹ * (4 * (32 * C + 1) / σ) := fun i j ↦ by
      rw [fderiv_fderiv_rescale hUs _ hl0.ne', norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hl0)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hl0).le
      refine le_trans ?_ h1
      have h3 := (fderiv ℝ (fderiv ℝ U) (l⁻¹ • x)).le_opNorm₂ (e i) (e j)
      have h4 : ∀ i : Fin 2, ‖(e i : ℝ²)‖ = 1 := fun i ↦ by simp [e]
      rwa [h4, h4, mul_one, mul_one] at h3
    refine (norm_le_of_basis _ fun i ↦ norm_le_of_basis _ fun j ↦ h2 i j).trans (le_of_eq ?_)
    ring
  · have h1 := hint σ α f v Z h hZ hZX hXZ (fun q ↦ 64 * ∑ i, ∑ j, defect f v q i j ^ 2)
      (64 * (C * σ ^ 2)) (by have := h.continuous_defect; fun_prop)
      (fun i q ↦ by simp only [h.defect_periodic]) (by positivity)
      (by
        simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 64 by norm_num)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact h.defect_le)
      (strSq fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x))
      (fun x ↦ by unfold strSq; positivity)
      (fun x ↦ (strSq_rescale hUs hl0 x).le.trans (h.stretch_le hZ hXZ _))
    rw [stretching_eq]
    refine h1.trans ?_
    rw [add_mul]
    refine le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right (by positivity))
  · have h1 := hint σ α f v Z h hZ hZX hXZ (fun q ↦ 128 * hessSq f v q)
      (128 * (C * (1 + log (1 / σ)))) (h.continuous_hessSq.const_mul _)
      (fun i q ↦ by simp only [h.hessSq_periodic]) (by positivity)
      (by
        simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 128 by norm_num)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact h.hess_le)
      (fun x ↦ l ^ 2 * benSq (fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x)) x)
      (fun x ↦ by unfold benSq; positivity)
      (fun x ↦ by
        rw [benSq_rescale hUs hl0, mul_inv_cancel_left₀ (by positivity)]
        exact benSq_comp_le h hZ hZX hXZ _)
    rw [integral_const_mul] at h1
    have h2 : bending 1 (fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x)) ≤
        (l ^ 2)⁻¹ * (k * (128 * (C * (1 + log (1 / σ))))) := by
      rw [bending_eq, inv_mul_eq_div, le_div_iff₀' (by positivity)]
      exact h1
    refine h2.trans ?_
    rw [add_mul]
    refine le_trans (le_of_eq (by ring)) (le_add_of_nonneg_left (by positivity))

/-- `PhysicalConfinement` in the units with `r₀ = 1`. -/
def PhysicalConfinementUnit : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
    ∃ u : ℝ² → ℝ³, IsPhysicalDisk 1 h u ∧ (∀ x ∈ closedBall 0 1, ‖u x‖ < r) ∧
      stretching 1 u ≤ C * h ^ 2 ∧ bending 1 u ≤ C * log (1 / h)

theorem physicalConfinement_unit (hcorr : Correction) : PhysicalConfinementUnit := by
  intro r hr hr1
  obtain ⟨c, K, E, _, hc, hK, hE, -, hfam⟩ := exists_family hcorr hr hr1 one_pos
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + 2 * K / c ^ 2 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith [show 0 ≤ 2 * K / c ^ 2 by positivity]
  have hA0 : 0 < A := by linarith
  refine ⟨E * A ^ 2 + 2 * E, exp (-1) / A, by positivity, fun h hh hh0 ↦ ?_⟩
  rw [lt_div_iff₀ hA0] at hh0
  have he : exp (-1) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.2 (by norm_num)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = A * h := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ ≤ 1 := by rw [hσ]; linarith
  have hhσ : h ≤ σ := hσ ▸ le_mul_of_one_le_left hh.le hA1
  have hlog : 1 ≤ log (1 / h) := by
    rw [one_div, log_inv, le_neg]
    refine (log_le_iff_le_exp hh).2 ?_
    linarith
  have hlogσ : log (1 / σ) ≤ log (1 / h) := by gcongr
  obtain ⟨u, hu, hur, h1, h2, hS, hB, -⟩ := hfam σ hσ0 hσ1
  refine ⟨u, isPhysicalDisk_of_bounds hu (by positivity) hc hh.le h2 h1 ?_, hur, hS.trans ?_,
    hB.trans ?_⟩
  · have h3 : 2 * K ≤ c ^ 2 * A := by
      rw [hA, mul_add, mul_div_cancel₀ _ (by positivity)]
      linarith [sq_nonneg c]
    calc 2 * h * (K / σ) = 2 * K / A := by rw [hσ]; field_simp
      _ ≤ c ^ 2 := by rwa [div_le_iff₀ hA0]
  · rw [hσ, mul_pow, ← mul_assoc]
    gcongr
    linarith
  · have h3 : 0 ≤ E * A ^ 2 * log (1 / h) := by positivity
    have h4 : E * (1 + log (1 / σ)) ≤ E * (2 * log (1 / h)) := by gcongr; linarith
    linarith

theorem physicalConfinement_of_correction (hcorr : Correction) : PhysicalConfinement := by
  intro η hη hη1
  obtain ⟨C, c₀, hc₀, H⟩ := physicalConfinement_unit hcorr η hη hη1
  refine ⟨C, c₀, hc₀, fun r₀ h hh hhr ↦ ?_⟩
  have hr : 0 < r₀ := pos_of_mul_pos_right (hh.trans hhr) hc₀.le
  obtain ⟨u, hu, hur, hS, hB⟩ := H (h / r₀) (by positivity) (by rwa [div_lt_iff₀ hr])
  refine ⟨dil r₀ u, hu.dil hr, fun x hx ↦
    mem_ball_zero_iff.2 (norm_dil_lt hr (hur _ (inv_smul_mem_closedBall hr hx))), ?_, ?_⟩
  · rw [stretching_dil hu.1 hr]
    calc _ ≤ r₀ ^ 2 * (C * (h / r₀) ^ 2) := by gcongr
      _ = _ := by field_simp
  · rwa [bending_dil hu.1 hr, ← one_div_div h r₀]

end Confinement
