/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.IsometryMap
import Confinement.Tools.Dilation
import Confinement.Tools.Index

/-!
# Confinement of elastic sheets

[CM], Sections 2.2 and 2.3: Theorem 1.3 implies the estimate (1.4) in Theorem 1.1.
-/

open MeasureTheory Set Metric Real
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The second derivatives of `U = Y ∘ X⁻¹`, where `Z = X⁻¹`. -/
lemma benSq_comp_le {C σ α : ℝ} {f : ℝ² → ℝ} {v Z : ℝ² → ℝ²} (h : IsSmoothPair C σ α f v)
    (hZ : ContDiff ℝ ∞ Z) (hZX : ∀ q, Z (chX v q) = q) (hXZ : ∀ x, chX v (Z x) = x) (x : ℝ²) :
    benSq (fun x ↦ chY f v (Z x)) x ≤ 128 * hessSq f v (Z x) := by
  have h2 := h.hess_U_le hZ hZX hXZ x
  rw [benSq_eq]
  simp only [Fin.sum_univ_two]
  linarith [h2 0 0, h2 0 1, h2 1 0, h2 1 1]

/-- A smooth periodic map which is isometric up to an error `σ` in `L²`. -/
structure IsMap (c σ : ℝ) (U : ℝ² → ℝ³) : Prop where
  smooth : ContDiff ℝ ∞ U
  bdd : ∀ x, ‖U x‖ ≤ c
  per : ∀ x i, U (x + e i) = U x
  str : ∫⁻ x in cell, ENNReal.ofReal (strSq U x) ≤ ENNReal.ofReal (c * σ ^ 2)
  ben : ∫⁻ x in cell, ENNReal.ofReal (benSq U x) ≤ ENNReal.ofReal (c * (1 + log (1 / σ)))

/-- The map `U = Y ∘ X⁻¹`, and pointwise bounds for the integrands. -/
lemma exists_map {C : ℝ} (hC : 0 < C) : ∃ c, 0 < c ∧ ∀ σ, 0 < σ → σ ≤ 1 →
    ∀ f v, IsSmoothPair C σ 1 f v → ∃ U, IsMap c σ U ∧
      (∀ x, ∃ q, strSq U x ≤ 64 * ∑ i, ∑ j, defect f v q i j ^ 2) ∧
      ∀ x, benSq U x ≤ c / σ ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (1 + C)
  set K : ℝ := 2 * (1 + C) ^ 2 * (2 * n) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 * C + (128 * K * C + 128 * C), by positivity, fun σ hσ hσ1 f v h ↦ ?_⟩
  have hl : 0 ≤ log (1 / σ) := log_nonneg (one_le_one_div hσ hσ1)
  obtain ⟨Z, hZ, hZX, hXZ⟩ := h.exists_Z
  have hint : ∀ G : ℝ² → ℝ≥0∞, (∀ (i : Fin 2) x, G (x + e i) = G x) →
      ∫⁻ x in cell, G (Z x) ≤ ENNReal.ofReal K * ∫⁻ q in cell, G q := by
    intro G hG
    refine (h.lintegral_comp_Z_le hZX hXZ hn hG).trans (le_of_eq ?_)
    rw [← mul_assoc, hK, ENNReal.ofReal_mul (p := 2 * (1 + C) ^ 2) (by positivity),
      ENNReal.ofReal_pow (p := 2 * (n : ℝ)) (by positivity), ENNReal.ofReal_mul (p := 2) (by simp)]
    simp
  refine ⟨fun x ↦ chY f v (Z x), ⟨h.smooth_Y.comp hZ, fun x ↦ ?_, fun x i ↦ ?_, ?_, ?_⟩,
    fun x ↦ ⟨Z x, h.stretch_le hZ hXZ x⟩, fun x ↦ ?_⟩
  · refine (?_ : _ ≤ 2 * C).trans (le_add_of_nonneg_right (by positivity))
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [chY, norm_split_sq, norm_smul, mul_pow, ← norm_neg (Z x - v (Z x)), neg_sub]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (h.bdd_v (Z x)) 2
    rw [one_smul] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (h.bdd_f (Z x)) 2
    rw [sq_abs] at h2
    norm_num
    linarith [sq_nonneg C]
  · have h1 : chX v (Z x + e i) = x + e i := by
      have h2 := hXZ x
      rw [chX] at h2 ⊢
      rw [h.per_v, one_smul]
      calc _ = (1 / 2 : ℝ) • (Z x + v (Z x)) + e i := by module
        _ = _ := by rw [h2]
    have h2 : Z (x + e i) = Z x + e i := by rw [← h1, hZX]
    change chY f v (Z (x + e i)) = chY f v (Z x)
    rw [h2, chY, chY, h.per_v, one_smul, h.per_f, add_sub_add_right_eq_sub]
  · calc _ ≤ ∫⁻ x in cell, ENNReal.ofReal 64 *
          ENNReal.ofReal (∑ i, ∑ j, defect f v (Z x) i j ^ 2) := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (h.stretch_le hZ hXZ x)
      _ ≤ ENNReal.ofReal 64 * (ENNReal.ofReal K * ENNReal.ofReal (C * σ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          refine (hint (fun q ↦ ENNReal.ofReal (∑ i, ∑ j, defect f v q i j ^ 2)) fun i q ↦ by
            simp only [h.defect_periodic]).trans ?_
          gcongr
          exact h.defect_le
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ C * σ ^ 2 := by positivity
          have : 0 ≤ K * (C * σ ^ 2) := by positivity
          linarith
  · calc _ ≤ ∫⁻ x in cell, ENNReal.ofReal 128 * ENNReal.ofReal (hessSq f v (Z x)) := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (benSq_comp_le h hZ hZX hXZ x)
      _ ≤ ENNReal.ofReal 128 * (ENNReal.ofReal K * ENNReal.ofReal (C * (1 + log (1 / σ)))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          refine (hint (fun q ↦ ENNReal.ofReal (hessSq f v q)) fun i q ↦ by
            simp only [h.hessSq_periodic]).trans ?_
          gcongr
          exact h.hess_le
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ C * (1 + log (1 / σ)) := by positivity
          have : 0 ≤ K * (C * (1 + log (1 / σ))) := by positivity
          linarith
  · refine (benSq_comp_le h hZ hZX hXZ x).trans ?_
    calc _ ≤ 128 * (C / σ ^ 2) := by gcongr; exact h.hess_sup _
      _ = 128 * C / σ ^ 2 := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ 128 * K * C := by positivity
          linarith

/-- The strain is small if the defect is small. -/
lemma exists_strain_le {ε : ℝ} (hε : 0 < ε) : ∃ η, 0 < η ∧ ∀ (f : ℝ² → ℝ) (v : ℝ² → ℝ²),
    (∀ q i j, |defect f v q i j| ≤ 2 * η ^ 2) →
      ∀ q, 64 * ∑ i, ∑ j, defect f v q i j ^ 2 ≤ ε := by
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (ε / 1024) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := hη ▸ min_le_left _ _
  have hη2 : η ≤ ε / 1024 := hη ▸ min_le_right _ _
  refine ⟨η, hη0, fun f v h q ↦ ?_⟩
  have h1 : ∀ i j, defect f v q i j ^ 2 ≤ 4 * η := fun i j ↦ by
    calc _ = |defect f v q i j| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * η ^ 2) ^ 2 := by gcongr; exact h q i j
      _ = 4 * η ^ 4 := by ring
      _ ≤ 4 * η := by gcongr; exact pow_le_of_le_one hη0.le hη1 (by norm_num)
  simp only [Fin.sum_univ_two]
  linarith [h1 0 0, h1 0 1, h1 1 0, h1 1 1]

/-- The integrands of the rescaled map `l U(x / l)`. -/
lemma strSq_rescale {U : ℝ² → ℝ³} (hU : ContDiff ℝ ∞ U) {l : ℝ} (hl : 0 < l) (x : ℝ²) :
    strSq (fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x)) x = strSq U (l⁻¹ • x) := by
  rw [strSq, fderiv_rescale (hU.differentiable (by simp)) _ hl.ne']
  rfl

lemma benSq_rescale {U : ℝ² → ℝ³} (hU : ContDiff ℝ ∞ U) {l : ℝ} (hl : 0 < l) (x : ℝ²) :
    benSq (fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x)) x =
      (l ^ 2)⁻¹ * benSq U (l⁻¹ • x) := by
  simp only [benSq, fderiv_fderiv_rescale hU _ hl.ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply]
  ring

/-- The energies of the rescaled map `l U(x / l)`. -/
theorem exists_rescale_le : ∃ k : ℝ, 0 ≤ k ∧ ∀ (c σ l : ℝ) (U : ℝ² → ℝ³), 0 < c → 0 < σ → σ ≤ 1 →
    0 < l → l ≤ 1 → IsMap c σ U →
      stretching 1 (fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x)) ≤ k * (c * σ ^ 2) ∧
      bending 1 (fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x)) ≤
        (l ^ 2)⁻¹ * (k * (c * (1 + log (1 / σ)))) := by
  obtain ⟨c', hc', hball⟩ := exists_lintegral_ball_le (ContinuousLinearMap.id ℝ ℝ²)
    (by simp [ContinuousLinearMap.det])
  set k : ℝ := c'.toReal
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  refine ⟨k, hk, fun c σ l U hc hσ0 hσ1 hl0 hl1 hU ↦ ?_⟩
  have hlogσ0 : 0 ≤ log (1 / σ) := log_nonneg (one_le_one_div hσ0 hσ1)
  have hcU := hU.smooth.continuous_fderiv (by simp)
  have hcU2 := (hU.smooth.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
  have hD : ∀ x (i : Fin 2), fderiv ℝ U (x + EuclideanSpace.single i 1) = fderiv ℝ U x := by
    intro x i
    rw [← fderiv_comp_add_right]
    exact congrArg (fun g ↦ fderiv ℝ g x) (funext fun y ↦ hU.per y i)
  have hD2 : ∀ x (i : Fin 2), fderiv ℝ (fderiv ℝ U) (x + EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ U) x := by
    intro x i
    rw [← fderiv_comp_add_right]
    exact congrArg (fun g ↦ fderiv ℝ g x) (funext fun y ↦ hD y i)
  have hof : ∀ B : ℝ, c' * ENNReal.ofReal B = ENNReal.ofReal (k * B) := fun B ↦ by
    rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_toReal hc']
  have hS : stretching 1 (fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x)) ≤
      k * (c * σ ^ 2) := by
    rw [stretching_eq]
    refine integral_le_of_lintegral_le (by positivity) (fun x ↦ strSq_nonneg _ x) ?_
    calc _ = ∫⁻ x in ball (0 : ℝ²) 1, ENNReal.ofReal (strSq U (l⁻¹ • x)) :=
          lintegral_congr fun x ↦ congrArg ENNReal.ofReal (strSq_rescale hU.smooth hl0 x)
      _ ≤ c' * ∫⁻ x in cell, ENNReal.ofReal (strSq U x) := by
          refine hball l hl0 hl1 (fun x ↦ ENNReal.ofReal (strSq U x)) ?_ fun i x ↦ ?_
          · unfold strSq
            fun_prop
          · simp only [strSq, hD]
      _ ≤ _ := by
          rw [← hof]
          gcongr
          exact hU.str
  have hB : bending 1 (fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x)) ≤
      (l ^ 2)⁻¹ * (k * (c * (1 + log (1 / σ)))) := by
    rw [bending_eq]
    refine integral_le_of_lintegral_le (by positivity) (fun x ↦ benSq_nonneg _ x) ?_
    calc _ = ∫⁻ x in ball (0 : ℝ²) 1,
          ENNReal.ofReal (l ^ 2)⁻¹ * ENNReal.ofReal (benSq U (l⁻¹ • x)) := by
          refine lintegral_congr fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact congrArg ENNReal.ofReal (benSq_rescale hU.smooth hl0 x)
      _ ≤ ENNReal.ofReal (l ^ 2)⁻¹ * (c' * ∫⁻ x in cell, ENNReal.ofReal (benSq U x)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          refine hball l hl0 hl1 (fun x ↦ ENNReal.ofReal (benSq U x)) ?_ fun i x ↦ ?_
          · have h1 : Continuous (benSq U) := by unfold benSq; fun_prop
            exact h1.measurable.ennreal_ofReal
          · simp only [benSq, hD2]
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity), ← hof]
          gcongr
          exact hU.ben
  exact ⟨hS, hB⟩

/-- `FreeConfinement` in the units with `r₀ = 1`. -/
def FreeConfinementUnit : Prop :=
  ∃ C : ℝ, ∀ h r : ℝ, 0 < h → h < r → r < 1 →
    ∃ u : ℝ² → ℝ³, ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ < r) ∧
      stretching 1 u + h ^ 2 * bending 1 u ≤ C * (h ^ 2 / r ^ 2) * (1 + log (r / h))

theorem freeConfinement_unit (hsol : VonKarmanSolution) : FreeConfinementUnit := by
  obtain ⟨C, hC, hpair⟩ := exists_smooth_pair hsol
  obtain ⟨c, hc, hmap⟩ := exists_map hC
  obtain ⟨k, hk, hball⟩ := exists_rescale_le
  set a : ℝ := (1 + 2 * c)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hac : a * c < 1 := by
    rw [ha, inv_mul_lt_one₀ (by positivity)]
    linarith
  set E₀ : ℝ := stretching 1 fun _ ↦ 0
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun x ↦ sqNorm_nonneg _
  refine ⟨(2 * k * c + E₀) / a ^ 2, fun h r hh hhr hr ↦ ?_⟩
  have hr0 : 0 < r := hh.trans hhr
  have hlog : 0 ≤ log (r / h) := log_nonneg ((one_le_div hh).2 hhr.le)
  rcases le_or_gt h (a * r) with hle | hgt
  · set l := a * r with hl
    have hl0 : 0 < l := by positivity
    have hl1 : l ≤ 1 := by nlinarith
    set σ := h / l with hσ
    have hσ0 : 0 < σ := by positivity
    have hσ1 : σ ≤ 1 := (div_le_one hl0).2 hle
    obtain ⟨f, v, hp⟩ := hpair σ hσ0 hσ1
    obtain ⟨U, hU, -⟩ := hmap σ hσ0 hσ1 f v hp
    have hlogσ0 : 0 ≤ log (1 / σ) := log_nonneg (one_le_one_div hσ0 hσ1)
    obtain ⟨hS, hB⟩ := hball c σ l U hc hσ0 hσ1 hl0 hl1 hU
    refine ⟨fun x ↦ l • U (l⁻¹ • ContinuousLinearMap.id ℝ ℝ² x), ?_, fun x ↦ ?_, ?_⟩
    · have := hU.smooth
      fun_prop
    · simp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
      calc _ ≤ l * c := by gcongr; exact hU.bdd _
        _ = r * (a * c) := by rw [hl]; ring
        _ < r := mul_lt_of_lt_one_right hr0 hac
    · have hlogσ : log (1 / σ) ≤ log (r / h) := by
        have : 1 / σ = a * r / h := by rw [hσ, hl]; field_simp
        rw [this]
        refine log_le_log (by positivity) ?_
        gcongr
        exact mul_le_of_le_one_left hr0.le ha1
      have hσ2 : σ ^ 2 = h ^ 2 / (a ^ 2 * r ^ 2) := by rw [hσ, hl]; field_simp
      have hhl : h ^ 2 * (l ^ 2)⁻¹ = σ ^ 2 := by rw [hσ]; field_simp
      calc _ ≤ k * (c * σ ^ 2) + h ^ 2 * ((l ^ 2)⁻¹ * (k * (c * (1 + log (1 / σ))))) := by
            gcongr
        _ = k * c * σ ^ 2 * (2 + log (1 / σ)) := by rw [← mul_assoc (h ^ 2), hhl]; ring
        _ ≤ (2 * k * c + E₀) * (σ ^ 2 * (1 + log (r / h))) := by
            have e1 : k * c * σ ^ 2 * (2 + log (1 / σ)) ≤
              k * c * σ ^ 2 * (2 * (1 + log (r / h))) := by
                gcongr
                linarith
            have e2 : 0 ≤ E₀ * (σ ^ 2 * (1 + log (r / h))) := by positivity
            linarith
        _ = _ := by rw [hσ2]; field_simp
  · refine ⟨fun _ ↦ 0, contDiff_const, fun x ↦ by simpa using hr0, ?_⟩
    have hb0 : bending 1 (fun _ ↦ (0 : ℝ³)) = 0 := by simp [bending, sqNormHess]
    rw [hb0, mul_zero, add_zero]
    have e1 : 1 ≤ h ^ 2 / (a ^ 2 * r ^ 2) := by
      rw [one_le_div (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hgt.le 2
    have e2 : 0 ≤ 2 * k * c := by positivity
    calc E₀ ≤ (2 * k * c + E₀) * 1 := by linarith
      _ ≤ (2 * k * c + E₀) * (h ^ 2 / (a ^ 2 * r ^ 2) * (1 + log (r / h))) := by
          gcongr
          exact one_le_mul_of_one_le_of_one_le e1 (by linarith)
      _ = _ := by field_simp

theorem freeConfinement_of_solution (hsol : VonKarmanSolution) : FreeConfinement := by
  obtain ⟨C, H⟩ := freeConfinement_unit hsol
  refine ⟨C, fun η r₀ h hη hη1 hh hhr ↦ ?_⟩
  have hr : 0 < r₀ := pos_of_mul_pos_right (hh.trans hhr) hη.le
  obtain ⟨u, hu, hur, hE⟩ := H (h / r₀) η (by positivity) (by rwa [div_lt_iff₀ hr]) hη1
  refine ⟨dil r₀ u, contDiff_dil hu, fun x _ ↦ mem_ball_zero_iff.2 (norm_dil_lt hr (hur _)), ?_⟩
  rw [stretching_dil hu hr, bending_dil hu hr]
  calc _ = r₀ ^ 2 * (stretching 1 u + (h / r₀) ^ 2 * bending 1 u) := by field_simp
    _ ≤ r₀ ^ 2 * (C * ((h / r₀) ^ 2 / η ^ 2) * (1 + log (η / (h / r₀)))) := by gcongr
    _ = _ := by rw [div_div_eq_mul_div]; field_simp

end Confinement
