/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.Mollify

/-!
# The energy of a mollification on the unit cell

`WeakOsc g K C`: the function `g` is bounded by `K`, and its differences satisfy the bound proved in
`Confinement/Reduction/Differences.lean`. This class is stable under products. For `g` in this class
and `g_σ = φ_σ ⋆ g`, `0 < σ ≤ 1`, we prove on the unit cell the estimates needed for [CM], Lemma 2.2
(the proof there is different):

* `WeakOsc.lintegral_pd_mol_sq_le`: `∫ |∂ᵢ g_σ|² ≤ c (1 + log (1/σ))`;
* `WeakOsc.lintegral_cov_sq_le`: `∫ |(f g)_σ - f_σ g_σ|² ≤ c σ²`.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- `g` is bounded by `K`, and `∫ (|g(x - z) - g(x)| - |z| T)₊ ≤ C |z| / T` on the unit cell. -/
structure WeakOsc (g : ℝ² → ℝ) (K C : ℝ) : Prop where
  meas : Measurable g
  bdd : ∀ x, |g x| ≤ K
  K_pos : 0 < K
  C_nonneg : 0 ≤ C
  osc : ∀ z : ℝ², ‖z‖ ≤ 1 → ∀ T : ℝ, 0 < T →
    ∫⁻ x in cell, ENNReal.ofReal (|g (x - z) - g x| - ‖z‖ * T) ≤ ENNReal.ofReal (C * ‖z‖ / T)

namespace WeakOsc

variable {f g : ℝ² → ℝ} {K C : ℝ}

lemma locallyIntegrable (hg : WeakOsc g K C) : LocallyIntegrable g :=
  (locallyIntegrable_const K).mono hg.meas.aestronglyMeasurable
    (.of_forall fun x ↦ by simpa [abs_of_pos hg.K_pos] using hg.bdd x)

theorem mul (hf : WeakOsc f K C) (hg : WeakOsc g K C) :
    WeakOsc (fun x ↦ f x * g x) (K ^ 2) (4 * K ^ 2 * C) where
  meas := hf.meas.mul hg.meas
  bdd x := by
    rw [abs_mul, sq]
    exact mul_le_mul (hf.bdd x) (hg.bdd x) (abs_nonneg _) hf.K_pos.le
  K_pos := pow_pos hf.K_pos 2
  C_nonneg := by have := hf.C_nonneg; positivity
  osc z hz T hT := by
    have hK := hf.K_pos
    have hC := hf.C_nonneg
    have hfm := hf.meas
    have hgm := hg.meas
    have hT' : 0 < T / (2 * K) := by positivity
    calc _ ≤ ∫⁻ x in cell, ENNReal.ofReal K *
          (ENNReal.ofReal (|f (x - z) - f x| - ‖z‖ * (T / (2 * K))) +
            ENNReal.ofReal (|g (x - z) - g x| - ‖z‖ * (T / (2 * K)))) := by
          refine lintegral_mono fun x ↦ ?_
          have h1 : |f (x - z) * g (x - z) - f x * g x| ≤
              K * |f (x - z) - f x| + K * |g (x - z) - g x| := by
            rw [show f (x - z) * g (x - z) - f x * g x =
              (f (x - z) - f x) * g (x - z) + f x * (g (x - z) - g x) by ring]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, mul_comm]
            gcongr
            · exact hg.bdd _
            · exact hf.bdd _
          refine (ENNReal.ofReal_le_ofReal (q := K * ((|f (x - z) - f x| - ‖z‖ * (T / (2 * K))) +
            (|g (x - z) - g x| - ‖z‖ * (T / (2 * K))))) ?_).trans ?_
          · have : K * (‖z‖ * (T / (2 * K))) = ‖z‖ * T / 2 := by field_simp
            linarith
          · rw [ENNReal.ofReal_mul hK.le]
            gcongr
            exact ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (C * ‖z‖ / (T / (2 * K))) +
            ENNReal.ofReal (C * ‖z‖ / (T / (2 * K)))) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
          gcongr
          · exact hf.osc z hz _ hT'
          · exact hg.osc z hz _ hT'
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK.le]
          congr 1
          field_simp
          ring

/-- The differences at scale `σ`, in the form needed for the integration over the levels. -/
private lemma osc_levels (hg : WeakOsc g K C) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) {y : ℝ²}
    (hy : y ∈ ball (0 : ℝ²) 1) (t : ℝ) (ht : 0 < t) :
    ∫⁻ x in cell, ENNReal.ofReal (|g (x - σ • y) - g x| - t) ≤ ENNReal.ofReal (C * σ ^ 2 / t) := by
  have hn : ‖σ • y‖ ≤ σ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    exact mul_le_of_le_one_right hσ.le (mem_ball_zero_iff.1 hy).le
  have hC := hg.C_nonneg
  refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_).trans
    ((hg.osc (σ • y) (hn.trans hσ1) (t / σ) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  · have : ‖σ • y‖ * (t / σ) ≤ σ * (t / σ) := by gcongr
    rw [mul_div_cancel₀ _ hσ.ne'] at this
    linarith
  · rw [div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ ht.le
    calc C * ‖σ • y‖ * σ ≤ C * σ * σ := by gcongr
      _ = C * σ ^ 2 := by ring

private lemma abs_diff_le (hg : WeakOsc g K C) (x x' : ℝ²) : |g x' - g x| ≤ 2 * K := by
  refine (abs_sub _ _).trans ?_
  linarith [hg.bdd x, hg.bdd x']

lemma lintegral_diff_sq_le (hg : WeakOsc g K C) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) {y : ℝ²}
    (hy : y ∈ ball (0 : ℝ²) 1) :
    ∫⁻ x in cell, ENNReal.ofReal ((g (x - σ • y) - g x) ^ 2) ≤
      ENNReal.ofReal ((2 + 4 * C * (1 + Real.log (2 * K + 1))) *
        (σ ^ 2 * (1 + Real.log (1 / σ)))) := by
  have hK := hg.K_pos
  have hC := hg.C_nonneg
  have hgm := hg.meas
  have h := lintegral_sq_le_of_levels (μ := volume.restrict cell) (D := 2 * K + 1) (s := σ)
    (u := fun x ↦ |g (x - σ • y) - g x|) (by fun_prop) (fun _ ↦ abs_nonneg _)
    (fun x ↦ (hg.abs_diff_le _ _).trans (by linarith)) hσ (by linarith) (by positivity)
    (hg.osc_levels hσ hσ1 hy)
  simp only [sq_abs, Measure.restrict_apply_univ, volume_cell, mul_one] at h
  have hl : 0 ≤ Real.log (1 / σ) := Real.log_nonneg (one_le_one_div hσ hσ1)
  have hl2 : 0 ≤ Real.log (2 * K + 1) := Real.log_nonneg (by linarith)
  have hl3 : Real.log ((2 * K + 1) / σ) = Real.log (2 * K + 1) + Real.log (1 / σ) := by
    rw [← Real.log_mul (by positivity) (by positivity), mul_one_div]
  refine h.trans ?_
  rw [hl3, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : 0 ≤ σ ^ 2 * Real.log (1 / σ) := by positivity
  have e2 : 0 ≤ C * σ ^ 2 := by positivity
  have e3 : 0 ≤ C * σ ^ 2 * (Real.log (2 * K + 1) * Real.log (1 / σ)) := by positivity
  linarith

lemma lintegral_diff_four_le (hg : WeakOsc g K C) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) {y : ℝ²}
    (hy : y ∈ ball (0 : ℝ²) 1) :
    ∫⁻ x in cell, ENNReal.ofReal ((g (x - σ • y) - g x) ^ 4) ≤
      ENNReal.ofReal (24 * C * K ^ 2 * σ ^ 2) := by
  have hK := hg.K_pos
  have hC := hg.C_nonneg
  have hgm := hg.meas
  have h := lintegral_pow_four_le_of_levels (μ := volume.restrict cell) (D := 2 * K)
    (u := fun x ↦ |g (x - σ • y) - g x|) (by fun_prop) (fun _ ↦ abs_nonneg _)
    (fun x ↦ hg.abs_diff_le _ _) (by positivity) (by positivity) (hg.osc_levels hσ hσ1 hy)
  simp only [Even.pow_abs (by decide : Even 4)] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

/-! ### Averages over the kernel -/

private lemma sq_lintegral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) : (∫⁻ x, f x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have hpt : ∀ a b : ℝ≥0∞, 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    intro a b
    rcases eq_or_ne a ⊤ with rfl | ha
    · simp
    rcases eq_or_ne b ⊤ with rfl | hb
    · simp
    lift a to NNReal using ha
    lift b to NNReal using hb
    norm_cast
    rw [← mul_assoc]
    exact two_mul_le_add_sq a b
  have h2 : (2 : ℝ≥0∞) * (∫⁻ x, f x ∂μ) ^ 2 ≤ 2 * (μ univ * ∫⁻ x, f x ^ 2 ∂μ) := by
    calc _ = ∫⁻ x, ∫⁻ y, 2 * (f x * f y) ∂μ ∂μ := by
          simp_rw [lintegral_const_mul 2 (hf.const_mul _), lintegral_const_mul _ hf]
          rw [lintegral_const_mul 2 (by fun_prop), lintegral_mul_const _ hf, sq]
      _ ≤ ∫⁻ x, ∫⁻ y, (f x ^ 2 + f y ^ 2) ∂μ ∂μ :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt _ _
      _ = _ := by
          simp_rw [lintegral_add_left measurable_const, lintegral_const]
          rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop),
            lintegral_const]
          ring
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h2

private lemma abs_integral_le {θ a : ℝ² → ℝ} {B : ℝ} (hB : ∀ y, |θ y| ≤ B)
    (h0 : ∀ y ∉ ball (0 : ℝ²) 1, θ y = 0) :
    ENNReal.ofReal |∫ y, θ y * a y| ≤
      ENNReal.ofReal B * ∫⁻ y in ball (0 : ℝ²) 1, ENNReal.ofReal |a y| := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℝ²) 1)
    (fun y hy ↦ by rw [h0 y hy, zero_mul]), ← Real.eNorm_eq_ofReal_abs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  gcongr
  exact hB y

private lemma integrable_mul_shift {θ g : ℝ² → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hgm : Measurable g) (hg : ∀ x, |g x| ≤ K) (σ : ℝ) (x : ℝ²) :
    Integrable fun y ↦ θ y * g (x - σ • y) :=
  (hθ.integrable_of_hasCompactSupport hθc).mul_bdd (c := K)
    (hgm.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun y ↦ hg _)

/-- **The logarithm.** `∫ |∂ᵢ g_σ|² ≤ c (1 + log (1/σ))` on the unit cell. -/
theorem lintegral_pd_mol_sq_le (hg : WeakOsc g K C) (i : Fin 2) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      ∫⁻ x in cell, ENNReal.ofReal (fderiv ℝ (mol σ g) x (EuclideanSpace.single i 1) ^ 2) ≤
        c * ENNReal.ofReal (1 + Real.log (1 / σ)) := by
  obtain ⟨B, hB⟩ := (hasCompactSupport_pd_eta i).exists_bound_of_continuous (continuous_pd_eta i)
  have hgm := hg.meas
  set V : ℝ≥0∞ := volume (ball (0 : ℝ²) 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  set c₀ : ℝ := 2 + 4 * C * (1 + Real.log (2 * K + 1))
  have hc₀ : 0 ≤ c₀ := by
    have := hg.C_nonneg
    have := hg.K_pos
    have : 0 ≤ Real.log (2 * K + 1) := Real.log_nonneg (by linarith)
    positivity
  refine ⟨ENNReal.ofReal B ^ 2 * (V * (V * ENNReal.ofReal c₀)), by finiteness, fun σ hσ hσ1 ↦ ?_⟩
  have hpt : ∀ x, ENNReal.ofReal (fderiv ℝ (mol σ g) x (EuclideanSpace.single i 1) ^ 2) ≤
      ENNReal.ofReal (σ⁻¹ ^ 2) * (ENNReal.ofReal B ^ 2 *
        (V * ∫⁻ y in ball (0 : ℝ²) 1, ENNReal.ofReal ((g (x - σ • y) - g x) ^ 2))) := by
    intro x
    have h1 : fderiv ℝ (mol σ g) x (EuclideanSpace.single i 1) =
        σ⁻¹ * ∫ y, fderiv ℝ eta y (EuclideanSpace.single i 1) * (g (x - σ • y) - g x) := by
      rw [pd_mol_eq' hσ hg.locallyIntegrable]
      simp_rw [mul_sub]
      rw [integral_sub (integrable_mul_shift (continuous_pd_eta i) (hasCompactSupport_pd_eta i)
        hgm hg.bdd σ x) (((continuous_pd_eta i).integrable_of_hasCompactSupport
          (hasCompactSupport_pd_eta i)).mul_const _), integral_mul_const, integral_pd_eta]
      simp
    have h2 := abs_integral_le (a := fun y ↦ g (x - σ • y) - g x) (B := B) (fun y ↦ hB y)
      (fun y hy ↦ by rw [pd_eta_eq_zero hy]; rfl)
    rw [h1, mul_pow, ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    refine (pow_le_pow_left' h2 2).trans ?_
    rw [mul_pow]
    gcongr
    refine (sq_lintegral_le (by fun_prop)).trans (le_of_eq ?_)
    rw [Measure.restrict_apply_univ]
    simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rfl
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
  have h3 : ∫⁻ y in ball (0 : ℝ²) 1, ∫⁻ x in cell, ENNReal.ofReal ((g (x - σ • y) - g x) ^ 2) ≤
      ENNReal.ofReal (c₀ * (σ ^ 2 * (1 + Real.log (1 / σ)))) * V := by
    refine (setLIntegral_mono' measurableSet_ball fun y hy ↦
      hg.lintegral_diff_sq_le hσ hσ1 hy).trans (le_of_eq ?_)
    rw [setLIntegral_const]
  calc _ ≤ ENNReal.ofReal (σ⁻¹ ^ 2) * (ENNReal.ofReal B ^ 2 *
        (V * (ENNReal.ofReal (c₀ * (σ ^ 2 * (1 + Real.log (1 / σ)))) * V))) := by gcongr
    _ = ENNReal.ofReal B ^ 2 * (V * (V * (ENNReal.ofReal (σ⁻¹ ^ 2) *
        ENNReal.ofReal (c₀ * (σ ^ 2 * (1 + Real.log (1 / σ))))))) := by ring
    _ = _ := by
        have : σ⁻¹ ^ 2 * (c₀ * (σ ^ 2 * (1 + Real.log (1 / σ)))) =
          c₀ * (1 + Real.log (1 / σ)) := by field_simp
        rw [← ENNReal.ofReal_mul (by positivity), this, ENNReal.ofReal_mul hc₀]
        ring

private lemma integral_combination {p q r s : ℝ² → ℝ} (hp : Integrable p) (hq : Integrable q)
    (hr : Integrable r) (hs : Integrable s) (c d k : ℝ) :
    ∫ y, (p y - c * q y - d * r y + k * s y) =
      (∫ y, p y) - c * (∫ y, q y) - d * (∫ y, r y) + k * ∫ y, s y := by
  have h1 := hp.sub (hq.const_mul c)
  refine (integral_add (h1.sub (hr.const_mul d)) (hs.const_mul k)).trans ?_
  rw [integral_const_mul]
  congr 1
  refine (integral_sub h1 (hr.const_mul d)).trans ?_
  rw [integral_const_mul]
  congr 1
  refine (integral_sub hp (hq.const_mul c)).trans ?_
  rw [integral_const_mul]

/-- The mollification of a product, compared with the product of the mollifications. -/
lemma cov_eq (hf : WeakOsc f K C) (hg : WeakOsc g K C) {σ : ℝ} (hσ : 0 < σ) (x : ℝ²) :
    mol σ (fun x ↦ f x * g x) x - mol σ f x * mol σ g x =
      (∫ y, eta y * ((f (x - σ • y) - f x) * (g (x - σ • y) - g x))) -
        (∫ y, eta y * (f (x - σ • y) - f x)) * ∫ y, eta y * (g (x - σ • y) - g x) := by
  have hc := contDiff_eta.continuous
  have If := integrable_mul_shift hc hasCompactSupport_eta hf.meas hf.bdd σ x
  have Ig := integrable_mul_shift hc hasCompactSupport_eta hg.meas hg.bdd σ x
  have Ifg := integrable_mul_shift hc hasCompactSupport_eta (hf.mul hg).meas (hf.mul hg).bdd σ x
  have e1 : ∀ u : ℝ² → ℝ, Integrable (fun y ↦ eta y * u (x - σ • y)) →
      ∫ y, eta y * (u (x - σ • y) - u x) = (∫ y, eta y * u (x - σ • y)) - u x := by
    intro u hu
    simp_rw [mul_sub]
    rw [integral_sub hu (integrable_eta.mul_const _), integral_mul_const, integral_eta, one_mul]
  have e2 : ∀ y, eta y * ((f (x - σ • y) - f x) * (g (x - σ • y) - g x)) =
      eta y * (f (x - σ • y) * g (x - σ • y)) - g x * (eta y * f (x - σ • y)) -
        f x * (eta y * g (x - σ • y)) + (f x * g x) * eta y := fun y ↦ by ring
  rw [mol_eq hσ, mol_eq hσ, mol_eq hσ, e1 f If, e1 g Ig]
  simp_rw [e2]
  rw [integral_combination Ifg If Ig integrable_eta, integral_eta]
  ring

/-- `∫ |(f g)_σ - f_σ g_σ|² ≤ c σ²` on the unit cell. -/
theorem lintegral_cov_sq_le (hf : WeakOsc f K C) (hg : WeakOsc g K C) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      ∫⁻ x in cell, ENNReal.ofReal
        ((mol σ (fun x ↦ f x * g x) x - mol σ f x * mol σ g x) ^ 2) ≤
        c * ENNReal.ofReal (σ ^ 2) := by
  obtain ⟨B, hB⟩ := hasCompactSupport_eta.exists_bound_of_continuous contDiff_eta.continuous
  have hfm := hf.meas
  have hgm := hg.meas
  have hK := hf.K_pos
  have hC := hf.C_nonneg
  set V : ℝ≥0∞ := volume (ball (0 : ℝ²) 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  set D : ℝ≥0∞ := ENNReal.ofReal B + ENNReal.ofReal B ^ 2 * V
  refine ⟨D ^ 2 * (V * (V * ENNReal.ofReal (96 * C * K ^ 2))), by finiteness, fun σ hσ hσ1 ↦ ?_⟩
  have hpt : ∀ x, ENNReal.ofReal
      ((mol σ (fun x ↦ f x * g x) x - mol σ f x * mol σ g x) ^ 2) ≤ D ^ 2 *
        (V * ∫⁻ y in ball (0 : ℝ²) 1, (ENNReal.ofReal (2 * (f (x - σ • y) - f x) ^ 4) +
          ENNReal.ofReal (2 * (g (x - σ • y) - g x) ^ 4))) := by
    intro x
    set a : ℝ² → ℝ := fun y ↦ f (x - σ • y) - f x
    set b : ℝ² → ℝ := fun y ↦ g (x - σ • y) - g x
    have ham : Measurable a := by fun_prop
    have hbm : Measurable b := by fun_prop
    set P : ℝ≥0∞ := ∫⁻ y in ball (0 : ℝ²) 1, ENNReal.ofReal (a y ^ 2 + b y ^ 2)
    have hsq : ∀ u : ℝ² → ℝ, Measurable u → (∀ y, u y ^ 2 ≤ a y ^ 2 + b y ^ 2) →
        ENNReal.ofReal |∫ y, eta y * u y| ^ 2 ≤ ENNReal.ofReal B ^ 2 * V * P := by
      intro u hu hle
      refine (pow_le_pow_left' (abs_integral_le hB fun y ↦ eta_eq_zero) 2).trans ?_
      rw [mul_pow, mul_assoc]
      gcongr
      refine (sq_lintegral_le (by fun_prop)).trans ?_
      rw [Measure.restrict_apply_univ]
      gcongr
      refine lintegral_mono fun y ↦ ?_
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      exact ENNReal.ofReal_le_ofReal (hle y)
    have h1 : ENNReal.ofReal |∫ y, eta y * (a y * b y)| ≤ ENNReal.ofReal B * P := by
      refine (abs_integral_le hB fun y ↦ eta_eq_zero).trans ?_
      gcongr
      refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (a y + b y), sq_nonneg (a y - b y)]
    have h2 : ENNReal.ofReal |(∫ y, eta y * a y) * ∫ y, eta y * b y| ≤
        ENNReal.ofReal B ^ 2 * V * P := by
      rw [abs_mul]
      have ha := hsq a ham fun y ↦ by nlinarith [sq_nonneg (b y)]
      have hb := hsq b hbm fun y ↦ by nlinarith [sq_nonneg (a y)]
      rw [ENNReal.ofReal_mul (abs_nonneg _)]
      rcases le_total (ENNReal.ofReal |∫ y, eta y * a y|) (ENNReal.ofReal |∫ y, eta y * b y|)
        with h | h
      · exact (mul_le_mul_left h _).trans (by rw [← sq]; exact hb)
      · exact (mul_le_mul_right h _).trans (by rw [← sq]; exact ha)
    have h3 : ENNReal.ofReal |mol σ (fun x ↦ f x * g x) x - mol σ f x * mol σ g x| ≤ D * P := by
      rw [cov_eq hf hg hσ]
      refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans (ENNReal.ofReal_add_le.trans ?_)
      rw [add_mul]
      exact add_le_add h1 h2
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    refine (pow_le_pow_left' h3 2).trans ?_
    rw [mul_pow]
    gcongr
    refine (sq_lintegral_le (by fun_prop)).trans ?_
    rw [Measure.restrict_apply_univ]
    gcongr with y
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (a y ^ 2 - b y ^ 2)]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_lintegral_swap (by fun_prop)]
  have h4 : ∀ y ∈ ball (0 : ℝ²) 1, ∫⁻ x in cell, (ENNReal.ofReal (2 * (f (x - σ • y) - f x) ^ 4) +
      ENNReal.ofReal (2 * (g (x - σ • y) - g x) ^ 4)) ≤
      ENNReal.ofReal (96 * C * K ^ 2) * ENNReal.ofReal (σ ^ 2) := by
    intro y hy
    simp_rw [ENNReal.ofReal_mul (zero_le_two (α := ℝ))]
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop)]
    refine (add_le_add (mul_le_mul_right (hf.lintegral_diff_four_le hσ hσ1 hy) _)
      (mul_le_mul_right (hg.lintegral_diff_four_le hσ hσ1 hy) _)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc _ ≤ D ^ 2 * (V * (ENNReal.ofReal (96 * C * K ^ 2) * ENNReal.ofReal (σ ^ 2) * V)) := by
        gcongr
        refine (setLIntegral_mono' measurableSet_ball h4).trans (le_of_eq ?_)
        rw [setLIntegral_const]
    _ = _ := by ring

end WeakOsc

end Confinement
