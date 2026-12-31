/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.Periodic
import Sobolev.SecondOrder

/-!
# Differences of a function with derivatives in weak `L²`

Let `g` be periodic, with weak partial derivatives `hⱼ` such that `∫ (|hⱼ| - T)₊ ≤ C / T` on the
unit square, for all `T > 0`. This is a form of the weak `L²` bound. For `|z| ≤ 1`, `T > 0`, then
`∫ (|g(x - z) - g(x)| - |z| T)₊ dx ≤ C' |z| / T` on the unit square.
-/

open MeasureTheory Set Filter Topology DeGiorgi Sobolev
open scoped ENNReal Convolution

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Weak partial derivatives of a periodic function are periodic almost everywhere. -/
theorem ae_periodic_of_hasWeakPartialDeriv {g h : ℝ² → ℝ} {j : Fin 2} {v : ℝ²}
    (hh : LocallyIntegrable h) (hw : DeGiorgi.HasWeakPartialDeriv j h g univ)
    (hg : ∀ x, g (x + v) = g x) : ∀ᵐ x, h (x + v) = h x := by
  have h2 : DeGiorgi.HasWeakPartialDeriv j (fun x ↦ h (x + v)) g univ := by
    intro φ hφ hφc _
    have hs : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ φ (x - v) := hφ.comp (contDiff_id.sub contDiff_const)
    have hsc : HasCompactSupport fun x ↦ φ (x - v) :=
      hφc.comp_homeomorph (Homeomorph.subRight v)
    have h3 := hw (fun x ↦ φ (x - v)) hs hsc (subset_univ _)
    simp only [Measure.restrict_univ] at h3 ⊢
    rw [← integral_add_right_eq_self _ v, ← integral_add_right_eq_self (fun x ↦ h x * _) v] at h3
    have h4 : ∀ x, fderiv ℝ (fun x ↦ φ (x - v)) (x + v) = fderiv ℝ φ x := fun x ↦ by
      simpa using fderiv_comp_sub (𝕜 := ℝ) (f := φ) (x := x + v) v
    simpa only [hg, h4, add_sub_cancel_right] using h3
  have hh2 : LocallyIntegrable fun x ↦ h (x + v) := by
    have := (measurePreserving_add_right (volume : Measure ℝ²) v)
    intro x
    obtain ⟨s, hs, hi⟩ := hh (x + v)
    have hc : Continuous fun y : ℝ² ↦ y + v := by fun_prop
    refine ⟨(fun y ↦ y + v) ⁻¹' s, hc.continuousAt hs, ?_⟩
    exact (this.integrableOn_comp_preimage (Homeomorph.addRight v).measurableEmbedding).2 hi
  have := DeGiorgi.HasWeakPartialDeriv.ae_eq isOpen_univ h2 hw (by simpa using hh2)
    (by simpa using hh)
  rw [Measure.restrict_univ] at this
  exact this

/-- Pointwise bound for the difference of a smooth function. -/
private lemma diff_le {G : ℝ² → ℝ} (hG : ContDiff ℝ 1 G) (x z : ℝ²) :
    ENNReal.ofReal |G (x - z) - G x| ≤ ENNReal.ofReal ‖z‖ *
      ∫⁻ t in Ioc (0 : ℝ) 1, ∑ j, ENNReal.ofReal |fderiv ℝ G (x - t • z)
        (EuclideanSpace.single j 1)| := by
  have hc : Continuous fun t : ℝ ↦ fderiv ℝ G (x - t • z) z := by
    have := hG.continuous_fderiv (by simp)
    fun_prop
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ G (x - t • z)) (-fderiv ℝ G (x - t • z) z) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ x - t • z) (-z) t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_sub x
    have h2 := ((hG.differentiable (by simp)) (x - t • z)).hasFDerivAt.comp_hasDerivAt t h1
    rw [map_neg] at h2
    exact h2
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ ↦ hd t) (hc.neg.intervalIntegrable _ _)
  simp only [one_smul, zero_smul, sub_zero] at h2
  rw [← h2, ← Real.eNorm_eq_ofReal_abs, intervalIntegral.integral_of_le zero_le_one]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t ↦ ?_
  rw [eNorm_neg, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set A := fderiv ℝ G (x - t • z)
  have hz : z = ∑ j, z j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hz, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z j) (abs_nonneg _)

private lemma conv_le {φ h : ℝ² → ℝ} (hφ : ∀ y, 0 ≤ φ y) (p : ℝ²) :
    ENNReal.ofReal |(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) p| ≤
      ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal |h (p - y)| := by
  rw [← Real.eNorm_eq_ofReal_abs, convolution]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun y ↦ ?_))
  rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs,
    Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ y)]

/-- The gradient of a mollification, above and below the level `T`. -/
private lemma grad_le {g : ℝ² → ℝ} {h : Fin 2 → ℝ² → ℝ}
    (hg : LocallyIntegrable g) (hm : ∀ j, Measurable (h j))
    (hw : ∀ j, DeGiorgi.HasWeakPartialDeriv j (h j) g univ)
    {φ : ℝ² → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y)
    (hφ1 : ∫⁻ y, ENNReal.ofReal (φ y) = 1) {T : ℝ} (hT : 0 < T) (p : ℝ²) :
    ∑ j, ENNReal.ofReal |fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) p
        (EuclideanSpace.single j 1)| ≤
      ENNReal.ofReal T +
        ∫⁻ y, ENNReal.ofReal (φ y) * ∑ j, ENNReal.ofReal (|h j (p - y)| - T / 2) := by
  have hφm : Measurable φ := hφ.continuous.measurable
  calc _ ≤ ∑ j, ∫⁻ y, ENNReal.ofReal (φ y) * ENNReal.ofReal |h j (p - y)| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have := congrFun (pdC_convolution_eq_of_hasWeakPartialDeriv hφ hφc hg (hw j)) p
        rw [pdC_apply] at this
        rw [this]
        exact conv_le hφ0 p
    _ = ∫⁻ y, ENNReal.ofReal (φ y) * ∑ j, ENNReal.ofReal |h j (p - y)| := by
        rw [← lintegral_finsetSum _ fun j _ ↦ by fun_prop]
        simp_rw [Finset.mul_sum]
    _ ≤ ∫⁻ y, (ENNReal.ofReal (φ y) * ENNReal.ofReal T +
          ENNReal.ofReal (φ y) * ∑ j, ENNReal.ofReal (|h j (p - y)| - T / 2)) := by
        refine lintegral_mono fun y ↦ ?_
        rw [← mul_add]
        gcongr
        have h1 : ∀ j, ENNReal.ofReal |h j (p - y)| ≤
            ENNReal.ofReal (T / 2) + ENNReal.ofReal (|h j (p - y)| - T / 2) := fun j ↦ by
          refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans ENNReal.ofReal_add_le
          ring
        refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    _ = _ := by
        rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop), hφ1, one_mul]

/-- Integration of the averages over the cell, for a periodic function `w`. -/
private lemma average_le {φ w : ℝ² → ℝ≥0∞} {B : ℝ≥0∞} (hφ : Measurable φ) (hwm : Measurable w)
    (hφ1 : ∫⁻ y, φ y = 1) (hφs : ∀ y, φ y ≠ 0 → ‖y‖ ≤ 1)
    (hwper : ∀ i : Fin 2, ∀ᵐ x, w (x + EuclideanSpace.single i 1) = w x)
    (hwB : ∫⁻ x in cell, w x ≤ B) {z : ℝ²} (hz : ‖z‖ ≤ 1) :
    ∫⁻ x in cell, ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, φ y * w (x - t • z - y) ≤ 36 * B := by
  have hz2 : ∀ t ∈ Ioc (0 : ℝ) 1, ‖t • z‖ ≤ 1 := fun t ht ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    nlinarith [ht.1, ht.2, norm_nonneg z]
  rw [lintegral_lintegral_swap (by fun_prop)]
  calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, 36 * B := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        rw [lintegral_lintegral_swap (by fun_prop)]
        calc _ ≤ ∫⁻ y, φ y * (36 * B) := by
              refine lintegral_mono fun y ↦ ?_
              rw [lintegral_const_mul _ (by fun_prop)]
              by_cases hy : φ y = 0
              · simp [hy]
              · gcongr
                simp only [sub_sub]
                refine (setLIntegral_cell_sub_le hwper ?_).trans (by gcongr)
                exact (norm_add_le _ _).trans (by linarith [hz2 t ht, hφs y hy])
          _ = 36 * B := by rw [lintegral_mul_const _ hφ, hφ1, one_mul]
    _ = 36 * B := by simp

/-- The estimate for one mollification of `g`. -/
private lemma smooth_diff_le {g : ℝ² → ℝ} {h : Fin 2 → ℝ² → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hg : LocallyIntegrable g) (hm : ∀ j, Measurable (h j))
    (hw : ∀ j, DeGiorgi.HasWeakPartialDeriv j (h j) g univ)
    (hper : ∀ i j, ∀ᵐ x, h j (x + EuclideanSpace.single i 1) = h j x)
    (hC : ∀ j T, 0 < T → ∫⁻ x in cell, ENNReal.ofReal (|h j x| - T) ≤ ENNReal.ofReal (C / T))
    {φ : ℝ² → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (hφ0 : ∀ y, 0 ≤ φ y)
    (hφ1 : ∫⁻ y, ENNReal.ofReal (φ y) = 1) (hφs : ∀ y, φ y ≠ 0 → ‖y‖ ≤ 1)
    {z : ℝ²} (hz : ‖z‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    ∫⁻ x in cell, ENNReal.ofReal (|(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (x - z) -
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x| - ‖z‖ * T) ≤
      ENNReal.ofReal (144 * C * ‖z‖ / T) := by
  set G := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hG : ContDiff ℝ 1 G :=
    (hφc.contDiff_convolution_left _ hφ hg).of_le (by simp)
  let w : ℝ² → ℝ≥0∞ := fun x ↦ ∑ j, ENNReal.ofReal (|h j x| - T / 2)
  have hwm : Measurable w := by fun_prop
  have hφm : Measurable φ := hφ.continuous.measurable
  have hpt : ∀ x, ENNReal.ofReal (|G (x - z) - G x| - ‖z‖ * T) ≤ ENNReal.ofReal ‖z‖ *
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (φ y) * w (x - t • z - y) := by
    intro x
    rw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_left]
    refine (diff_le hG x z).trans ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ← mul_add]
    gcongr
    refine (lintegral_mono fun t ↦ grad_le hg hm hw hφ hφc hφ0 hφ1 hT _).trans (le_of_eq ?_)
    rw [lintegral_add_left measurable_const]
    simp [w]
  have hwper : ∀ i : Fin 2, ∀ᵐ x, w (x + EuclideanSpace.single i 1) = w x := by
    intro i
    filter_upwards [hper i 0, hper i 1] with x h0 h1
    simp [w, Fin.sum_univ_two, h0, h1]
  have hwC : ∫⁻ x in cell, w x ≤ ENNReal.ofReal (4 * C / T) := by
    rw [lintegral_finsetSum _ fun j _ ↦ by fun_prop]
    refine (Finset.sum_le_sum fun j _ ↦ hC j (T / 2) (by positivity)).trans ?_
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right (average_le (by fun_prop) hwm hφ1
    (fun y hy ↦ hφs y fun h ↦ hy (by simp [h])) hwper hwC hz) _).trans (le_of_eq ?_)
  rw [show (36 : ℝ≥0∞) = ENNReal.ofReal 36 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 1
  ring

/-- The mollifications of `g` with a sequence of kernels which concentrate at `0`. -/
private noncomputable def mollSeq (g : ℝ² → ℝ) (n : ℕ) : ℝ² → ℝ :=
  (shrinkingBump (d := 2) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

private lemma measurable_mollSeq {g : ℝ² → ℝ} (hg : LocallyIntegrable g) (n : ℕ) :
    Measurable (mollSeq g n) :=
  (contDiff_mollify hg n).continuous.measurable

private lemma tendsto_mollSeq {g : ℝ² → ℝ} (hg : LocallyIntegrable g) :
    ∀ᵐ x, Tendsto (fun n ↦ mollSeq g n x) atTop (𝓝 (g x)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    tendsto_shrinkingBump_rOut (.of_forall fun n ↦ ?_) hg
  simp only [shrinkingBump]
  linarith

private lemma lintegral_bump (n : ℕ) :
    ∫⁻ y, ENNReal.ofReal ((shrinkingBump (d := 2) n).normed volume y) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (shrinkingBump (d := 2) n).integrable_normed
    (.of_forall fun y ↦ (shrinkingBump (d := 2) n).nonneg_normed y),
    (shrinkingBump (d := 2) n).integral_normed, ENNReal.ofReal_one]

private lemma norm_le_of_bump (n : ℕ) (y : ℝ²)
    (hy : (shrinkingBump (d := 2) n).normed volume y ≠ 0) : ‖y‖ ≤ 1 := by
  have : y ∈ Function.support ((shrinkingBump (d := 2) n).normed volume) := hy
  rw [(shrinkingBump (d := 2) n).support_normed_eq, mem_ball_zero_iff] at this
  exact this.le.trans (shrinkingBump_rOut_le_one n)

private lemma mollSeq_diff_le {g : ℝ² → ℝ} {h : Fin 2 → ℝ² → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hg : LocallyIntegrable g) (hm : ∀ j, Measurable (h j))
    (hw : ∀ j, DeGiorgi.HasWeakPartialDeriv j (h j) g univ)
    (hper : ∀ i j, ∀ᵐ x, h j (x + EuclideanSpace.single i 1) = h j x)
    (hC : ∀ j T, 0 < T → ∫⁻ x in cell, ENNReal.ofReal (|h j x| - T) ≤ ENNReal.ofReal (C / T))
    {z : ℝ²} (hz : ‖z‖ ≤ 1) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ∫⁻ x in cell, ENNReal.ofReal (|mollSeq g n (x - z) - mollSeq g n x| - ‖z‖ * T) ≤
      ENNReal.ofReal (144 * C * ‖z‖ / T) :=
  smooth_diff_le hC0 hg hm hw hper hC (shrinkingBump (d := 2) n).contDiff_normed
    (shrinkingBump (d := 2) n).hasCompactSupport_normed
    (fun y ↦ (shrinkingBump (d := 2) n).nonneg_normed y) (lintegral_bump n)
    (norm_le_of_bump n) hz hT

/-- Fatou's lemma for the truncated differences. -/
private lemma liminf_diff_le {G : ℕ → ℝ² → ℝ} {g : ℝ² → ℝ} {a : ℝ} {B : ℝ≥0∞} {z : ℝ²}
    (hG : ∀ n, Measurable (G n)) (h1 : ∀ᵐ x, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x)))
    (hb : ∀ n, ∫⁻ x in cell, ENNReal.ofReal (|G n (x - z) - G n x| - a) ≤ B) :
    ∫⁻ x in cell, ENNReal.ofReal (|g (x - z) - g x| - a) ≤ B := by
  have h2 : ∀ᵐ x, Tendsto (fun n ↦ G n (x - z)) atTop (𝓝 (g (x - z))) :=
    (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae
      (p := fun y ↦ Tendsto (fun n ↦ G n y) atTop (𝓝 (g y))) h1
  have h3 : ∀ᵐ x ∂(volume.restrict cell), ENNReal.ofReal (|g (x - z) - g x| - a) =
      liminf (fun n ↦ ENNReal.ofReal (|G n (x - z) - G n x| - a)) atTop := by
    refine ae_restrict_of_ae ?_
    filter_upwards [h1, h2] with x h1 h2
    have h4 : Tendsto (fun n ↦ |G n (x - z) - G n x| - a) atTop (𝓝 (|g (x - z) - g x| - a)) :=
      (h2.sub h1).abs.sub_const a
    exact (ENNReal.tendsto_ofReal h4).liminf_eq.symm
  rw [lintegral_congr_ae h3]
  refine (lintegral_liminf_le fun n ↦ ?_).trans ?_
  · have h4 := hG n
    have h5 : Measurable fun x ↦ G n (x - z) := h4.comp (measurable_id.sub_const z)
    have h6 : Measurable fun x ↦ |G n (x - z) - G n x| := (h5.sub h4).abs
    exact (h6.sub_const a).ennreal_ofReal
  · calc _ ≤ liminf (fun _ : ℕ ↦ B) atTop := liminf_le_liminf (.of_forall hb)
      _ = B := liminf_const B

theorem lintegral_diff_le {g : ℝ² → ℝ} {h : Fin 2 → ℝ² → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hg : LocallyIntegrable g) (hm : ∀ j, Measurable (h j))
    (hh : ∀ j, LocallyIntegrable (h j))
    (hw : ∀ j, DeGiorgi.HasWeakPartialDeriv j (h j) g univ)
    (hper : ∀ x, ∀ i : Fin 2, g (x + EuclideanSpace.single i 1) = g x)
    (hC : ∀ j T, 0 < T → ∫⁻ x in cell, ENNReal.ofReal (|h j x| - T) ≤ ENNReal.ofReal (C / T))
    {z : ℝ²} (hz : ‖z‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    ∫⁻ x in cell, ENNReal.ofReal (|g (x - z) - g x| - ‖z‖ * T) ≤
      ENNReal.ofReal (144 * C * ‖z‖ / T) := by
  have hper' : ∀ i j, ∀ᵐ x, h j (x + EuclideanSpace.single i 1) = h j x := fun i j ↦
    ae_periodic_of_hasWeakPartialDeriv (hh j) (hw j) fun x ↦ hper x i
  have hb : ∀ n, ∫⁻ x in cell,
      ENNReal.ofReal (|mollSeq g n (x - z) - mollSeq g n x| - ‖z‖ * T) ≤
      ENNReal.ofReal (144 * C * ‖z‖ / T) := fun n ↦ mollSeq_diff_le hC0 hg hm hw hper' hC hz hT n
  exact liminf_diff_le (measurable_mollSeq hg) (tendsto_mollSeq hg) hb

end Confinement
