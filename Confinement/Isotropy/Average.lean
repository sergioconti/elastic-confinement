/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Conv
import Confinement.Tools.ThreePoint

/-!
# Mollification with a fixed even kernel

Averages, affine functions, and the derivative of the mollification of a Lipschitz function. As an
application, `chord_of_ae`: the hypothesis of the three-point lemma follows from a bound on the
symmetric part of the gradient which holds almost everywhere.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff Convolution NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The bump function which defines the kernel. -/
noncomputable def ker0 : ContDiffBump (0 : ℝ²) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- An even, nonnegative, smooth kernel with integral `1`, supported in the unit disk. -/
noncomputable def mker : ℝ² → ℝ := ker0.normed volume

lemma ker_smooth : ContDiff ℝ ∞ mker := ker0.contDiff_normed

lemma ker_tsupport : tsupport mker ⊆ closedBall 0 1 :=
  (ker0.tsupport_normed_eq (μ := volume)).subset

lemma ker_nonneg (x : ℝ²) : 0 ≤ mker x := ker0.nonneg_normed x

lemma ker_neg (x : ℝ²) : mker (-x) = mker x := ker0.normed_neg x

/-- The kernel at scale `ε`. -/
noncomputable abbrev kε (ε : ℝ) : ℝ² → ℝ := moll mker ε

section

variable {ε : ℝ} (hε : 0 < ε)

lemma kε_nonneg (ε : ℝ) (x : ℝ²) : 0 ≤ kε ε x := mul_nonneg (by positivity) (ker_nonneg _)

lemma kε_neg (ε : ℝ) (x : ℝ²) : kε ε (-x) = kε ε x := by simp [moll, ker_neg]

lemma kε_smooth (ε : ℝ) : ContDiff ℝ ∞ (kε ε) :=
  contDiff_const.mul (ker_smooth.comp (contDiff_const_smul _))

include hε

lemma kε_zero {x : ℝ²} (h : ε < ‖x‖) : kε ε x = 0 := by
  have : mker (ε⁻¹ • x) = 0 := by
    by_contra h1
    have h2 := ker_tsupport (subset_tsupport _ h1)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε,
      inv_mul_le_iff₀ hε] at h2
    linarith
  simp [moll, this]

lemma kε_compact : HasCompactSupport (kε ε) :=
  HasCompactSupport.intro (isCompact_closedBall 0 ε) fun x hx ↦ kε_zero hε (by
    simpa using hx)

lemma kε_integrable : Integrable (kε ε) :=
  (kε_smooth ε).continuous.integrable_of_hasCompactSupport (kε_compact hε)

lemma kε_integral : ∫ x, kε ε x = 1 := by
  simp only [moll]
  rw [integral_const_mul, Measure.integral_comp_smul]
  have h1 : ∫ x, mker x = 1 := ker0.integral_normed
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, h1, inv_pow, inv_inv, mul_one]
  rw [abs_of_pos (by positivity)]
  field_simp

lemma conv_integrable {g : ℝ² → ℝ} (hg : LocallyIntegrable g) (x : ℝ²) :
    Integrable fun y ↦ g y * kε ε (x - y) := by
  have h1 : HasCompactSupport fun y ↦ kε ε (x - y) :=
    (kε_compact hε).comp_homeomorph (Homeomorph.subLeft x)
  have h2 := hg.integrable_smul_right_of_hasCompactSupport
    ((kε_smooth ε).continuous.comp (continuous_const.sub continuous_id)) h1
  simpa using h2

lemma conv_add {g g' : ℝ² → ℝ} (hg : LocallyIntegrable g) (hg' : LocallyIntegrable g') (x : ℝ²) :
    conv (fun y ↦ g y + g' y) (kε ε) x = conv g (kε ε) x + conv g' (kε ε) x := by
  simp only [conv_apply, smul_eq_mul, add_mul]
  exact integral_add (conv_integrable hε hg x) (conv_integrable hε hg' x)

omit hε in
lemma conv_const_mul (c : ℝ) (g : ℝ² → ℝ) (x : ℝ²) :
    conv (fun y ↦ c * g y) (kε ε) x = c * conv g (kε ε) x := by
  simp only [conv_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

omit hε in
lemma conv_congr {g g' : ℝ² → ℝ} (h : ∀ᵐ y, g y = g' y) (x : ℝ²) :
    conv g (kε ε) x = conv g' (kε ε) x := by
  simp only [conv_apply]
  exact integral_congr_ae (h.mono fun y hy ↦ by simp [hy])

/-- The mollification preserves affine functions. -/
lemma conv_affine (a : ℝ² →L[ℝ] ℝ) (b : ℝ) (x : ℝ²) :
    conv (fun y ↦ a y + b) (kε ε) x = a x + b := by
  have h0 : Integrable fun y ↦ a y * kε ε y := by
    refine (a.continuous.mul (kε_smooth ε).continuous).integrable_of_hasCompactSupport ?_
    exact (kε_compact hε).mul_left
  have h1 : ∫ y, a y * kε ε y = 0 := by
    have := integral_neg_eq_self (fun y ↦ a y * kε ε y) (volume : Measure ℝ²)
    simp only [map_neg, kε_neg, neg_mul, integral_neg] at this
    linarith
  rw [conv_apply, ← integral_sub_left_eq_self _ volume x]
  have h2 : ∀ y, (a (x - y) + b) • kε ε (x - (x - y)) = (a x + b) * kε ε y - a y * kε ε y :=
    fun y ↦ by
      rw [sub_sub_cancel, map_sub, smul_eq_mul]
      ring
  simp only [h2]
  rw [integral_sub ((kε_integrable hε).const_mul _) h0, integral_const_mul, h1, kε_integral hε]
  ring

/-- The mollification is an average. -/
lemma conv_le {g : ℝ² → ℝ} (hg : LocallyIntegrable g) {x : ℝ²} {b : ℝ}
    (h : ∀ᵐ y, y ∈ closedBall x ε → g y ≤ b) : conv g (kε ε) x ≤ b := by
  have h1 : Integrable fun y ↦ b * kε ε (x - y) := ((kε_integrable hε).comp_sub_left x).const_mul b
  calc conv g (kε ε) x ≤ ∫ y, b * kε ε (x - y) := by
        refine integral_mono_ae (conv_integrable hε hg x) h1 (h.mono fun y hy ↦ ?_)
        change g y * kε ε (x - y) ≤ b * kε ε (x - y)
        by_cases hy' : y ∈ closedBall x ε
        · exact mul_le_mul_of_nonneg_right (hy hy') (kε_nonneg _ _)
        · rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy'
          simp [kε_zero hε hy']
    _ = b := by
        rw [integral_const_mul, integral_sub_left_eq_self (kε ε) volume x, kε_integral hε, mul_one]

lemma le_conv {g : ℝ² → ℝ} (hg : LocallyIntegrable g) {x : ℝ²} {b : ℝ}
    (h : ∀ᵐ y, y ∈ closedBall x ε → b ≤ g y) : b ≤ conv g (kε ε) x := by
  have h1 := conv_le hε hg.neg (b := -b) (h.mono fun y hy hy' ↦ neg_le_neg (hy hy'))
  have h2 := conv_const_mul (ε := ε) (-1) g x
  simp only [neg_mul, one_mul] at h2
  change conv (fun y ↦ -g y) (kε ε) x ≤ -b at h1
  linarith

lemma abs_conv_le {g : ℝ² → ℝ} (hg : LocallyIntegrable g) {x : ℝ²} {b : ℝ}
    (h : ∀ᵐ y, y ∈ closedBall x ε → |g y| ≤ b) : |conv g (kε ε) x| ≤ b :=
  abs_le.2 ⟨le_conv hε hg (h.mono fun _ hy hy' ↦ (abs_le.1 (hy hy')).1),
    conv_le hε hg (h.mono fun _ hy hy' ↦ (abs_le.1 (hy hy')).2)⟩

end

lemma locInt_of_lip {g : ℝ² → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) : LocallyIntegrable g :=
  hg.continuous.locallyIntegrable

lemma locInt_mul (c : ℝ) {g : ℝ² → ℝ} (hg : LocallyIntegrable g) :
    LocallyIntegrable fun y ↦ c * g y := by
  exact hg.smul c

/-- The directional derivatives of a Lipschitz function are locally integrable. -/
lemma locInt_fderiv {g : ℝ² → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (d : ℝ²) :
    LocallyIntegrable fun y ↦ fderiv ℝ g y d := by
  have h : MemLp (fun y ↦ fderiv ℝ g y d) ⊤ volume :=
    memLp_top_of_bound (measurable_fderiv_apply_const ℝ g d).aestronglyMeasurable (K * ‖d‖)
      (.of_forall fun y ↦ ((fderiv ℝ g y).le_opNorm d).trans (by
        gcongr
        exact norm_fderiv_le_of_lipschitz ℝ hg))
  exact h.locallyIntegrable le_top

/-- The derivative of the mollification of a Lipschitz function. -/
lemma fderiv_conv_lip {g : ℝ² → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) {ε : ℝ} (hε : 0 < ε)
    (x d : ℝ²) : fderiv ℝ (conv g (kε ε)) x d = conv (fun y ↦ fderiv ℝ g y d) (kε ε) x := by
  have hk := kε_smooth ε
  have hc := kε_compact hε
  obtain ⟨K', hK'⟩ :=
    (hk.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have h1 : LipschitzWith K' fun y ↦ kε ε (x - y) := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    simpa only [dist_sub_left] using hK'.dist_le_mul (x - y) (x - z)
  have h2 : HasCompactSupport fun y ↦ kε ε (x - y) := hc.comp_homeomorph (Homeomorph.subLeft x)
  have h3 := hg.integral_lineDeriv_mul_eq (μ := volume) h1 h2 d
  rw [fderiv_conv (locInt_of_lip hg) hk hc]
  have h4 : ∀ y, lineDeriv ℝ (fun y ↦ kε ε (x - y)) y (-d) = fderiv ℝ (kε ε) (x - y) d := fun y ↦ by
    have hd : DifferentiableAt ℝ (kε ε) (x - y) := (hk.differentiable (by simp)) _
    have h5 := hd.hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    have h6 : DifferentiableAt ℝ (fun y ↦ kε ε (x - y)) y := h5.differentiableAt
    rw [h6.lineDeriv_eq_fderiv, show fderiv ℝ (fun y ↦ kε ε (x - y)) y = _ from h5.fderiv]
    simp
  have h7 : conv g (fderiv ℝ (kε ε)) x d = ∫ y, g y * fderiv ℝ (kε ε) (x - y) d := by
    have hi : Integrable fun y ↦ g y • fderiv ℝ (kε ε) (x - y) := by
      have h8 : HasCompactSupport fun y ↦ fderiv ℝ (kε ε) (x - y) :=
        (hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)
      exact (locInt_of_lip hg).integrable_smul_right_of_hasCompactSupport
        ((hk.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)) h8
    rw [conv_apply, ContinuousLinearMap.integral_apply hi]
    rfl
  rw [h7, conv_apply]
  simp only [h4] at h3
  calc _ = ∫ y, fderiv ℝ (kε ε) (x - y) d * g y := by simp only [mul_comm]
    _ = ∫ y, lineDeriv ℝ g y d * kε ε (x - y) := h3.symm
    _ = _ := by
      refine integral_congr_ae (hg.ae_differentiableAt.mono fun y hy ↦ ?_)
      simp [hy.lineDeriv_eq_fderiv]

/-- The hypothesis of `exists_rigid_of_chord`, for Lipschitz fields. -/
theorem chord_of_ae {W : Fin 2 → ℝ² → ℝ} {K : ℝ≥0} (hW : ∀ j, LipschitzWith K (W j)) {x : ℝ²}
    {r r' m : ℝ} (hr : r' < r) (h : ∀ d : ℝ², ∀ᵐ y, y ∈ closedBall x r →
      |fderiv ℝ (W 0) y d * d 0 + fderiv ℝ (W 1) y d * d 1| ≤ m * (d 0 ^ 2 + d 1 ^ 2))
    {q q' : ℝ²} (hq : q ∈ closedBall x r') (hq' : q' ∈ closedBall x r') :
    |(W 0 q - W 0 q') * (q 0 - q' 0) + (W 1 q - W 1 q') * (q 1 - q' 1)| ≤
      m * ((q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2) := by
  -- the inequality for the mollified field
  have h1 : ∀ ε, 0 < ε → ε < r - r' →
      |(conv (W 0) (kε ε) q - conv (W 0) (kε ε) q') * (q 0 - q' 0) +
        (conv (W 1) (kε ε) q - conv (W 1) (kε ε) q') * (q 1 - q' 1)| ≤
      m * ((q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2) := by
    intro ε hε hε'
    set Z : ℝ² → ℝ² := fun y ↦ !₂[conv (W 0) (kε ε) y, conv (W 1) (kε ε) y] with hZ
    have hs : ∀ j, ContDiff ℝ ∞ (conv (W j) (kε ε)) := fun j ↦
      contDiff_conv (locInt_of_lip (hW j)) (kε_smooth ε) (kε_compact hε)
    have hd : Differentiable ℝ Z := by
      rw [differentiable_euclidean]
      intro j
      fin_cases j
      exacts [(hs 0).differentiable (by simp), (hs 1).differentiable (by simp)]
    have hj : ∀ (j : Fin 2) (y d : ℝ²), fderiv ℝ Z y d j = fderiv ℝ (conv (W j) (kε ε)) y d := by
      intro j y d
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y (hd y).hasFDerivAt).fderiv
      have h3 : (EuclideanSpace.proj (𝕜 := ℝ) j : ℝ² → ℝ) ∘ Z = conv (W j) (kε ε) := by
        fin_cases j <;> rfl
      rw [h3] at h2
      rw [h2]
      rfl
    have := chord_of_fderiv (V := Z) (m := m) (convex_closedBall x r') (fun y _ ↦ hd y)
      (fun y hy d ↦ ?_) hq hq'
    · simpa [hZ] using this
    · rw [hj, hj, fderiv_conv_lip (hW 0) hε, fderiv_conv_lip (hW 1) hε]
      have h4 : conv (fun y ↦ fderiv ℝ (W 0) y d) (kε ε) y * d 0 +
          conv (fun y ↦ fderiv ℝ (W 1) y d) (kε ε) y * d 1 =
          conv (fun y ↦ d 0 * fderiv ℝ (W 0) y d + d 1 * fderiv ℝ (W 1) y d) (kε ε) y := by
        rw [conv_add hε ((locInt_mul (d 0) (locInt_fderiv (hW 0) d)))
          (locInt_mul (d 1) (locInt_fderiv (hW 1) d)), conv_const_mul, conv_const_mul]
        ring
      rw [h4]
      refine abs_conv_le hε ((locInt_mul (d 0) (locInt_fderiv (hW 0) d)).add
        (locInt_mul (d 1) (locInt_fderiv (hW 1) d))) ((h d).mono fun z hz hzy ↦ ?_)
      have h5 := hz (closedBall_subset_closedBall' (by
        rw [mem_closedBall] at hy
        linarith) hzy)
      change |d 0 * fderiv ℝ (W 0) z d + d 1 * fderiv ℝ (W 1) z d| ≤ _
      rwa [mul_comm (d 0), mul_comm (d 1)]
  -- the limit
  have h2 : ∀ (j : Fin 2) (y : ℝ²), Tendsto (fun ε ↦ conv (W j) (kε ε) y) (𝓝[>] 0) (𝓝 (W j y)) := by
    intro j y
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun ε : ℝ ↦ (K : ℝ) * ε) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ ↦ (K : ℝ) * ε) (𝓝 0) (𝓝 (K * 0)) := tendsto_id.const_mul _
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h3
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h6 : ∀ z ∈ closedBall y ε, |W j z - W j y| ≤ K * ε := fun z hz ↦
      ((hW j).dist_le_mul z y).trans (by gcongr; exact hz)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := le_conv hε (locInt_of_lip (hW j)) (x := y) (b := W j y - K * ε)
        (.of_forall fun z hz ↦ by have := abs_le.1 (h6 z hz); linarith)
      linarith
    · have := conv_le hε (locInt_of_lip (hW j)) (x := y) (b := W j y + K * ε)
        (.of_forall fun z hz ↦ by have := abs_le.1 (h6 z hz); linarith)
      linarith
  refine le_of_tendsto (((((h2 0 q).sub (h2 0 q')).mul_const _).add
    (((h2 1 q).sub (h2 1 q')).mul_const _)).abs) ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hr)] with ε hε
  exact h1 ε hε.1 hε.2

end Confinement
