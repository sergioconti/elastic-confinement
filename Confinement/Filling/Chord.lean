/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Gauge

/-!
# Chords and the defect

[CM], Section 5.1. The function `Γ(q,q') = (q-q')·(V(q)-V(q')) - (F(q)-F(q'))²` is bounded from
below by the defect on the segment from `q` to `q'`, see [CM], (5.1), and conversely.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The function `Γ`, with the vector field given by its components. -/
def Gam (G : ℝ² → ℝ) (Z : Fin 2 → ℝ² → ℝ) (q q' : ℝ²) : ℝ :=
  (Z 0 q - Z 0 q') * (q 0 - q' 0) + (Z 1 q - Z 1 q') * (q 1 - q' 1) - (G q - G q') ^ 2

lemma continuous_Gam {G : ℝ² → ℝ} {Z : Fin 2 → ℝ² → ℝ} (hG : Continuous G)
    (hZ : ∀ j, Continuous (Z j)) : Continuous fun p : ℝ² × ℝ² ↦ Gam G Z p.1 p.2 := by
  have h0 := hZ 0
  have h1 := hZ 1
  unfold Gam
  fun_prop

/-- [CM], (5.1), for differentiable pairs. -/
theorem gam_ge_of_diff {G : ℝ² → ℝ} {Z : Fin 2 → ℝ² → ℝ} {q q' : ℝ²} {m : ℝ}
    (hG : ∀ y ∈ segment ℝ q' q, DifferentiableAt ℝ G y)
    (hZ : ∀ j, ∀ y ∈ segment ℝ q' q, DifferentiableAt ℝ (Z j) y)
    (h : ∀ y ∈ segment ℝ q' q, m * ‖q - q'‖ ^ 2 ≤ qs G Z y (q - q')) :
    m * ‖q - q'‖ ^ 2 ≤ Gam G Z q q' := by
  set d := q - q' with hd
  set a := G q - G q' with ha
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, q' + t • d ∈ segment ℝ q' q := fun t ht ↦ by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ q' + t • d) d t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const d).const_add q'
  -- this function is monotone
  set ψ : ℝ → ℝ := fun t ↦ Z 0 (q' + t • d) * d 0 + Z 1 (q' + t • d) * d 1 -
    2 * a * G (q' + t • d) + (a ^ 2 - m * ‖d‖ ^ 2) * t with hψ
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (fderiv ℝ (Z 0) (q' + t • d) d * d 0 +
      fderiv ℝ (Z 1) (q' + t • d) d * d 1 - 2 * a * fderiv ℝ G (q' + t • d) d +
      (a ^ 2 - m * ‖d‖ ^ 2)) t := fun t ht ↦ by
    have h0 := (hZ 0 _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h1 := (hZ 1 _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 := (hG _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h3 := (((h0.mul_const (d 0)).add (h1.mul_const (d 1))).sub (h2.const_mul (2 * a))).add
      ((hasDerivAt_id t).const_mul (a ^ 2 - m * ‖d‖ ^ 2))
    rw [mul_one] at h3
    exact h3
  have hmono : MonotoneOn ψ (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [(hder t (interior_subset ht)).deriv]
    have h4 := h _ (hmem t (interior_subset ht))
    rw [qs] at h4
    nlinarith [sq_nonneg (fderiv ℝ G (q' + t • d) d - a)]
  have h5 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have e1 : q' + (1 : ℝ) • d = q := by simp [hd]
  have e0 : q' + (0 : ℝ) • d = q' := by simp
  simp only [hψ, e0, e1] at h5
  have hd0 : q 0 - q' 0 = d 0 := by simp [hd]
  have hd1 : q 1 - q' 1 = d 1 := by simp [hd]
  rw [Gam, hd0, hd1, ← ha]
  linarith

/-- A lower bound for the defect is preserved by mollification. -/
theorem qs_conv_ge {G : ℝ² → ℝ} {Z : Fin 2 → ℝ² → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G)
    (hZ : ∀ j, LipschitzWith K (Z j)) {ε : ℝ} (hε : 0 < ε) {x d : ℝ²} {m : ℝ}
    (h : ∀ᵐ y, y ∈ closedBall x ε → m ≤ qs G Z y d) :
    m ≤ qs (conv G (kε ε)) (fun j ↦ conv (Z j) (kε ε)) x d := by
  set a := fderiv ℝ (conv G (kε ε)) x d with ha
  have hlG := locInt_fderiv hG d
  have h0 := locInt_mul (d 0) (locInt_fderiv (hZ 0) d)
  have h1 := locInt_mul (d 1) (locInt_fderiv (hZ 1) d)
  have h2 := locInt_mul (-(2 * a)) hlG
  have key : m + a ^ 2 ≤ conv (fun y ↦ (d 0 * fderiv ℝ (Z 0) y d + d 1 * fderiv ℝ (Z 1) y d) +
      -(2 * a) * fderiv ℝ G y d) (kε ε) x + 2 * a ^ 2 := by
    have h3 : m - a ^ 2 ≤ conv (fun y ↦ (d 0 * fderiv ℝ (Z 0) y d +
        d 1 * fderiv ℝ (Z 1) y d) + -(2 * a) * fderiv ℝ G y d) (kε ε) x := by
      refine le_conv hε ((h0.add h1).add h2) (h.mono fun y hy hyx ↦ ?_)
      have h4 := hy hyx
      rw [qs] at h4
      change m - a ^ 2 ≤ (d 0 * fderiv ℝ (Z 0) y d + d 1 * fderiv ℝ (Z 1) y d) +
        -(2 * a) * fderiv ℝ G y d
      nlinarith [sq_nonneg (fderiv ℝ G y d - a)]
    linarith
  have h5 : LocallyIntegrable fun y ↦ d 0 * fderiv ℝ (Z 0) y d + d 1 * fderiv ℝ (Z 1) y d :=
    h0.add h1
  rw [conv_add hε h5 h2, conv_add hε h0 h1, conv_const_mul, conv_const_mul, conv_const_mul,
    ← fderiv_conv_lip hG hε, ← fderiv_conv_lip (hZ 0) hε, ← fderiv_conv_lip (hZ 1) hε] at key
  rw [qs]
  linarith

lemma abs_conv_sub_le {g : ℝ² → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) {ε : ℝ} (hε : 0 < ε)
    (y : ℝ²) : |conv g (kε ε) y - g y| ≤ K * ε := by
  have h6 : ∀ z ∈ closedBall y ε, |g z - g y| ≤ K * ε := fun z hz ↦
    (hg.dist_le_mul z y).trans (by gcongr; exact hz)
  rw [abs_le]
  constructor
  · have := le_conv hε (locInt_of_lip hg) (x := y) (b := g y - K * ε)
      (.of_forall fun z hz ↦ by have := abs_le.1 (h6 z hz); linarith)
    linarith
  · have := conv_le hε (locInt_of_lip hg) (x := y) (b := g y + K * ε)
      (.of_forall fun z hz ↦ by have := abs_le.1 (h6 z hz); linarith)
    linarith

lemma tendsto_conv {g : ℝ² → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (y : ℝ²) :
    Tendsto (fun ε ↦ conv g (kε ε) y) (𝓝[>] 0) (𝓝 (g y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun ε : ℝ ↦ (K : ℝ) * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ ↦ (K : ℝ) * ε) (𝓝 0) (𝓝 (K * 0)) := tendsto_id.const_mul _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h3
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact abs_conv_sub_le hg hε y

/-- [CM], (5.1), for Lipschitz pairs: it suffices that the defect is bounded from below almost
everywhere in a neighborhood of the segment. -/
theorem gam_ge {G : ℝ² → ℝ} {Z : Fin 2 → ℝ² → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G)
    (hZ : ∀ j, LipschitzWith K (Z j)) {U : Set ℝ²} (hU : IsOpen U) {q q' : ℝ²}
    (hs : segment ℝ q' q ⊆ U) {m : ℝ}
    (h : ∀ᵐ y, y ∈ U → ∀ d : ℝ², m * ‖d‖ ^ 2 ≤ qs G Z y d) :
    m * ‖q - q'‖ ^ 2 ≤ Gam G Z q q' := by
  have hc : IsCompact (segment ℝ q' q) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r, hr, hrU⟩ := hc.exists_cthickening_subset_open hU hs
  have hlim : Tendsto (fun ε ↦ Gam (conv G (kε ε)) (fun j ↦ conv (Z j) (kε ε)) q q') (𝓝[>] 0)
      (𝓝 (Gam G Z q q')) :=
    ((((tendsto_conv (hZ 0) q).sub (tendsto_conv (hZ 0) q')).mul_const _).add
      (((tendsto_conv (hZ 1) q).sub (tendsto_conv (hZ 1) q')).mul_const _)).sub
      (((tendsto_conv hG q).sub (tendsto_conv hG q')).pow 2)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hsm : ∀ {g : ℝ² → ℝ}, LipschitzWith K g → ∀ y, DifferentiableAt ℝ (conv g (kε ε)) y :=
    fun hg ↦ (contDiff_conv (locInt_of_lip hg) (kε_smooth ε) (kε_compact hε.1)).differentiable
      (by simp)
  refine gam_ge_of_diff (fun y _ ↦ hsm hG y) (fun j y _ ↦ hsm (hZ j) y) fun y hy ↦ ?_
  refine qs_conv_ge hG hZ hε.1 (h.mono fun z hz hzy ↦ hz (hrU ?_) _)
  exact mem_cthickening_of_dist_le z y r _ hy (hzy.trans hε.2.le)

/-- Conversely, a lower bound for `Γ` gives one for the defect. -/
theorem qs_ge_of_gam {G : ℝ² → ℝ} {Z : Fin 2 → ℝ² → ℝ} {y : ℝ²} (hG : DifferentiableAt ℝ G y)
    (hZ : ∀ j, DifferentiableAt ℝ (Z j) y) {m : ℝ} (h : ∀ q, m * ‖q - y‖ ^ 2 ≤ Gam G Z q y)
    (d : ℝ²) : m * ‖d‖ ^ 2 ≤ qs G Z y d := by
  have hsl : ∀ {f : ℝ² → ℝ}, DifferentiableAt ℝ f y →
      Tendsto (fun t : ℝ ↦ t⁻¹ * (f (y + t • d) - f y)) (𝓝[≠] 0) (𝓝 (fderiv ℝ f y d)) :=
    fun hf ↦ by
      have := (hf.hasFDerivAt.hasLineDerivAt d).tendsto_slope_zero
      simpa using this
  have hlim := (((hsl (hZ 0)).mul_const (d 0)).add ((hsl (hZ 1)).mul_const (d 1))).sub
    ((hsl hG).pow 2)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have h1 := h (y + t • d)
  rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Gam] at h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left] at h1
  have ht2 : 0 < t ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ ht2
  calc _ = m * (t ^ 2 * ‖d‖ ^ 2) := by ring
    _ ≤ _ := h1
    _ = _ := by field_simp

end Confinement
