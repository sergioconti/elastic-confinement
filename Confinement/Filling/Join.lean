/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Germ
import Confinement.Filling.Local

/-!
# Joining two pairs near the boundary

[CM], Section 5.1. In contrast to `Confinement/Filling/Blend.lean` the estimates are
pointwise, and take into account that the pairs are close to each other after a change of gauge.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The vector field `(1 - η) V + η W`. -/
noncomputable def blV (η : ℝ² → ℝ) (V W : ℝ² → ℝ²) (q : ℝ²) : ℝ² := V q + η q • (W q - V q)

lemma comps_blV (η : ℝ² → ℝ) (V W : ℝ² → ℝ²) (j : Fin 2) :
    comps (blV η V W) j = bl η (comps V j) (comps W j) := by
  funext q
  simp [comps, blV, bl]

lemma bl_alg (t z₀ z₁ w₀ w₁ D₀ D₁ a a' U ν d₀ d₁ p₀ p₁ : ℝ) :
    (z₀ + (t * (w₀ - z₀) + D₀ * ν)) * d₀ + (z₁ + (t * (w₁ - z₁) + D₁ * ν)) * d₁ -
      (a + (t * (a' - a) + U * ν)) ^ 2 =
    (1 - t) * (z₀ * d₀ + z₁ * d₁ - a ^ 2) + t * (w₀ * d₀ + w₁ * d₁ - a' ^ 2) +
      t * (1 - t) * (a - a') ^ 2 + (D₀ - 2 * U * p₀) * ν * d₀ + (D₁ - 2 * U * p₁) * ν * d₁ -
      2 * ((a + t * (a' - a) - (p₀ * d₀ + p₁ * d₁)) * (U * ν)) - (U * ν) ^ 2 := by
  ring

/-- The defect of the pair obtained by joining. The covector `p` is arbitrary; it is the slope of a
change of gauge. -/
theorem qs_bl_bounds {η G F : ℝ² → ℝ} {Z W : Fin 2 → ℝ² → ℝ} {y : ℝ²}
    (hη : DifferentiableAt ℝ η y) (h01 : 0 ≤ η y ∧ η y ≤ 1) (hG : DifferentiableAt ℝ G y)
    (hF : DifferentiableAt ℝ F y) (hZ : ∀ j, DifferentiableAt ℝ (Z j) y)
    (hW : ∀ j, DifferentiableAt ℝ (W j) y) (p : ℝ² →L[ℝ] ℝ) {P N u w m m' : ℝ} (hP : 0 ≤ P)
    (hN : 0 ≤ N) (hu : 0 ≤ u) (hw : 0 ≤ w) (dG : ‖fderiv ℝ G y - p‖ ≤ P)
    (dF : ‖fderiv ℝ F y - p‖ ≤ P) (dη : ‖fderiv ℝ η y‖ ≤ N) (u₀ : |F y - G y| ≤ u)
    (w₀ : ∀ j, |W j y - Z j y - 2 * (F y - G y) * p (e j)| ≤ w) {d : ℝ²}
    (h₁ : m * ‖d‖ ^ 2 ≤ qs G Z y d) (h₂ : m * ‖d‖ ^ 2 ≤ qs F W y d)
    (h₁' : qs G Z y d ≤ m' * ‖d‖ ^ 2) (h₂' : qs F W y d ≤ m' * ‖d‖ ^ 2) :
    (m - N * (2 * w + 2 * P * u + N * u ^ 2)) * ‖d‖ ^ 2 ≤
        qs (bl η G F) (fun j ↦ bl η (Z j) (W j)) y d ∧
      qs (bl η G F) (fun j ↦ bl η (Z j) (W j)) y d ≤
        (m' + 4 * P ^ 2 + N * (2 * w + 2 * P * u + N * u ^ 2)) * ‖d‖ ^ 2 := by
  have hap : ∀ {L : ℝ² →L[ℝ] ℝ} {B : ℝ}, ‖L‖ ≤ B → |L d| ≤ B * ‖d‖ := fun {L B} h ↦
    (L.le_opNorm d).trans (mul_le_mul_of_nonneg_right h (norm_nonneg d))
  have hdj : ∀ j, |d j| ≤ ‖d‖ := fun j ↦ by simpa using PiLp.norm_apply_le d j
  have a1 := hap dG
  have a2 := hap dF
  have a3 := hap dη
  have hpd := clm_co p d
  rw [qs] at h₁ h₂ h₁' h₂' ⊢
  rw [(hasFDerivAt_bl hη hG hF).fderiv, (hasFDerivAt_bl hη (hZ 0) (hW 0)).fderiv,
    (hasFDerivAt_bl hη (hZ 1) (hW 1)).fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sub_apply] at a1 a2 ⊢
  have w0 := w₀ 0
  have w1 := w₀ 1
  have d0 := hdj 0
  have d1 := hdj 1
  set t := η y
  set a := fderiv ℝ G y d
  set a' := fderiv ℝ F y d
  set ν := fderiv ℝ η y d
  set U := F y - G y
  set p₀ := p d
  set u0 := W 0 y - Z 0 y - 2 * U * p (e 0) with hu0
  set u1 := W 1 y - Z 1 y - 2 * U * p (e 1) with hu1
  set r := ‖d‖
  have hr : 0 ≤ r := norm_nonneg _
  have b1 : |a + t * (a' - a) - p₀| ≤ P * r := by
    rw [show a + t * (a' - a) - p₀ = (1 - t) * (a - p₀) + t * (a' - p₀) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg (by linarith [h01.2])]
    nlinarith [h01.1, h01.2]
  have b2 : |U * ν| ≤ u * (N * r) := by
    rw [abs_mul]
    gcongr
  have b3 : |u0 * ν * d 0| ≤ w * (N * r) * r := by
    rw [abs_mul, abs_mul]
    gcongr
  have b4 : |u1 * ν * d 1| ≤ w * (N * r) * r := by
    rw [abs_mul, abs_mul]
    gcongr
  have b5 : |(a + t * (a' - a) - p₀) * (U * ν)| ≤ P * r * (u * (N * r)) := by
    rw [abs_mul]
    gcongr
  have b6 : (U * ν) ^ 2 ≤ (u * (N * r)) ^ 2 := by
    rw [← sq_abs]
    gcongr
  have b7 : 0 ≤ t * (1 - t) * (a - a') ^ 2 :=
    mul_nonneg (mul_nonneg h01.1 (by linarith [h01.2])) (sq_nonneg _)
  have b8 : t * (1 - t) * (a - a') ^ 2 ≤ 4 * P ^ 2 * r ^ 2 := by
    have h1 : |a - a'| ≤ 2 * (P * r) := by
      rw [show a - a' = (a - p₀) - (a' - p₀) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have h2 : (a - a') ^ 2 ≤ (2 * (P * r)) ^ 2 := by
      rw [← sq_abs]
      gcongr
    have h3 : t * (1 - t) ≤ 1 := by nlinarith [h01.1, h01.2]
    calc _ ≤ 1 * (a - a') ^ 2 := by gcongr
      _ ≤ _ := by linarith
  have c3 := abs_le.1 b3
  have c4 := abs_le.1 b4
  have c5 := abs_le.1 b5
  have t0 : 0 ≤ 1 - t := by linarith [h01.2]
  have e1 := mul_le_mul_of_nonneg_left h₁ t0
  have e2 := mul_le_mul_of_nonneg_left h₂ h01.1
  have e1' := mul_le_mul_of_nonneg_left h₁' t0
  have e2' := mul_le_mul_of_nonneg_left h₂' h01.1
  have key := bl_alg t (fderiv ℝ (Z 0) y d) (fderiv ℝ (Z 1) y d) (fderiv ℝ (W 0) y d)
    (fderiv ℝ (W 1) y d) (W 0 y - Z 0 y) (W 1 y - Z 1 y) a a' U ν (d 0) (d 1) (p (e 0)) (p (e 1))
  rw [← hpd, ← hu0, ← hu1] at key
  rw [key]
  constructor
  · linarith [c3.1, c4.1, c5.2]
  · linarith [c3.2, c4.2, c5.1, sq_nonneg (U * ν)]

/-- **Joining two pairs.** -/
theorem Germ.bl {c C K A s : ℝ} {η G F : ℝ² → ℝ} {V W : ℝ² → ℝ²} {y : ℝ²}
    (hG : Germ c C K A s G V y) (hF : Germ c C K A s F W y) (hA : 0 ≤ A) (hc : 0 ≤ c)
    {N N₂ : ℝ} (hη : Jet N N₂ η y) (hN : 0 < N) (hN₂ : 0 ≤ N₂) (h01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1)
    (hV : DifferentiableAt ℝ V y) (p : ℝ² →L[ℝ] ℝ) {P u w v Q : ℝ} (hu : 0 ≤ u)
    (dG : ‖fderiv ℝ G y - p‖ ≤ P) (dF : ‖fderiv ℝ F y - p‖ ≤ P) (u₀ : |F y - G y| ≤ u)
    (w₀ : ∀ j, |W y j - V y j - 2 * (F y - G y) * p (e j)| ≤ w) (v₀ : ‖W y - V y‖ ≤ v)
    (hE : N * (2 * w + 2 * P * u + N * u ^ 2) ≤ c * s ^ 2 / 2) (hPQ : 4 * P ^ 2 ≤ Q * s ^ 2)
    (hQ₁ : u * N₂ + 4 * N * P ≤ Q) (hQ₂ : 2 * N * v + u * N ≤ Q) :
    Germ (c / 2) (C + Q + c) (3 * K + Q + 1) (3 * A + Q + 1) s (bl η G F) (blV η V W) y := by
  have hP : 0 ≤ P := (norm_nonneg _).trans dG
  have hw : 0 ≤ w := (abs_nonneg _).trans (w₀ 0)
  have hv : 0 ≤ v := (norm_nonneg _).trans v₀
  have hK := hG.jet.nonneg
  have hQ : 0 ≤ Q := by
    have : 0 ≤ u * N₂ + 4 * N * P := by positivity
    linarith
  have hη1 : |η y| ≤ 1 := by rw [abs_of_nonneg (h01 y).1]; exact (h01 y).2
  have hη0 := (h01 y).1
  refine ⟨?_, ?_, fun hd d ↦ ?_⟩
  · -- the scalar
    have h1 := hF.jet.sub hG.jet
    have h2 : Jet (2 * P) (A + A) (fun z ↦ F z - G z) y := by
      refine ⟨h1.ev, ?_, h1.d2⟩
      have e : fderiv ℝ (fun z ↦ F z - G z) y = fderiv ℝ F y - fderiv ℝ G y :=
        (hF.jet.diff.hasFDerivAt.sub hG.jet.diff.hasFDerivAt).fderiv
      rw [e]
      have : fderiv ℝ F y - fderiv ℝ G y = (fderiv ℝ F y - p) - (fderiv ℝ G y - p) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have h3 := hη.mul h1 hN₂ (by positivity) hη1 u₀ one_pos
    have h4 := hη.mul h2 hN₂ (by positivity) hη1 u₀ one_pos
    have h5 := hG.jet.add ⟨h4.ev, h3.d1, h4.d2⟩
    refine h5.mono ?_ ?_
    · have : 0 ≤ 2 * N * v := by positivity
      linarith
    · linarith
  · have h1 := (hη.lp hN).smul (hF.lV.sub hG.lV) (by positivity) (by positivity) hη1 v₀ one_pos
    refine (hG.lV.add h1).mono ?_
    have : 0 ≤ u * N := by positivity
    linarith
  -- the defect
  have hVj : ∀ j, DifferentiableAt ℝ (comps V j) y := fun j ↦
    (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).differentiableAt.comp y hV
  have hE0 : 0 ≤ N * (2 * w + 2 * P * u + N * u ^ 2) := by positivity
  have hd2 : 0 ≤ ‖d‖ ^ 2 := sq_nonneg _
  rcases eq_or_lt_of_le hη0 with h0 | h0
  · -- `η` has a minimum at `y`, so the derivatives are those of `(G, V)`
    have hη' : fderiv ℝ η y = 0 :=
      IsLocalMin.fderiv_eq_zero (.of_forall fun z ↦ by rw [← h0]; exact (h01 z).1)
    have e1 : HasFDerivAt (Confinement.bl η G F) (fderiv ℝ G y) y := by
      have := hasFDerivAt_bl hη.diff hG.jet.diff hF.jet.diff
      simpa [← h0, hη'] using this
    have e2 : HasFDerivAt (blV η V W) (fderiv ℝ V y) y := by
      have h2 : HasFDerivAt (fun z ↦ η z • (W z - V z)) (0 : ℝ² →L[ℝ] ℝ²) y := by
        have h3 := hη.diff.hasFDerivAt
        rw [hη', hasFDerivAt_iff_isLittleO] at h3
        rw [hasFDerivAt_iff_isLittleO]
        have h4 : (fun z ↦ W z - V z) =O[𝓝 y] fun _ ↦ (1 : ℝ) :=
          (hF.lV.sub hG.lV).continuousAt.norm.isBoundedUnder_le.isBigO_one ℝ
        have h5 := h3.norm_right.smul_isBigO h4
        have h6 : (fun z ↦ η z • (W z - V z)) =o[𝓝 y] fun z ↦ ‖z - y‖ := by
          simpa [← h0] using h5
        simpa [← h0] using h6.of_norm_right
      have h7 := hV.hasFDerivAt.add h2
      rw [add_zero] at h7
      exact h7
    have h2 := hG.df hV d
    rw [qs_eq_inner hV] at h2
    rw [qs_eq_inner hd, e1.fderiv, e2.fderiv]
    refine ⟨le_trans ?_ h2.1, h2.2.trans ?_⟩
    · gcongr
      linarith
    · gcongr
      linarith
  · have hW : DifferentiableAt ℝ W y := by
      have h1 : DifferentiableAt ℝ (fun z ↦ (η z)⁻¹ • (blV η V W z - V z) + V z) y :=
        ((hη.diff.inv h0.ne').smul (hd.sub hV)).add hV
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt hη.diff.continuousAt h0] with z hz
      rw [blV, add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt hz), sub_add_cancel]
    have hWj : ∀ j, DifferentiableAt ℝ (comps W j) y := fun j ↦
      (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).differentiableAt.comp y hW
    have h1 := hG.df hV d
    have h2 := hF.df hW d
    have h3 := qs_bl_bounds hη.diff (h01 y) hG.jet.diff hF.jet.diff hVj hWj p hP hN.le hu hw dG dF
      hη.d1 u₀ w₀ h1.1 h2.1 h1.2 h2.2
    have h4 : comps (blV η V W) = fun j ↦ Confinement.bl η (comps V j) (comps W j) :=
      funext fun j ↦ comps_blV η V W j
    rw [h4]
    refine ⟨le_trans ?_ h3.1, h3.2.trans ?_⟩
    · gcongr
      linarith
    · gcongr
      have : 0 ≤ c * s ^ 2 := by positivity
      linarith

end Confinement
