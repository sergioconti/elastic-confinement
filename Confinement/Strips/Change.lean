/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Germ
import Confinement.Isotropy.Main
import Confinement.Strips.Seams
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Return to the original coordinates

[CM], Section 6.3: the map `Q ↦ (X - a Y + c F + c² V₁ / 4, Y)` of (6.10), for a Lipschitz pair
`(F, V)` and small `a`, `c`. It is a bi-Lipschitz homeomorphism of the plane, and (6.11) relates the
defects of the two pairs.
-/

open Set MeasureTheory Filter Topology Metric
open scoped NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Chg

variable (a c : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)

/-- The displacement in the first coordinate. -/
noncomputable def s (Q : ℝ²) : ℝ := -(a * Q 1) + c * F Q + c ^ 2 / 4 * V Q 0

/-- [CM], (6.10). -/
noncomputable def map (Q : ℝ²) : ℝ² := Q + s a c F V Q • e 0
noncomputable def sc (Q : ℝ²) : ℝ := F Q + c / 2 * V Q 0
noncomputable def ve (Q : ℝ²) : ℝ² := !₂[V Q 0, V Q 1 + a * V Q 0]

variable {a c F V}

lemma e_zero : ‖(e 0 : ℝ²)‖ = 1 ∧ (e 0 : ℝ²) 0 = 1 ∧ (e 0 : ℝ²) 1 = 0 := by simp [e]

/-- The assumptions: `K` is the Lipschitz constant of the pair, and `a`, `c` are small. -/
structure Sma (a c : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (K : ℝ) : Prop where
  hK : 0 ≤ K
  F : ∀ P Q, |F P - F Q| ≤ K * ‖P - Q‖
  V : ∀ P Q, ‖V P - V Q‖ ≤ K * ‖P - Q‖
  a1 : |a| ≤ 1
  c1 : |c| ≤ 1
  sm : |a| + |c| * (2 * K) ≤ 1 / 2

variable {K : ℝ}

lemma Sma.V' (H : Sma a c F V K) (P Q : ℝ²) (j : Fin 2) : |V P j - V Q j| ≤ K * ‖P - Q‖ :=
  (abs_coord_le (V P - V Q) j).trans (H.V P Q)

lemma c_sq (h : |c| ≤ 1) : |c ^ 2 / 4| ≤ |c| := by
  rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [abs_nonneg c]

lemma Sma.s_le (H : Sma a c F V K) (P Q : ℝ²) : |s a c F V P - s a c F V Q| ≤ 1 / 2 * ‖P - Q‖ := by
  have hK := H.hK
  have h1 := H.F P Q
  have h2 := H.V' P Q 0
  have h3 := abs_coord_le (P - Q) 1
  have h4 := c_sq H.c1
  have e : s a c F V P - s a c F V Q =
      -(a * (P - Q) 1) + c * (F P - F Q) + c ^ 2 / 4 * (V P 0 - V Q 0) := by
    rw [s, s]
    change _ = -(a * (P 1 - Q 1)) + _ + _
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_neg, abs_mul, abs_mul, abs_mul]
  calc _ ≤ |a| * ‖P - Q‖ + |c| * (K * ‖P - Q‖) + |c| * (K * ‖P - Q‖) := by gcongr
    _ = (|a| + |c| * (2 * K)) * ‖P - Q‖ := by ring
    _ ≤ _ := by
      have := H.sm
      gcongr

/-- **The map is a bi-Lipschitz homeomorphism.** -/
theorem Sma.exists_homeo (H : Sma a c F V K) : ∃ Φ : ℝ² ≃ₜ ℝ², (∀ Q, Φ Q = map a c F V Q) ∧
    ∀ P Q, 1 / 2 * ‖P - Q‖ ≤ ‖Φ P - Φ Q‖ ∧ ‖Φ P - Φ Q‖ ≤ 2 * ‖P - Q‖ := by
  have key : ∀ P Q, ‖map a c F V P - map a c F V Q - (P - Q)‖ ≤ 1 / 2 * ‖P - Q‖ := fun P Q ↦ by
    have e1 : map a c F V P - map a c F V Q - (P - Q) = (s a c F V P - s a c F V Q) • e 0 := by
      rw [map, map]
      module
    rw [e1, norm_smul, e_zero.1, mul_one]
    exact H.s_le P Q
  have hA : ApproximatesLinearOn (map a c F V) ((ContinuousLinearEquiv.refl ℝ ℝ² : ℝ² ≃L[ℝ] ℝ²) :
      ℝ² →L[ℝ] ℝ²) univ (1 / 2 : ℝ≥0) := fun P _ Q _ ↦ by simpa using key P Q
  have hc : Subsingleton ℝ² ∨
      (1 / 2 : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ ℝ²).symm : ℝ² →L[ℝ] ℝ²)‖₊⁻¹ := .inr (by
    have h1 : ‖((ContinuousLinearEquiv.refl ℝ ℝ²).symm : ℝ² →L[ℝ] ℝ²)‖₊ = 1 := by
      change ‖ContinuousLinearMap.id ℝ ℝ²‖₊ = 1
      exact Subtype.ext ContinuousLinearMap.norm_id
    rw [h1, inv_one]
    exact NNReal.half_lt_self one_ne_zero)
  refine ⟨hA.toHomeomorph _ hc, fun Q ↦ rfl, fun P Q ↦ ?_⟩
  change _ ≤ ‖map a c F V P - map a c F V Q‖ ∧ ‖map a c F V P - map a c F V Q‖ ≤ _
  have h1 := key P Q
  have h2 := norm_sub_norm_le (P - Q) (P - Q - (map a c F V P - map a c F V Q))
  rw [sub_sub_cancel, norm_sub_rev (P - Q)] at h2
  have h3 := norm_add_le (map a c F V P - map a c F V Q - (P - Q)) (P - Q)
  rw [sub_add_cancel] at h3
  have := norm_nonneg (P - Q)
  constructor <;> linarith

/-- The derivative of the displacement. -/
noncomputable def ds (a c : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (Q : ℝ²) : ℝ² →L[ℝ] ℝ :=
  -(a • co 1) + c • fderiv ℝ F Q + (c ^ 2 / 4) • fderiv ℝ (comps V 0) Q

noncomputable def dm (a c : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (Q : ℝ²) : ℝ² →L[ℝ] ℝ² :=
  ContinuousLinearMap.id ℝ ℝ² + (ds a c F V Q).smulRight (e 0)

lemma dm_apply (Q d : ℝ²) : dm a c F V Q d 0 = d 0 + ds a c F V Q d ∧ dm a c F V Q d 1 = d 1 := by
  have : dm a c F V Q d = d + ds a c F V Q d • e 0 := rfl
  rw [this]
  change d 0 + ds a c F V Q d * (e 0 : ℝ²) 0 = _ ∧ d 1 + ds a c F V Q d * (e 0 : ℝ²) 1 = _
  rw [e_zero.2.1, e_zero.2.2]
  constructor <;> ring

lemma hasFDerivAt_map {Q : ℝ²} (hF : DifferentiableAt ℝ F Q)
    (hV : DifferentiableAt ℝ (comps V 0) Q) : HasFDerivAt (map a c F V) (dm a c F V Q) Q := by
  have h1 : HasFDerivAt (s a c F V) (ds a c F V Q) Q :=
    (((hasFDerivAt_co 1 Q).const_mul a).neg.add (hF.hasFDerivAt.const_mul c)).add
      (hV.hasFDerivAt.const_mul (c ^ 2 / 4))
  exact (hasFDerivAt_id Q).add (h1.smul_const (e 0))

/-- The new pair. -/
noncomputable def g (c : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (Φ : ℝ² ≃ₜ ℝ²)
    (x : ℝ²) : ℝ := sc c F V (Φ.symm x)
noncomputable def v (a : ℝ) (V : ℝ² → ℝ²) (Φ : ℝ² ≃ₜ ℝ²) (x : ℝ²) : ℝ² := ve a V (Φ.symm x)

variable {Φ : ℝ² ≃ₜ ℝ²}

section

variable (hΦ : ∀ Q, Φ Q = map a c F V Q)
  (hb : ∀ P Q, 1 / 2 * ‖P - Q‖ ≤ ‖Φ P - Φ Q‖ ∧ ‖Φ P - Φ Q‖ ≤ 2 * ‖P - Q‖)
include hΦ hb

lemma dm_bounds {Q : ℝ²} (hF : DifferentiableAt ℝ F Q) (hV : DifferentiableAt ℝ (comps V 0) Q)
    (d : ℝ²) : 1 / 2 * ‖d‖ ≤ ‖dm a c F V Q d‖ ∧ ‖dm a c F V Q d‖ ≤ 2 * ‖d‖ := by
  have hd : HasFDerivAt Φ (dm a c F V Q) Q :=
    (hasFDerivAt_map hF hV).congr_of_eventuallyEq (.of_forall hΦ)
  have h1 : HasDerivAt (fun t : ℝ ↦ Φ (Q + t • d)) (dm a c F V Q d) 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ Q + t • d) d 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add Q
      rwa [one_smul] at this
    have h3 : HasFDerivAt Φ (dm a c F V Q) (Q + (0 : ℝ) • d) := by rwa [zero_smul, add_zero]
    exact h3.comp_hasDerivAt 0 h2
  have h4 := (h1.tendsto_slope_zero).norm
  simp only [zero_add, zero_smul, add_zero] at h4
  have h5 : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      1 / 2 * ‖d‖ ≤ ‖t⁻¹ • (Φ (Q + t • d) - Φ Q)‖ ∧ ‖t⁻¹ • (Φ (Q + t • d) - Φ Q)‖ ≤ 2 * ‖d‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < |t| := abs_pos.2 ht
    obtain ⟨b1, b2⟩ := hb (Q + t • d) Q
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at b1 b2
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    constructor
    · rw [inv_mul_eq_div, le_div_iff₀ ht0]
      linarith
    · rw [inv_mul_eq_div, div_le_iff₀ ht0]
      linarith
  exact ⟨ge_of_tendsto h4 (h5.mono fun _ h ↦ h.1), le_of_tendsto h4 (h5.mono fun _ h ↦ h.2)⟩

/-- **The derivatives of the new pair**, and the invariance (6.11) of the defect. -/
theorem pull {Q : ℝ²} (hF : DifferentiableAt ℝ F Q) (hV : ∀ j, DifferentiableAt ℝ (comps V j) Q) :
    DifferentiableAt ℝ (g c F V Φ) (Φ Q) ∧ (∀ j, DifferentiableAt ℝ (comps (v a V Φ) j) (Φ Q)) ∧
    (∀ d, fderiv ℝ (g c F V Φ) (Φ Q) (dm a c F V Q d) =
    fderiv ℝ F Q d + c / 2 * fderiv ℝ (comps V 0) Q d) ∧
    ∀ d, qs (g c F V Φ) (comps (v a V Φ)) (Φ Q) (dm a c F V Q d) = qs F (comps V) Q d := by
  have hd : HasFDerivAt Φ (dm a c F V Q) Q :=
    (hasFDerivAt_map hF (hV 0)).congr_of_eventuallyEq (.of_forall hΦ)
  have hinj : Function.Injective (dm a c F V Q : ℝ² →ₗ[ℝ] ℝ²) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd0
    have h1 := (dm_bounds hΦ hb hF (hV 0) d).1
    rw [show dm a c F V Q d = 0 from hd0, norm_zero] at h1
    exact norm_le_zero_iff.1 (by linarith)
  obtain ⟨E, hE⟩ : ∃ E : ℝ² ≃L[ℝ] ℝ², (E : ℝ² →L[ℝ] ℝ²) = dm a c F V Q :=
    ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, by ext1 d; rfl⟩
  have hs : HasFDerivAt Φ.symm (E.symm : ℝ² →L[ℝ] ℝ²) (Φ Q) := by
    refine HasFDerivAt.of_local_left_inverse (f := Φ) (Φ.symm.continuous.continuousAt) ?_
        (.of_forall fun y ↦ Φ.apply_symm_apply y)
    rw [Φ.symm_apply_apply, hE]
    exact hd
  have key : ∀ {f : ℝ² → ℝ} {L : ℝ² →L[ℝ] ℝ}, HasFDerivAt f L Q →
      HasFDerivAt (fun x ↦ f (Φ.symm x)) (L.comp (E.symm : ℝ² →L[ℝ] ℝ²)) (Φ Q) := fun {f L} hf ↦ by
      have h1 : HasFDerivAt f L (Φ.symm (Φ Q)) := by rwa [Φ.symm_apply_apply]
      exact h1.comp (Φ Q) hs
  have hEd : ∀ d, E.symm (dm a c F V Q d) = d := fun d ↦ by
    rw [← hE]
    exact E.symm_apply_apply d
  have kg : HasFDerivAt (g c F V Φ) _ (Φ Q) :=
    key (hF.hasFDerivAt.add ((hV 0).hasFDerivAt.const_mul (c / 2)))
  have k0 : HasFDerivAt (comps (v a V Φ) 0) _ (Φ Q) := key (hV 0).hasFDerivAt
  have k1 : HasFDerivAt (comps (v a V Φ) 1) _ (Φ Q) :=
    key ((hV 1).hasFDerivAt.add ((hV 0).hasFDerivAt.const_mul a))
  have dg : ∀ d, fderiv ℝ (g c F V Φ) (Φ Q) (dm a c F V Q d) =
      fderiv ℝ F Q d + c / 2 * fderiv ℝ (comps V 0) Q d := fun d ↦ by
    rw [kg.fderiv]
    change (fderiv ℝ F Q + (c / 2) • fderiv ℝ (comps V 0) Q) (E.symm (dm a c F V Q d)) = _
    rw [hEd]
    rfl
  refine ⟨kg.differentiableAt, Fin.forall_fin_two.2 ⟨k0.differentiableAt, k1.differentiableAt⟩,
    dg, fun d ↦ ?_⟩
  rw [qs, qs, dg, k0.fderiv, k1.fderiv, (dm_apply Q d).1, (dm_apply Q d).2]
  change fderiv ℝ (comps V 0) Q (E.symm (dm a c F V Q d)) * _ +
    (fderiv ℝ (comps V 1) Q + a • fderiv ℝ (comps V 0) Q) (E.symm (dm a c F V Q d)) * _ - _ = _
  rw [hEd]
  change fderiv ℝ (comps V 0) Q d *
    (d 0 + (-(a * d 1) + c * fderiv ℝ F Q d + c ^ 2 / 4 * fderiv ℝ (comps V 0) Q d)) +
    (fderiv ℝ (comps V 1) Q d + a * fderiv ℝ (comps V 0) Q d) * d 1 - _ = _
  ring

/-- **The second derivatives of the new scalar.** -/
theorem hess (H : Sma a c F V K) {A A' : ℝ} (hA : 0 ≤ A)
    (hA' : 0 ≤ A') {Q : ℝ²} (hF : ∀ᶠ P in 𝓝 Q, DifferentiableAt ℝ F P)
    (hV : ∀ j, ∀ᶠ P in 𝓝 Q, DifferentiableAt ℝ (comps V j) P) (h1 : Lp A (fderiv ℝ F) Q)
    (h2 : Lp A' (fderiv ℝ (comps V 0)) Q) : (∀ᶠ x in 𝓝 (Φ Q), DifferentiableAt ℝ (g c F V Φ) x) ∧
    Lp (4 * (1 + 4 * K) * (A + A')) (fderiv ℝ (g c F V Φ)) (Φ Q) := by
  have hK := H.hK
  have hcs : Tendsto Φ.symm (𝓝 (Φ Q)) (𝓝 Q) := by
    have := Φ.symm.continuous.tendsto (Φ Q)
    rwa [Φ.symm_apply_apply] at this
  have hall : ∀ᶠ P in 𝓝 Q, DifferentiableAt ℝ F P ∧ ∀ j, DifferentiableAt ℝ (comps V j) P := by
    filter_upwards [hF, hV 0, hV 1] with P p1 p2 p3 using ⟨p1, Fin.forall_fin_two.2 ⟨p2, p3⟩⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hcs.eventually hall] with x hx
    have := (pull hΦ hb hx.1 hx.2).1
    rwa [Φ.apply_symm_apply] at this
  -- the gradient of the new scalar
  have hQ := hall.self_of_nhds
  have hgl : ‖fderiv ℝ (g c F V Φ) (Φ Q)‖ ≤ 4 * K := by
    have hL : LipschitzWith (4 * K).toNNReal (g c F V Φ) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      have b1 := (hb (Φ.symm x) (Φ.symm y)).1
      rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at b1
      have e1 : g c F V Φ x - g c F V Φ y =
          (F (Φ.symm x) - F (Φ.symm y)) + c / 2 * (V (Φ.symm x) 0 - V (Φ.symm y) 0) := by
        rw [g, g, sc, sc]
        ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_two]
      have b2 := H.F (Φ.symm x) (Φ.symm y)
      have b3 := H.V' (Φ.symm x) (Φ.symm y) 0
      have b4 : |c| / 2 * |V (Φ.symm x) 0 - V (Φ.symm y) 0| ≤ 1 * (K * ‖Φ.symm x - Φ.symm y‖) := by
        have := H.c1
        gcongr
        linarith
      have b5 : K * ‖Φ.symm x - Φ.symm y‖ ≤ K * (2 * ‖x - y‖) := by gcongr; linarith
      linarith
    have := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := Φ Q)
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  filter_upwards [hcs.eventually hall, hcs.eventually h1, hcs.eventually h2] with x hx x1 x2
  obtain ⟨P, hP⟩ : ∃ P, P = Φ.symm x := ⟨_, rfl⟩
  have hxP : x = Φ P := by rw [hP, Φ.apply_symm_apply]
  rw [← hP] at hx x1 x2
  rw [hxP]
  have b1 := (hb P Q).1
  obtain ⟨t, ht⟩ : ∃ t, t = ‖P - Q‖ := ⟨_, rfl⟩
  rw [← ht] at x1 x2 b1
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  -- the difference, in the direction `dm P d`
  have key : ∀ d, |(fderiv ℝ (g c F V Φ) (Φ P) - fderiv ℝ (g c F V Φ) (Φ Q)) (dm a c F V P d)| ≤
      (1 + 4 * K) * (A + A') * t * ‖d‖ := fun d ↦ by
    have k1 := (pull hΦ hb hx.1 hx.2).2.2.1 d
    have k2 := (pull hΦ hb hQ.1 hQ.2).2.2.1 d
    have u1 := (fderiv ℝ F P - fderiv ℝ F Q).le_of_opNorm_le x1 d
    have u2 := (fderiv ℝ (comps V 0) P - fderiv ℝ (comps V 0) Q).le_of_opNorm_le x2 d
    rw [Real.norm_eq_abs, sub_apply] at u1 u2
    have hds : ds a c F V P d - ds a c F V Q d = c * (fderiv ℝ F P d - fderiv ℝ F Q d) +
        c ^ 2 / 4 * (fderiv ℝ (comps V 0) P d - fderiv ℝ (comps V 0) Q d) := by
      change (-(a * d 1) + c * fderiv ℝ F P d + c ^ 2 / 4 * fderiv ℝ (comps V 0) P d) -
        (-(a * d 1) + c * fderiv ℝ F Q d + c ^ 2 / 4 * fderiv ℝ (comps V 0) Q d) = _
      ring
    have c1 := H.c1
    have c2 := (c_sq c1).trans c1
    have hds' : |ds a c F V P d - ds a c F V Q d| ≤ (A + A') * t * ‖d‖ := by
      rw [hds]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have w1 : |c| * |fderiv ℝ F P d - fderiv ℝ F Q d| ≤ 1 * (A * t * ‖d‖) := by gcongr
      have w2 : |c ^ 2 / 4| * |fderiv ℝ (comps V 0) P d - fderiv ℝ (comps V 0) Q d| ≤
          1 * (A' * t * ‖d‖) := by gcongr
      linarith
    have e2 : dm a c F V P d = dm a c F V Q d + (ds a c F V P d - ds a c F V Q d) • e 0 := by
      change d + ds a c F V P d • e 0 = d + ds a c F V Q d • e 0 + _
      module
    have e3 : (fderiv ℝ (g c F V Φ) (Φ P) - fderiv ℝ (g c F V Φ) (Φ Q)) (dm a c F V P d) =
        (fderiv ℝ F P d - fderiv ℝ F Q d) + c / 2 * (fderiv ℝ (comps V 0) P d - fderiv ℝ (comps V 0)
        Q d) - (ds a c F V P d - ds a c F V Q d) * fderiv ℝ (g c F V Φ) (Φ Q) (e 0) := by
      rw [sub_apply, k1]
      conv_lhs => rw [e2, map_add, k2, map_smul, smul_eq_mul]
      ring
    rw [e3]
    have u3 : |fderiv ℝ (g c F V Φ) (Φ Q) (e 0)| ≤ 4 * K := by
      have := (fderiv ℝ (g c F V Φ) (Φ Q)).le_of_opNorm_le hgl (e 0)
      rwa [e_zero.1, mul_one] at this
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_mul, abs_div, abs_two]
    have w1 :
        |c| / 2 * |fderiv ℝ (comps V 0) P d - fderiv ℝ (comps V 0) Q d| ≤ 1 * (A' * t * ‖d‖) := by
      gcongr
      linarith
    have w2 := mul_le_mul hds' u3 (abs_nonneg _) (by positivity)
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d' ↦ ?_
  -- `d'` is of the form `dm P d`
  have hinj : Function.Injective (dm a c F V P : ℝ² →ₗ[ℝ] ℝ²) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd0
    have h1 := (dm_bounds hΦ hb hx.1 (hx.2 0) d).1
    rw [show dm a c F V P d = 0 from hd0, norm_zero] at h1
    exact norm_le_zero_iff.1 (by linarith)
  obtain ⟨d, rfl⟩ := LinearMap.injective_iff_surjective.1 hinj d'
  have h3 := (dm_bounds hΦ hb hx.1 (hx.2 0) d).1
  refine (key d).trans ?_
  change _ ≤ _ * ‖dm a c F V P d‖
  calc
    (1 + 4 * K) * (A + A') * t * ‖d‖ ≤
        (1 + 4 * K) * (A + A') * (2 * ‖Φ P - Φ Q‖) * (2 * ‖dm a c F V P d‖) := by
        gcongr <;> linarith
    _ = _ := by ring

end

/-- The area of the image. -/
lemma volume_image (hb : ∀ P Q, ‖Φ P - Φ Q‖ ≤ 2 * ‖P - Q‖)
    (S : Set ℝ²) : volume (Φ '' S) ≤ 4 * volume S := by
  have hL : LipschitzWith 2 Φ := LipschitzWith.of_dist_le_mul fun P Q ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hb P Q
  have h2 : ((Module.finrank ℝ ℝ² : ℕ) : ℝ) = 2 := by simp
  have hH : (μH[2] : Measure ℝ²).IsAddHaarMeasure := by
    rw [← h2]
    infer_instance
  have h1 := hL.hausdorffMeasure_image_le (d := 2) (by norm_num) S
  have e1 := Measure.isAddLeftInvariant_eq_smul (volume : Measure ℝ²) (μH[2] : Measure ℝ²)
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, (volume : Measure ℝ²) = k • (μH[2] : Measure ℝ²) := ⟨_, e1⟩
  rw [hk, _root_.smul_apply, _root_.smul_apply, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
    smul_eq_mul]
  calc (k : ℝ≥0∞) * μH[2] (Φ '' S) ≤ k * (((2 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) * μH[2] S) := by gcongr
    _ = 4 * (k * μH[2] S) := by
      have : (((2 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ)) = 4 := by
        rw [ENNReal.rpow_two]
        norm_num
      rw [this]
      ring

end Chg

end Confinement
