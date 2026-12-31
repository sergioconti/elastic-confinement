/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Angle
import Confinement.Filling.Vertex

/-!
# Changes of coordinates

[CM], proof of Lemma 5.1. A side can be read from each of its two ends. Here we show that the pair
along the side does not depend on this choice, and that the gauge at a vertex can be written without
coordinates.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma fderiv_pull {F : Frame} {V : ℝ² → ℝ²} {y : ℝ²} (hV : DifferentiableAt ℝ V (F.loc y)) :
    HasFDerivAt (F.pull V) ((F.R.symm.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²).comp
      ((fderiv ℝ V (F.loc y)).comp (F.R.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²))) y :=
  F.R.symm.toContinuousLinearEquiv.hasFDerivAt.comp y
    (hV.hasFDerivAt.comp y (F.hasFDerivAt_loc y))

/-- The defect does not depend on the coordinates. -/
lemma qs_loc {F : Frame} {G : ℝ² → ℝ} {V : ℝ² → ℝ²} {y : ℝ²}
    (hG : DifferentiableAt ℝ G (F.loc y)) (hV : DifferentiableAt ℝ V (F.loc y)) (d : ℝ²) :
    qs (fun q ↦ G (F.loc q)) (comps (F.pull V)) y d = qs G (comps V) (F.loc y) (F.R d) := by
  have h3 := fderiv_pull hV
  rw [qs_eq_inner hV, qs_eq_inner h3.differentiableAt, h3.fderiv, fderiv_loc hG]
  have h5 : inner ℝ (F.R.symm (fderiv ℝ V (F.loc y) (F.R d))) d =
      inner ℝ (fderiv ℝ V (F.loc y) (F.R d)) (F.R d) := by
    rw [← F.R.inner_map_map, F.R.apply_symm_apply]
  change inner ℝ (F.R.symm (fderiv ℝ V (F.loc y) (F.R d))) d - _ = _
  rw [h5]
  rfl

/-- The coordinates `(ℓ - x, y)`. -/
noncomputable def rv (ℓ : ℝ) : Frame := ⟨!₂[ℓ, 0], refR Real.pi⟩

lemma rv_R (ℓ : ℝ) (q : ℝ²) : (rv ℓ).R q 0 = -q 0 ∧ (rv ℓ).R q 1 = q 1 := by
  constructor
  · change refR Real.pi q 0 = _
    rw [refR_zero]
    simp
  · change refR Real.pi q 1 = _
    rw [refR_one]
    simp

lemma rv_loc (ℓ : ℝ) (q : ℝ²) : (rv ℓ).loc q 0 = ℓ - q 0 ∧ (rv ℓ).loc q 1 = q 1 := by
  obtain ⟨h0, h1⟩ := rv_R ℓ (q - !₂[ℓ, 0])
  constructor
  · change (rv ℓ).R (q - !₂[ℓ, 0]) 0 = _
    rw [h0]
    simp
  · change (rv ℓ).R (q - !₂[ℓ, 0]) 1 = _
    rw [h1]
    simp

lemma rv_symm (ℓ : ℝ) (q : ℝ²) : (rv ℓ).R.symm q = (rv ℓ).R q := refR_symm _ _

lemma rv_rv (ℓ : ℝ) (q : ℝ²) : (rv ℓ).loc ((rv ℓ).loc q) = q := by
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, (rv_loc ℓ _).1]
    ring
  · simp only [Fin.mk_one, (rv_loc ℓ _).2]

section

variable {M ℓ : ℝ} {g : ℝ² → ℝ} {V : ℝ² → ℝ²} {κ m : ℝ → ℝ} {q : ℝ²}

lemma rv_mem (hq : q ∈ sideN M ℓ) : (rv ℓ).loc q ∈ sideN M ℓ := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [(rv_loc ℓ q).1]; linarith
  · rw [(rv_loc ℓ q).1]; linarith
  · rw [(rv_loc ℓ q).2]; exact h3

lemma fderiv2_loc {F : Frame} (h : ContDiffAt ℝ 2 g (F.loc q)) (u v : ℝ²) :
    fderiv ℝ (fderiv ℝ fun q ↦ g (F.loc q)) q u v =
      fderiv ℝ (fderiv ℝ g) (F.loc q) (F.R u) (F.R v) := by
  have h1 : fderiv ℝ (fun q ↦ g (F.loc q)) =ᶠ[𝓝 q] fun q ↦
      (fderiv ℝ g (F.loc q)).comp (F.R.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²) := by
    filter_upwards [F.continuous_loc.continuousAt.eventually (h.eventually (by simp))] with z hz
    exact fderiv_loc (hz.differentiableAt (by simp))
  have h2 := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.comp q
    (F.hasFDerivAt_loc q)
  have h3 := h2.clm_comp (hasFDerivAt_const (F.R.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²) q)
  rw [(h3.congr_of_eventuallyEq h1).fderiv]
  simp

/-- A side, read from the other end. -/
theorem Side.rev (S : Side M ℓ g V κ m) (hM : 1 ≤ M) : Side M ℓ (fun q ↦ g ((rv ℓ).loc q))
    ((rv ℓ).pull V) (fun x ↦ κ (ℓ - x)) (fun x ↦ -m (ℓ - x)) := by
  have sl : ContDiff ℝ 2 (rv ℓ).loc := by
    unfold Frame.loc
    exact (rv ℓ).R.contDiff.comp (contDiff_id.sub contDiff_const)
  have hI : ∀ x ∈ Ioo (-(1 / M)) (ℓ + 1 / M), ℓ - x ∈ Ioo (-(1 / M)) (ℓ + 1 / M) := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have dg : ∀ q ∈ sideN M ℓ, DifferentiableAt ℝ g ((rv ℓ).loc q) := fun q hq ↦
    (S.smooth_g _ (rv_mem hq)).differentiableAt (by simp)
  have dV : ∀ q ∈ sideN M ℓ, DifferentiableAt ℝ V ((rv ℓ).loc q) := fun q hq ↦
    (S.smooth_V _ (rv_mem hq)).differentiableAt (by simp)
  have dd : ∀ (f : ℝ → ℝ) x, deriv (fun x ↦ f (ℓ - x)) x = -deriv f (ℓ - x) := fun f x ↦
    deriv_comp_const_sub f ℓ x
  have dd2 : ∀ (f : ℝ → ℝ) x, deriv (deriv fun x ↦ f (ℓ - x)) x = deriv (deriv f) (ℓ - x) :=
    fun f x ↦ by
      rw [show deriv (fun x ↦ f (ℓ - x)) = fun x ↦ -deriv f (ℓ - x) from funext (dd f),
        deriv.fun_neg, dd, neg_neg]
  have sc : ∀ f : ℝ → ℝ, (∀ x ∈ Ioo (-(1 / M)) (ℓ + 1 / M), ContDiffAt ℝ 2 f x) →
      ∀ x ∈ Ioo (-(1 / M)) (ℓ + 1 / M), ContDiffAt ℝ 2 (fun x ↦ f (ℓ - x)) x := fun f hf x hx ↦
    (hf _ (hI x hx)).comp x (contDiffAt_const.sub contDiffAt_id)
  refine ⟨fun q hq ↦ (S.smooth_g _ (rv_mem hq)).comp q sl.contDiffAt, fun q hq ↦
    (rv ℓ).R.symm.contDiff.contDiffAt.comp q ((S.smooth_V _ (rv_mem hq)).comp q sl.contDiffAt),
    fun q hq d ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq q' hq' ↦ ?_, fun x hx u v ↦ ?_,
    sc κ S.smooth_κ, fun x hx ↦ (sc m S.smooth_m x hx).neg, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ S.κ_ge _ (hI x hx)⟩
  · rw [qs_loc (dg q hq) (dV q hq)]
    exact S.exact _ (rv_mem hq) _
  · rw [fderiv_loc (dg q hq)]
    exact (norm_comp_R _).trans (S.grad_g _ (rv_mem hq))
  · rw [(fderiv_pull (dV q hq)).fderiv]
    have h0 := S.grad_V _ (rv_mem hq)
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h0) fun d ↦ ?_
    change ‖(rv ℓ).R.symm (fderiv ℝ V ((rv ℓ).loc q) ((rv ℓ).R d))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    have := (fderiv ℝ V ((rv ℓ).loc q)).le_of_opNorm_le h0 ((rv ℓ).R d)
    rwa [LinearIsometryEquiv.norm_map] at this
  · have h0 := S.hess_lip _ (rv_mem hq) _ (rv_mem hq')
    rw [Frame.norm_loc_sub] at h0
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
    rw [sub_apply, sub_apply, fderiv2_loc (S.smooth_g _ (rv_mem hq)),
      fderiv2_loc (S.smooth_g _ (rv_mem hq'))]
    have h1 := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ g) ((rv ℓ).loc q) -
      fderiv ℝ (fderiv ℝ g) ((rv ℓ).loc q')) ((rv ℓ).R u) ((rv ℓ).R v)
    rw [sub_apply, sub_apply, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h1
    exact h1.trans (by gcongr)
  · have h1 : (rv ℓ).loc !₂[x, 0] = !₂[ℓ - x, 0] := by
      ext j
      fin_cases j
      · simp [(rv_loc ℓ _).1]
      · simp [(rv_loc ℓ _).2]
    have h2 : ContDiffAt ℝ 2 g ((rv ℓ).loc !₂[x, 0]) := by
      rw [h1]
      have h0 : 0 < 1 / M := by positivity
      exact S.smooth_g _ ⟨by simpa using hI x hx, by simpa using h0⟩
    rw [fderiv2_loc h2, h1, S.hess_side _ (hI x hx), (rv_R ℓ u).1, (rv_R ℓ u).2, (rv_R ℓ v).1,
      (rv_R ℓ v).2]
    ring
  · rw [dd κ, dd2 κ, abs_neg]
    exact S.bd_κ _ (hI x hx)
  · have h1 : deriv (fun x ↦ -m (ℓ - x)) = fun x ↦ deriv m (ℓ - x) := funext fun x ↦ by
      rw [deriv.fun_neg, dd, neg_neg]
    rw [h1, dd (deriv m), abs_neg, abs_neg]
    exact S.bd_m _ (hI x hx)

lemma ordG_rev (g : ℝ² → ℝ) (κ : ℝ → ℝ) (ℓ : ℝ) (q : ℝ²) :
    ordG (fun q ↦ g ((rv ℓ).loc q)) (fun x ↦ κ (ℓ - x)) q = ordG g κ ((rv ℓ).loc q) := by
  simp only [ordG, ordL, (rv_loc ℓ q).1, (rv_loc ℓ q).2]

lemma ordV_rev (hg : DifferentiableAt ℝ g ((rv ℓ).loc q)) :
    ordV (fun q ↦ g ((rv ℓ).loc q)) ((rv ℓ).pull V) (fun x ↦ κ (ℓ - x)) (fun x ↦ -m (ℓ - x)) q =
      (rv ℓ).pull (ordV g V κ m) q := by
  have h1 : ∀ j, fderiv ℝ (fun q ↦ g ((rv ℓ).loc q)) q (e j) =
      fderiv ℝ g ((rv ℓ).loc q) ((rv ℓ).R (e j)) := fun j ↦ by
    rw [fderiv_loc hg]
    rfl
  have h2 : (rv ℓ).R (e 0) = -(e 0 : ℝ²) := by
    ext j
    fin_cases j
    · simp [(rv_R ℓ _).1, e]
    · simp [(rv_R ℓ _).2, e]
  have h3 : (rv ℓ).R (e 1) = (e 1 : ℝ²) := by
    ext j
    fin_cases j
    · simp [(rv_R ℓ _).1, e]
    · simp [(rv_R ℓ _).2, e]
  ext j
  simp only [ordV, Frame.pull, rv_symm, h1]
  fin_cases j
  · simp only [Fin.zero_eta, (rv_R ℓ _).1, h2, map_neg, ordL, ordW, ite_true, (rv_loc ℓ q).1,
      (rv_loc ℓ q).2]
    ring
  · simp only [Fin.mk_one, (rv_R ℓ _).2, h3, ordL, ordW, one_ne_zero, ite_false, (rv_loc ℓ q).1,
      (rv_loc ℓ q).2]
    ring

end

/-! ### Frames -/

/-- The frame with origin at the other end of a segment of length `ℓ`. -/
noncomputable def Frame.rev (F : Frame) (ℓ : ℝ) : Frame :=
  ⟨F.R.symm !₂[ℓ, 0] + F.p, F.R.trans (rv ℓ).R⟩

lemma Frame.rev_loc (F : Frame) (ℓ : ℝ) (z : ℝ²) : (F.rev ℓ).loc z = (rv ℓ).loc (F.loc z) := by
  change (rv ℓ).R (F.R (z - (F.R.symm !₂[ℓ, 0] + F.p))) = (rv ℓ).R (F.R (z - F.p) - !₂[ℓ, 0])
  rw [show z - (F.R.symm !₂[ℓ, 0] + F.p) = (z - F.p) - F.R.symm !₂[ℓ, 0] by abel, map_sub F.R,
    F.R.apply_symm_apply]

lemma Frame.rev_pull (F : Frame) (ℓ : ℝ) (V : ℝ² → ℝ²) :
    (F.rev ℓ).pull ((rv ℓ).pull V) = F.pull V := funext fun z ↦ by
  rw [Frame.pull, Frame.rev_loc, Frame.pull, rv_rv]
  change F.R.symm ((rv ℓ).R.symm ((rv ℓ).R.symm _)) = _
  rw [rv_symm, rv_symm]
  have := refR_refR Real.pi (V (F.loc z))
  change F.R.symm (refR Real.pi (refR Real.pi _)) = _
  rw [this]
  rfl

/-- The point with given coordinates. -/
noncomputable def Frame.pt (F : Frame) (w : ℝ²) : ℝ² := F.R.symm w + F.p

lemma Frame.loc_pt (F : Frame) (w : ℝ²) : F.loc (F.pt w) = w := by simp [Frame.loc, Frame.pt]

lemma Frame.pt_loc (F : Frame) (z : ℝ²) : F.pt (F.loc z) = z := by simp [Frame.loc, Frame.pt]

lemma Frame.loc_p (F : Frame) : F.loc F.p = 0 := by simp [Frame.loc]

lemma Frame.norm_loc (F : Frame) (z : ℝ²) : ‖F.loc z‖ = ‖z - F.p‖ := F.R.norm_map _

/-- The inverse change of coordinates. -/
noncomputable def Frame.inv (F : Frame) : Frame := ⟨F.loc 0, F.R.symm⟩

lemma Frame.inv_loc (F : Frame) (w : ℝ²) : F.inv.loc w = F.pt w := by
  simp [Frame.loc, Frame.inv, Frame.pt]

/-! ### The gauge at a vertex -/

/-- The gradient, as a vector. -/
noncomputable def gradv (T : ℝ² →L[ℝ] ℝ) : ℝ² := WithLp.toLp 2 fun k ↦ T (e k)

lemma inner_gradv (T : ℝ² →L[ℝ] ℝ) (d : ℝ²) : inner ℝ (gradv T) d = T d := by
  rw [clm_co T d, EuclideanSpace.inner_eq_star_dotProduct]
  simp [gradv, dotProduct, Fin.sum_univ_two]
  ring

/-- The gauge at a vertex, without coordinates. -/
theorem gauge_loc {F : Frame} {g : ℝ² → ℝ} {V : ℝ² → ℝ²} (hg : DifferentiableAt ℝ g 0)
    (hV : DifferentiableAt ℝ V 0) (G : ℝ² → ℝ) (W : ℝ² → ℝ²) (z : ℝ²) :
    gaG (g 0) (fderiv ℝ g 0) G (F.loc z) = g (F.loc F.p) +
      fderiv ℝ (fun q ↦ g (F.loc q)) F.p (z - F.p) + G (F.loc z) ∧
    F.pull (gaV (fderiv ℝ g 0) (V 0) (fderiv ℝ V 0) G W) z = F.pull V F.p +
      fderiv ℝ (F.pull V) F.p (z - F.p) +
      (2 * G (F.loc z)) • gradv (fderiv ℝ (fun q ↦ g (F.loc q)) F.p) + F.pull W z := by
  have h0 : F.loc F.p = 0 := by simp [Frame.loc]
  have hg' : DifferentiableAt ℝ g (F.loc F.p) := by rwa [h0]
  have hV' : DifferentiableAt ℝ V (F.loc F.p) := by rwa [h0]
  have h1 : gradv (fderiv ℝ (fun q ↦ g (F.loc q)) F.p) = F.R.symm (gradv (fderiv ℝ g 0)) := by
    refine ext_inner_right ℝ fun d ↦ ?_
    rw [inner_gradv, fderiv_loc hg', h0, ← F.R.inner_map_map, F.R.apply_symm_apply, inner_gradv]
    rfl
  constructor
  · rw [fderiv_loc hg', h0]
    rfl
  · rw [(fderiv_pull hV').fderiv, h1]
    simp only [Frame.pull, gaV, h0, map_add, map_smul]
    rfl

end Confinement
