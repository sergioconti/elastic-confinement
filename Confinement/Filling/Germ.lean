/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Core

/-!
# Local estimates for pairs, and their consequences

The estimates for a pair near the boundary are stated at each point, in a form which depends only on
the pair in a neighborhood of the point. Then pairs which are constructed in different regions, and
agree where the regions overlap, can be put together without further estimates.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- `f` is Lipschitz at the point `y`, with constant `K`. -/
def Lp {E : Type*} [NormedAddCommGroup E] (K : ℝ) (f : ℝ² → E) (y : ℝ²) : Prop :=
  ∀ᶠ z in 𝓝 y, ‖f z - f y‖ ≤ K * ‖z - y‖

section Lp

variable {E : Type*} [NormedAddCommGroup E] {K K' : ℝ} {f f' : ℝ² → E} {y : ℝ²}

lemma Lp.mono (h : Lp K f y) (hK : K ≤ K') : Lp K' f y :=
  Filter.Eventually.mono h fun z hz ↦ hz.trans (by gcongr)

lemma Lp.congr (h : Lp K f y) (hf : f' =ᶠ[𝓝 y] f) : Lp K f' y := by
  filter_upwards [h, hf] with z hz hzf
  rwa [hzf, hf.self_of_nhds]

lemma Lp.add (h : Lp K f y) (h' : Lp K' f' y) : Lp (K + K') (fun z ↦ f z + f' z) y := by
  filter_upwards [h, h'] with z hz hz'
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hz hz')

lemma Lp.sub (h : Lp K f y) (h' : Lp K' f' y) : Lp (K + K') (fun z ↦ f z - f' z) y := by
  filter_upwards [h, h'] with z hz hz'
  rw [sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hz hz')

lemma lp_const (a : E) : Lp 0 (fun _ ↦ a) y := .of_forall fun z ↦ by simp

lemma Lp.continuousAt (h : Lp K f y) : ContinuousAt f y := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun z ↦ K * ‖z - y‖) (𝓝 y) (𝓝 0) := by
    have : Continuous fun z ↦ K * ‖z - y‖ := by fun_prop
    simpa using this.tendsto y
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) h h1

variable [NormedSpace ℝ E]

lemma lp_of_hasFDerivAt {f' : ℝ² →L[ℝ] E} (h : HasFDerivAt f f' y) {δ : ℝ} (hδ : 0 < δ)
    (hK : ‖f'‖ ≤ K) : Lp (K + δ) f y := by
  filter_upwards [h.isLittleO.def hδ] with z hz
  have h1 : f z - f y = (f z - f y - f' (z - y)) + f' (z - y) := by abel
  rw [h1, add_mul, add_comm (K * _)]
  refine (norm_add_le _ _).trans (add_le_add hz ?_)
  exact (f'.le_opNorm _).trans (by gcongr)

lemma Lp.smul {a : ℝ² → ℝ} {A B b : ℝ} (ha : Lp A a y) (h : Lp K f y) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hB : |a y| ≤ B) (hb : ‖f y‖ ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    Lp (B * K + A * b + δ) (fun z ↦ a z • f z) y := by
  set δ' := δ / (K + 1) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have h1 : ∀ᶠ z in 𝓝 y, |a z| < B + δ' :=
    ha.continuousAt.abs.eventually_lt continuousAt_const (by linarith)
  filter_upwards [ha, h, h1] with z h2 h3 h4
  have e : a z • f z - a y • f y = a z • (f z - f y) + (a z - a y) • f y := by module
  have hn := norm_nonneg (z - y)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have e1 : ‖a z‖ * ‖f z - f y‖ ≤ (B + δ') * (K * ‖z - y‖) :=
    mul_le_mul h4.le h3 (norm_nonneg _) ((abs_nonneg _).trans h4.le)
  have e2 : ‖a z - a y‖ * ‖f y‖ ≤ A * ‖z - y‖ * b :=
    mul_le_mul h2 hb (norm_nonneg _) (by positivity)
  have e3 : δ' * K ≤ δ := by
    rw [hδ', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have e4 := mul_le_mul_of_nonneg_right e3 hn
  linarith

end Lp

/-- If a function is Lipschitz at each point of a segment, then the same holds for the endpoints. -/
lemma lp_segment {E : Type*} [NormedAddCommGroup E] {K : ℝ} {f : ℝ² → E} {q q' : ℝ²}
    (h : ∀ z ∈ segment ℝ q' q, Lp K f z) : ‖f q - f q'‖ ≤ K * ‖q - q'‖ := by
  set l : ℝ → ℝ² := fun t ↦ q' + t • (q - q') with hl
  have hlc : Continuous l := by fun_prop
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, l t ∈ segment ℝ q' q := fun t ht ↦ by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  set s : Set ℝ := {t | ‖f (l t) - f q'‖ ≤ K * (t * ‖q - q'‖)} with hs
  have hc : ContinuousOn (fun t ↦ f (l t)) (Icc 0 1) := fun t ht ↦
    (ContinuousAt.comp (h _ (hmem t ht)).continuousAt hlc.continuousAt).continuousWithinAt
  have hcl : IsClosed (s ∩ Icc 0 1) := by
    have h0 : ContinuousOn (fun t ↦ K * (t * ‖q - q'‖)) (Icc 0 1) := by fun_prop
    have h1 : ContinuousOn (fun t ↦ ‖f (l t) - f q'‖ - K * (t * ‖q - q'‖)) (Icc 0 1) :=
      (hc.sub continuousOn_const).norm.sub h0
    convert h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 0)) using 1
    ext t
    simp [hs, and_comm]
  have key := hcl.Icc_subset_of_forall_mem_nhdsWithin (by simp [hs, hl]) fun t ht ↦ by
    have h1 := (h _ (hmem t ⟨ht.2.1, ht.2.2.le⟩))
    have h2 := (hlc.tendsto t).eventually h1
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with t' ht' htt
    have h3 : l t' - l t = (t' - t) • (q - q') := by simp only [hl]; module
    have h4 : (0 : ℝ) < t' - t := sub_pos.2 htt
    rw [h3, norm_smul, Real.norm_eq_abs, abs_of_pos h4] at ht'
    have h5 : ‖f (l t) - f q'‖ ≤ K * (t * ‖q - q'‖) := ht.1
    change ‖f (l t') - f q'‖ ≤ K * (t' * ‖q - q'‖)
    calc _ = ‖(f (l t') - f (l t)) + (f (l t) - f q')‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add ht' h5
      _ = _ := by ring
  have h1 := key (right_mem_Icc.2 zero_le_one)
  simpa [hs, hl] using h1

/-- Bounds for the first and second derivatives of `f` at `y`; the latter as a Lipschitz condition.
-/
structure Jet (B₁ B₂ : ℝ) (f : ℝ² → ℝ) (y : ℝ²) : Prop where
  ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z
  d1 : ‖fderiv ℝ f y‖ ≤ B₁
  d2 : Lp B₂ (fderiv ℝ f) y

section Jet

variable {B₁ B₂ B₁' B₂' : ℝ} {f f' : ℝ² → ℝ} {y : ℝ²}

lemma Jet.mono (h : Jet B₁ B₂ f y) (h1 : B₁ ≤ B₁') (h2 : B₂ ≤ B₂') : Jet B₁' B₂' f y :=
  ⟨h.ev, h.d1.trans h1, h.d2.mono h2⟩

lemma Jet.congr (h : Jet B₁ B₂ f y) (hf : f' =ᶠ[𝓝 y] f) : Jet B₁ B₂ f' y := by
  refine ⟨?_, by rw [hf.fderiv_eq]; exact h.d1, h.d2.congr hf.fderiv⟩
  filter_upwards [h.ev, hf.eventuallyEq_nhds] with z hz hzf
  exact hz.congr_of_eventuallyEq hzf

lemma Jet.diff (h : Jet B₁ B₂ f y) : DifferentiableAt ℝ f y := h.ev.self_of_nhds

lemma Jet.lp (h : Jet B₁ B₂ f y) {δ : ℝ} (hδ : 0 < δ) : Lp (B₁ + δ) f y :=
  lp_of_hasFDerivAt h.diff.hasFDerivAt hδ h.d1

lemma Jet.nonneg (h : Jet B₁ B₂ f y) : 0 ≤ B₁ := (norm_nonneg _).trans h.d1

lemma Jet.add (h : Jet B₁ B₂ f y) (h' : Jet B₁' B₂' f' y) :
    Jet (B₁ + B₁') (B₂ + B₂') (fun z ↦ f z + f' z) y := by
  have he : fderiv ℝ (fun z ↦ f z + f' z) =ᶠ[𝓝 y] fun z ↦ fderiv ℝ f z + fderiv ℝ f' z := by
    filter_upwards [h.ev, h'.ev] with z h1 h2
    exact (h1.hasFDerivAt.add h2.hasFDerivAt).fderiv
  refine ⟨?_, ?_, (h.d2.add h'.d2).congr he⟩
  · filter_upwards [h.ev, h'.ev] with z h1 h2 using h1.add h2
  · rw [he.self_of_nhds]
    exact (norm_add_le _ _).trans (add_le_add h.d1 h'.d1)

lemma Jet.sub (h : Jet B₁ B₂ f y) (h' : Jet B₁' B₂' f' y) :
    Jet (B₁ + B₁') (B₂ + B₂') (fun z ↦ f z - f' z) y := by
  have he : fderiv ℝ (fun z ↦ f z - f' z) =ᶠ[𝓝 y] fun z ↦ fderiv ℝ f z - fderiv ℝ f' z := by
    filter_upwards [h.ev, h'.ev] with z h1 h2
    exact (h1.hasFDerivAt.sub h2.hasFDerivAt).fderiv
  refine ⟨?_, ?_, (h.d2.sub h'.d2).congr he⟩
  · filter_upwards [h.ev, h'.ev] with z h1 h2 using h1.sub h2
  · rw [he.self_of_nhds]
    exact (norm_sub_le _ _).trans (add_le_add h.d1 h'.d1)

lemma Jet.mul (h : Jet B₁ B₂ f y) (h' : Jet B₁' B₂' f' y) (h2 : 0 ≤ B₂) (h2' : 0 ≤ B₂')
    {b b' : ℝ} (hb : |f y| ≤ b) (hb' : |f' y| ≤ b') {δ : ℝ} (hδ : 0 < δ) :
    Jet (b * B₁' + b' * B₁) (b * B₂' + b' * B₂ + 2 * (B₁ * B₁') + δ) (fun z ↦ f z * f' z) y := by
  have he : fderiv ℝ (fun z ↦ f z * f' z) =ᶠ[𝓝 y]
      fun z ↦ f z • fderiv ℝ f' z + f' z • fderiv ℝ f z := by
    filter_upwards [h.ev, h'.ev] with z h1 h2
    exact (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
  have p1 := h.nonneg
  have p2 := h'.nonneg
  set δ' := δ / (4 * (B₁ + B₁' + 1)) with hδ'
  have hδ0 : 0 < δ' := by positivity
  have hδs : δ' * (B₁ + B₁') ≤ δ / 4 := by
    rw [hδ', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨?_, ?_, Lp.congr (Lp.mono (((h.lp hδ0).smul h'.d2 h2' (by positivity) hb h'.d1
    (δ := δ / 4) (by positivity)).add ((h'.lp hδ0).smul h.d2 h2 (by positivity) hb' h.d1
    (δ := δ / 4) (by positivity))) ?_) he⟩
  · filter_upwards [h.ev, h'.ev] with z h1 h2 using h1.mul h2
  · rw [he.self_of_nhds]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_mul hb h'.d1 (norm_nonneg _) ((abs_nonneg _).trans hb))
      (mul_le_mul hb' h.d1 (norm_nonneg _) ((abs_nonneg _).trans hb'))
  · linarith

lemma jet_of_contDiffAt (h : ContDiffAt ℝ 2 f y) (h1 : ‖fderiv ℝ f y‖ ≤ B₁)
    (h2 : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B₂) {δ : ℝ} (hδ : 0 < δ) : Jet B₁ (B₂ + δ) f y := by
  refine ⟨?_, h1, lp_of_hasFDerivAt ?_ hδ h2⟩
  · filter_upwards [h.eventually (by simp)] with z hz using hz.differentiableAt (by simp)
  · exact ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt

/-- Composition with a function of one variable. -/
lemma Jet.comp (h : Jet B₁ B₂ f y) (hB : 0 ≤ B₂) {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ (f y))
    {c₁ c₂ : ℝ} (h1 : |deriv φ (f y)| ≤ c₁) (h2 : |deriv (deriv φ) (f y)| ≤ c₂) {δ : ℝ}
    (hδ : 0 < δ) : Jet (c₁ * B₁) (c₁ * B₂ + c₂ * B₁ ^ 2 + δ) (fun z ↦ φ (f z)) y := by
  have hc := h.diff.continuousAt
  have hev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ φ (f z) :=
    hc.eventually ((hφ.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp))
  have he : fderiv ℝ (fun z ↦ φ (f z)) =ᶠ[𝓝 y] fun z ↦ deriv φ (f z) • fderiv ℝ f z := by
    filter_upwards [h.ev, hev] with z h3 h4
    exact (h4.hasDerivAt.comp_hasFDerivAt z h3.hasFDerivAt).fderiv
  have p1 := h.nonneg
  have q2 : 0 ≤ c₂ := (abs_nonneg _).trans h2
  have hd : DifferentiableAt ℝ (deriv φ) (f y) := by
    have := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact (this.clm_apply (differentiableAt_const (1 : ℝ))).congr_of_eventuallyEq
      (.of_forall fun t ↦ (fderiv_apply_one_eq_deriv).symm)
  have h5 : HasFDerivAt (fun z ↦ deriv φ (f z)) (deriv (deriv φ) (f y) • fderiv ℝ f y) y :=
    hd.hasDerivAt.comp_hasFDerivAt y h.diff.hasFDerivAt
  have h6 : ‖deriv (deriv φ) (f y) • fderiv ℝ f y‖ ≤ c₂ * B₁ := by
    rw [norm_smul]
    exact mul_le_mul h2 h.d1 (norm_nonneg _) q2
  set δ' := δ / (2 * (B₁ + 1)) with hδ'
  have hδ0 : 0 < δ' := by positivity
  have hδs : δ' * B₁ ≤ δ / 2 := by
    rw [hδ', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨?_, ?_, Lp.congr (Lp.mono ((lp_of_hasFDerivAt h5 hδ0 h6).smul h.d2 hB (by positivity) h1
    h.d1 (δ := δ / 2) (by positivity)) ?_) he⟩
  · filter_upwards [h.ev, hev] with z h3 h4 using
      (h4.hasDerivAt.comp_hasFDerivAt z h3.hasFDerivAt).differentiableAt
  · rw [he.self_of_nhds, norm_smul]
    exact mul_le_mul h1 h.d1 (norm_nonneg _) ((abs_nonneg _).trans h1)
  · nlinarith

end Jet

/-- The estimates for a pair at the point `y`; the defect is comparable to `s² Id`. The estimate for
the defect is required if `V` is differentiable, which holds almost everywhere. -/
structure Germ (c C K A s : ℝ) (G : ℝ² → ℝ) (V : ℝ² → ℝ²) (y : ℝ²) : Prop where
  jet : Jet K A G y
  lV : Lp K V y
  df : DifferentiableAt ℝ V y → ∀ d : ℝ², c * s ^ 2 * ‖d‖ ^ 2 ≤ qs G (comps V) y d ∧
    qs G (comps V) y d ≤ C * s ^ 2 * ‖d‖ ^ 2

section Germ

variable {c C K A s : ℝ} {G G' : ℝ² → ℝ} {V V' : ℝ² → ℝ²} {y : ℝ²}

lemma fderiv_comps (h : DifferentiableAt ℝ V y) (j : Fin 2) (d : ℝ²) :
    fderiv ℝ (comps V j) y d = fderiv ℝ V y d j := by
  have h1 : HasFDerivAt (comps V j) ((EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).comp (fderiv ℝ V y)) y :=
    (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp y h.hasFDerivAt
  rw [h1.fderiv]
  rfl

lemma qs_eq_inner (h : DifferentiableAt ℝ V y) (d : ℝ²) :
    qs G (comps V) y d = inner ℝ (fderiv ℝ V y d) d - fderiv ℝ G y d ^ 2 := by
  rw [qs, fderiv_comps h, fderiv_comps h, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

lemma Germ.congr (h : Germ c C K A s G V y) (hG : G' =ᶠ[𝓝 y] G) (hV : V' =ᶠ[𝓝 y] V) :
    Germ c C K A s G' V' y := by
  refine ⟨h.jet.congr hG, h.lV.congr hV, fun hd d ↦ ?_⟩
  have hd' := hd.congr_of_eventuallyEq hV.symm
  rw [qs_eq_inner hd, hV.fderiv_eq, hG.fderiv_eq, ← qs_eq_inner hd']
  exact h.df hd' d

lemma Germ.mono (h : Germ c C K A s G V y) {c' C' K' A' s' : ℝ} (hK : K ≤ K') (hA : A ≤ A')
    (h1 : c' * s' ^ 2 ≤ c * s ^ 2) (h2 : C * s ^ 2 ≤ C' * s' ^ 2) : Germ c' C' K' A' s' G V y :=
  ⟨h.jet.mono hK hA, h.lV.mono hK, fun hd d ↦ ⟨le_trans (by gcongr) (h.df hd d).1,
    (h.df hd d).2.trans (by gcongr)⟩⟩

end Germ

/-! ### Isometries -/

/-- A Cartesian system of coordinates, with origin `p`. -/
structure Frame where
  /-- the origin -/
  p : ℝ²
  /-- the rotation -/
  R : ℝ² ≃ₗᵢ[ℝ] ℝ²

/-- The coordinates of a point. -/
noncomputable def Frame.loc (F : Frame) (q : ℝ²) : ℝ² := F.R (q - F.p)

/-- The vector field with given expression in the coordinates of the frame. -/
noncomputable def Frame.pull (F : Frame) (V : ℝ² → ℝ²) (q : ℝ²) : ℝ² := F.R.symm (V (F.loc q))

section Frame

variable {F : Frame}

lemma Frame.hasFDerivAt_loc (q : ℝ²) :
    HasFDerivAt F.loc (F.R.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²) q :=
  F.R.toContinuousLinearEquiv.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const F.p)

lemma Frame.continuous_loc : Continuous F.loc := by
  unfold Frame.loc
  fun_prop

lemma Frame.norm_loc_sub (q q' : ℝ²) : ‖F.loc q - F.loc q'‖ = ‖q - q'‖ := by
  rw [Frame.loc, Frame.loc, ← map_sub, F.R.norm_map]
  congr 1
  abel

lemma norm_comp_R (T : ℝ² →L[ℝ] ℝ) :
    ‖T.comp (F.R.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²)‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun d ↦ by
    have := T.le_opNorm (F.R d)
    rwa [F.R.norm_map] at this

lemma Lp.loc {E : Type*} [NormedAddCommGroup E] {K : ℝ} {f : ℝ² → E} {y : ℝ²}
    (h : Lp K f (F.loc y)) : Lp K (fun q ↦ f (F.loc q)) y := by
  filter_upwards [(F.continuous_loc.tendsto y).eventually h] with z hz
  rwa [F.norm_loc_sub] at hz

lemma fderiv_loc {G : ℝ² → ℝ} {y : ℝ²} (h : DifferentiableAt ℝ G (F.loc y)) :
    fderiv ℝ (fun q ↦ G (F.loc q)) y =
      (fderiv ℝ G (F.loc y)).comp (F.R.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²) :=
  (h.hasFDerivAt.comp y (F.hasFDerivAt_loc y)).fderiv

lemma Jet.loc {B₁ B₂ : ℝ} {G : ℝ² → ℝ} {y : ℝ²} (h : Jet B₁ B₂ G (F.loc y)) :
    Jet B₁ B₂ (fun q ↦ G (F.loc q)) y := by
  have h1 := (F.continuous_loc.tendsto y).eventually h.ev
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with z hz using
      (hz.hasFDerivAt.comp z (F.hasFDerivAt_loc z)).differentiableAt
  · rw [fderiv_loc h.diff]
    exact (norm_comp_R _).trans h.d1
  · filter_upwards [h1, h.d2.loc] with z hz hz2
    rw [fderiv_loc h.diff, fderiv_loc hz, ← ContinuousLinearMap.sub_comp]
    exact (norm_comp_R _).trans hz2

theorem Germ.loc {c C K A s : ℝ} {G : ℝ² → ℝ} {V : ℝ² → ℝ²} {y : ℝ²}
    (h : Germ c C K A s G V (F.loc y)) : Germ c C K A s (fun q ↦ G (F.loc q)) (F.pull V) y := by
  refine ⟨h.jet.loc, ?_, fun hd d ↦ ?_⟩
  · filter_upwards [h.lV.loc] with z hz
    rwa [Frame.pull, Frame.pull, ← map_sub, F.R.symm.norm_map]
  · have hV : DifferentiableAt ℝ V (F.loc y) := by
      -- `V` is the composition of `F.pull V` with isometries
      have h2 : F.R.symm (F.loc y) + F.p = y := by simp [Frame.loc]
      have h3 : DifferentiableAt ℝ (fun q ↦ F.R.symm q + F.p) (F.loc y) :=
        (F.R.symm.toContinuousLinearEquiv.differentiableAt).add_const _
      have h4 : DifferentiableAt ℝ (F.pull V) (F.R.symm (F.loc y) + F.p) := by rwa [h2]
      have h5 : DifferentiableAt ℝ (fun q ↦ F.pull V (F.R.symm q + F.p)) (F.loc y) :=
        DifferentiableAt.comp (g := F.pull V) (F.loc y) h4 h3
      refine (F.R.toContinuousLinearEquiv.differentiableAt.comp _ h5).congr_of_eventuallyEq
        (.of_forall fun q ↦ ?_)
      simp [Frame.pull, Frame.loc]
    have h3 : HasFDerivAt (F.pull V) ((F.R.symm.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²).comp
        ((fderiv ℝ V (F.loc y)).comp (F.R.toContinuousLinearEquiv : ℝ² →L[ℝ] ℝ²))) y :=
      F.R.symm.toContinuousLinearEquiv.hasFDerivAt.comp y
        (hV.hasFDerivAt.comp y (F.hasFDerivAt_loc y))
    have h4 := h.df hV (F.R d)
    rw [qs_eq_inner hV, F.R.norm_map] at h4
    rw [qs_eq_inner hd, h3.fderiv, fderiv_loc h.jet.diff]
    have h5 : inner ℝ (F.R.symm (fderiv ℝ V (F.loc y) (F.R d))) d =
        inner ℝ (fderiv ℝ V (F.loc y) (F.R d)) (F.R d) := by
      rw [← F.R.inner_map_map, F.R.apply_symm_apply]
    change _ ≤ inner ℝ (F.R.symm (fderiv ℝ V (F.loc y) (F.R d))) d - fderiv ℝ G (F.loc y) (F.R d) ^
      2 ∧ inner ℝ (F.R.symm (fderiv ℝ V (F.loc y) (F.R d))) d - fderiv ℝ G (F.loc y) (F.R d) ^ 2 ≤ _
    rw [h5]
    exact h4

end Frame

end Confinement
