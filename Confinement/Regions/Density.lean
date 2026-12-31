/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Transport
import Confinement.Strips.Shear
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Derivatives at almost every point of a set

If two maps agree on a set, then at almost every point of the set where both are differentiable they
have the same derivative (`ae_fderiv_eq`). With this the boundaries of the regions of the
construction need not be discussed. The last results are on the exactness: the quadratic form and
the matrix of the defect (`defect_zero_of_qs`), and the change of frame (`ae_phx`).
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- At a point where the set has density one, the derivative of a map which vanishes on the set is
zero. -/
lemma fderiv_zero_of_density {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ² → E} {s : Set ℝ²} {x : ℝ²}
    (h : Tendsto (fun r ↦ volume (s ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1))
    (hx : f x = 0) (h0 : ∀ y ∈ s, f y = 0) (hf : DifferentiableAt ℝ f x) : fderiv ℝ f x = 0 := by
  ext v
  rw [zero_apply]
  by_contra hv
  obtain ⟨T, hT⟩ : ∃ T, T = fderiv ℝ f x := ⟨_, rfl⟩
  rw [← hT] at hv
  have hc : 0 < ‖T v‖ := norm_pos_iff.2 hv
  -- the directions close to `v`
  obtain ⟨t, ht⟩ : ∃ t : Set ℝ², t = {w | ‖T v‖ / 2 < ‖T w‖} ∩ ball v 1 := ⟨_, rfl⟩
  have tO : IsOpen t := by
    rw [ht]
    exact (isOpen_lt continuous_const (T.continuous.norm)).inter isOpen_ball
  have vt : v ∈ t := by
    rw [ht]
    exact ⟨half_lt_self hc, mem_ball_self one_pos⟩
  have h1 := Measure.eventually_nonempty_inter_smul_of_density_one volume s x h t tO.measurableSet
      (tO.measure_pos _ ⟨v, vt⟩).ne'
  obtain ⟨c, hcd⟩ : ∃ c, c = ‖T v‖ / (4 * (‖v‖ + 1)) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hcd]; positivity
  have h2 := hf.hasFDerivAt.isLittleO.def c0
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ρ / (‖v‖ + 1) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
  obtain ⟨r, ⟨y, hy, hy'⟩, hr, hr0⟩ := (h1.and (h4.and self_mem_nhdsWithin)).exists
  change 0 < r at hr0
  rw [singleton_add, mem_image] at hy'
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hy'
  rw [ht] at hw
  have hw1 : ‖w‖ < ‖v‖ + 1 := by
    have := mem_ball_iff_norm.1 hw.2
    have := norm_le_norm_add_norm_sub' w v
    linarith
  have hw2 : ‖T v‖ / 2 < ‖T w‖ := hw.1
  have h5 := h3 (y := x + r • w) (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
    rw [lt_div_iff₀ (by positivity)] at hr
    exact (mul_le_mul_of_nonneg_left hw1.le hr0.le).trans_lt hr)
  rw [h0 _ hy, hx, sub_zero, zero_sub, norm_neg, add_sub_cancel_left, ← hT, map_smul, norm_smul,
    norm_smul, Real.norm_of_nonneg hr0.le] at h5
  have h6 : ‖T w‖ ≤ c * ‖w‖ := by
    refine le_of_mul_le_mul_left ?_ hr0
    linarith
  have h7 : c * ‖w‖ ≤ ‖T v‖ / 4 := by
    calc _ ≤ c * (‖v‖ + 1) := by gcongr
      _ = _ := by
        rw [hcd]
        field_simp
  linarith

/-- **Two maps which agree on a set** have the same derivative at almost every point of the set
where both are differentiable. -/
theorem ae_fderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ² → E}
    {s : Set ℝ²} (hs : MeasurableSet s) (h : ∀ y ∈ s, f y = g y) : ∀ᵐ x : ℝ²,
    x ∈ s → DifferentiableAt ℝ f x → DifferentiableAt ℝ g x → fderiv ℝ f x = fderiv ℝ g x := by
  filter_upwards [(ae_restrict_iff' hs).1
    (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ²) s)] with x hx hxs hf hg
  have := fderiv_zero_of_density (f := fun y ↦ f y - g y) (hx hxs) (sub_eq_zero.2 (h x hxs))
      (fun y hy ↦ sub_eq_zero.2 (h y hy)) (hf.sub hg)
  rw [show (fun y ↦ f y - g y) = f - g from rfl, fderiv_sub hf hg] at this
  exact sub_eq_zero.1 this

/-- A property which holds almost everywhere in the units of a frame holds almost everywhere. -/
lemma ae_phx {t C : ℝ²} {ℓ : ℝ} (ht : ‖t‖ = 1) (hℓ : 0 < ℓ) {p : ℝ² → Prop}
    (h : ∀ᵐ x, p x) : ∀ᵐ z, p (phx t C ℓ z) := by
  rw [ae_iff] at h ⊢
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ² → ℝ², ψ = fun w ↦ C + ℓ • (Jt.unL t) w := ⟨_, rfl⟩
  have e : {z | ¬p (phx t C ℓ z)} ⊆ ψ '' {x | ¬p x} := fun z hz ↦ ⟨phx t C ℓ z, hz, by
    rw [hψ]
    beta_reduce
    rw [phx, map_smul, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul, Jt.unL_apply, un_fr ht]
    abel⟩
  refine measure_mono_null e (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (fun x _ ↦ ?_) h)
  rw [hψ]
  exact (((Jt.unL t).differentiableAt.const_smul ℓ).const_add C).differentiableWithinAt

/-- The quadratic form of the defect determines the matrix. -/
lemma defect_zero_of_qs {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {q : ℝ²} (hV : DifferentiableAt ℝ V q)
    (h : ∀ d, qs F (comps V) q d = 0) (i j : Fin 2) : defect F V q i j = 0 := by
  have key := fun d ↦ (defect_form (F := F) hV d).symm.trans (h d)
  have h0 := key (e 0)
  have h1 := key (e 1)
  have h2 := key (e 0 + e 1)
  have hs : defect F V q 1 0 = defect F V q 0 1 := by
    unfold defect
    ring
  simp only [PiLp.add_apply] at h2
  norm_num [e] at h0 h1 h2
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
    linarith

end Confinement
