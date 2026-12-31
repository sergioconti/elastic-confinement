/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Propositions
import Confinement.Reduction.Estimates
import Sobolev.LipschitzWeak

/-!
# From the weak `L²` bound on the Hessian to the class `WeakOsc`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma lintegral_tail {C T : ℝ} (hC : 0 ≤ C) (hT : 0 < T) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C / (T + t) ^ 2) = ENNReal.ofReal (C / T) := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ -(C / (T + t))) (C / (T + t) ^ 2) t := by
    intro t ht
    have h0 : T + t ≠ 0 := by have : (0 : ℝ) ≤ t := ht; positivity
    have h1 := (((hasDerivAt_id t).const_add T).inv h0).const_mul (-C)
    convert h1 using 1
    · ext s; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  have hlim : Tendsto (fun t ↦ -(C / (T + t))) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ C / (T + t)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := C)).div_atTop (tendsto_atTop_add_const_left _ T tendsto_id)
    simpa using this.neg
  have h0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ C / (T + t) ^ 2 := fun t _ ↦ by positivity
  have h2 := integral_Ioi_of_hasDerivAt_of_nonneg' hd h0 hlim
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hd h0 hlim)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall h0)), h2]
  simp

/-- The weak `L²` bound, in the form of a bound on the part above a level. -/
private lemma lintegral_above_le {h G : ℝ² → ℝ} {C : ℝ} (hh : Measurable h)
    (hG : ∀ x, |h x| ≤ G x)
    (hC : ∀ t : ℝ, 0 < t → t ^ 2 * volume.real {q : ℝ² | (∀ i, q i ∈ Ioo (0 : ℝ) 1) ∧ t < G q} ≤ C)
    {T : ℝ} (hT : 0 < T) :
    ∫⁻ x in cell, ENNReal.ofReal (|h x| - T) ≤ ENNReal.ofReal (C / T) := by
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ _).trans (hC 1 one_pos)
  have h1 : ∀ x, ENNReal.ofReal (|h x| - T) = ENNReal.ofReal (max (|h x| - T) 0) := fun x ↦ by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  simp_rw [h1]
  rw [lintegral_eq_lintegral_meas_lt (f := fun x ↦ max (|h x| - T) 0) _
    (.of_forall fun x ↦ le_max_right _ _) (by fun_prop), ← lintegral_tail hC0 hT]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < T + t := add_pos hT ht
  have hsub : {x | t < max (|h x| - T) 0} ∩ cell ⊆
      {q : ℝ² | (∀ i, q i ∈ Ioo (0 : ℝ) 1) ∧ T + t < G q} := by
    rintro x ⟨hx, hx'⟩
    refine ⟨hx', ?_⟩
    have hx : t < max (|h x| - T) 0 := hx
    rcases lt_max_iff.1 hx with h2 | h2
    · linarith [hG x]
    · exact absurd h2 (not_lt.2 (le_of_lt ht))
  have hfin : volume {q : ℝ² | (∀ i, q i ∈ Ioo (0 : ℝ) 1) ∧ T + t < G q} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volume cell) (by simp [volume_cell]) (measure_mono ?_)
    exact fun x hx ↦ hx.1
  rw [Measure.restrict_apply (measurableSet_lt measurable_const (by fun_prop))]
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hC _ ht0

theorem weakOsc_of_hessian {F : ℝ² → ℝ} (hF : ∃ K, LipschitzWith K F)
    (hper : ∀ q i, F (q + e i) = F q) (hH : HasWeakL2Hessian F 1) :
    ∃ K C, ∀ i, WeakOsc (fun q ↦ fderiv ℝ F q (e i)) K C := by
  obtain ⟨K, hK⟩ := hF
  obtain ⟨H, hHl, hHw, C, hC⟩ := hH
  have hbd : ∀ (i : Fin 2) x, |fderiv ℝ F x (e i)| ≤ K + 1 := fun i x ↦
    (Sobolev.LipschitzWith.abs_fderiv_single_le hK x i).trans (by linarith)
  have hm : ∀ i : Fin 2, Measurable fun q ↦ fderiv ℝ F q (e i) := fun i ↦
    measurable_fderiv_apply_const ℝ F (e i)
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ _).trans (hC 1 one_pos)
  -- measurable representatives
  let H' : Fin 2 → Fin 2 → ℝ² → ℝ := fun i j ↦ (hHl i j).aestronglyMeasurable.mk (H i j)
  have hH'm : ∀ i j, Measurable (H' i j) := fun i j ↦
    (hHl i j).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : ∀ i j, H i j =ᵐ[volume] H' i j := fun i j ↦ (hHl i j).aestronglyMeasurable.ae_eq_mk
  have hall : ∀ᵐ x, ∀ i j, H i j x = H' i j x :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hae i j
  have hC' : ∀ t : ℝ, 0 < t → t ^ 2 * volume.real {q : ℝ² | (∀ i, q i ∈ Ioo (0 : ℝ) 1) ∧
      t < √(∑ i, ∑ j, H' i j q ^ 2)} ≤ C := by
    intro t ht
    convert hC t ht using 2
    refine measureReal_congr ?_
    filter_upwards [hall] with x hx
    simp only [hx]
  refine ⟨K + 1, 144 * C, fun i ↦ ⟨hm i, hbd i, hK1, by positivity, fun z hz T hT ↦ ?_⟩⟩
  refine lintegral_diff_le (g := fun q ↦ fderiv ℝ F q (e i)) (h := H' i) hC0 ?_ (hH'm i)
    (fun j ↦ (hHl i j).congr (hae i j)) ?_ ?_
    (fun j T hT ↦ lintegral_above_le (hH'm i j) (fun x ↦ ?_) hC' hT) hz hT
  · exact (locallyIntegrable_const ((K : ℝ) + 1)).mono (hm i).aestronglyMeasurable
      (.of_forall fun x ↦ by simpa [abs_of_pos hK1] using hbd i x)
  · intro j φ hφ hφc hφs
    refine (hHw i j φ hφ hφc hφs).trans ?_
    congr 1
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae i j] with x hx
    rw [hx]
  · intro x k
    have h2 : (fun q ↦ F (q + e k)) = F := funext fun q ↦ hper q k
    have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := x) (e k)
    rw [h2] at h3
    exact congrArg (fun L ↦ L (e i)) h3.symm
  · refine Real.abs_le_sqrt ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ j, H' i j x ^ 2)
      (fun i _ ↦ by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j ↦ H' i j x ^ 2) (fun j _ ↦ by positivity)
      (Finset.mem_univ j)

end Confinement
