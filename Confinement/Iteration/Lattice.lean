/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Iteration.Basic

/-!
# Periodic functions and the lattice `ℓ ℤ²`
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {ℓ : ℝ}

@[simp] lemma lat_zero_apply (k : ℤ × ℤ) : lat ℓ k 0 = ℓ * k.1 := by simp [lat]

@[simp] lemma lat_one_apply (k : ℤ × ℤ) : lat ℓ k 1 = ℓ * k.2 := by simp [lat]

lemma lat_add (k k' : ℤ × ℤ) : lat ℓ (k + k') = lat ℓ k + lat ℓ k' := by
  ext i
  fin_cases i <;> simp [mul_add]

lemma lat_sub (k k' : ℤ × ℤ) : lat ℓ (k - k') = lat ℓ k - lat ℓ k' := by
  ext i
  fin_cases i <;> simp [mul_sub]

/-- The lattice vector `ℓ eᵢ`. -/
lemma exists_lat_eq (i : Fin 2) : ∃ k, lat ℓ k = ℓ • (e i : ℝ²) := by
  fin_cases i
  · exact ⟨(1, 0), by ext i; fin_cases i <;> simp [e]⟩
  · exact ⟨(0, 1), by ext i; fin_cases i <;> simp [e]⟩

lemma lat_eq (k : ℤ × ℤ) : lat ℓ k = k.1 • (ℓ • (e 0 : ℝ²)) + k.2 • (ℓ • (e 1 : ℝ²)) := by
  ext i
  fin_cases i <;> simp [e, mul_comm]

/-- Functions with the periods `ℓ eᵢ` are periodic on the lattice. -/
lemma per_lat {β : Type*} {g : ℝ² → β} (h : ∀ q (i : Fin 2), g (q + ℓ • e i) = g q)
    (k : ℤ × ℤ) (q : ℝ²) : g (q + lat ℓ k) = g q := by
  let P : AddSubgroup ℝ² :=
    { carrier := {v | ∀ q, g (q + v) = g q}
      zero_mem' := by simp
      add_mem' := fun {v w} hv hw q ↦ by rw [← add_assoc, hw, hv]
      neg_mem' := fun {v} hv q ↦ by rw [← hv (q + -v), neg_add_cancel_right] }
  have h1 : lat ℓ k ∈ P := by
    rw [lat_eq]
    exact P.add_mem (P.zsmul_mem (fun q ↦ h q 0) _) (P.zsmul_mem (fun q ↦ h q 1) _)
  exact h1 q

/-- The square with two of its sides. -/
def squarec (ℓ : ℝ) : Set ℝ² := {q | ∀ i, q i ∈ Ico 0 ℓ}

lemma measurableSet_squarec : MeasurableSet (squarec ℓ) := by
  rw [squarec, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage (by fun_prop)

lemma exists_sub_mem (hℓ : 0 < ℓ) (q : ℝ²) : ∃ k, q - lat ℓ k ∈ squarec ℓ := by
  refine ⟨(⌊q 0 / ℓ⌋, ⌊q 1 / ℓ⌋), fun i ↦ ?_⟩
  have h1 : ∀ x : ℝ, x - ℓ * ⌊x / ℓ⌋ ∈ Ico 0 ℓ := fun x ↦ by
    have a := Int.floor_le (x / ℓ)
    have b := Int.lt_floor_add_one (x / ℓ)
    rw [le_div_iff₀ hℓ] at a
    rw [div_lt_iff₀ hℓ] at b
    constructor <;> linarith
  fin_cases i
  · simpa using h1 (q 0)
  · simpa using h1 (q 1)

lemma lat_unique (hℓ : 0 < ℓ) {q : ℝ²} {k k' : ℤ × ℤ} (h : q + lat ℓ k ∈ squarec ℓ)
    (h' : q + lat ℓ k' ∈ squarec ℓ) : k = k' := by
  have key : ∀ (x : ℝ) (a b : ℤ), x + ℓ * a ∈ Ico 0 ℓ → x + ℓ * b ∈ Ico 0 ℓ → a = b := by
    intro x a b ha hb
    have h1 : ℓ * (a - b) < ℓ * 1 := by linarith [ha.2, hb.1]
    have h2 : ℓ * (b - a) < ℓ * 1 := by linarith [hb.2, ha.1]
    have h3 := lt_of_mul_lt_mul_left h1 hℓ.le
    have h4 := lt_of_mul_lt_mul_left h2 hℓ.le
    norm_cast at h3 h4
    lia
  refine Prod.ext (key (q 0) _ _ ?_ ?_) (key (q 1) _ _ ?_ ?_)
  · simpa using h 0
  · simpa using h' 0
  · simpa using h 1
  · simpa using h' 1

lemma isBounded_squarec : Bornology.IsBounded (squarec ℓ) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := √(ℓ ^ 2 + ℓ ^ 2))).subset fun q hq ↦ ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_
  have h1 := hq 0
  have h2 := hq 1
  simp only [Real.norm_eq_abs, sq_abs]
  gcongr
  exacts [h1.1, h1.2.le, h2.1, h2.2.le]

lemma square_subset : square ℓ ⊆ squarec ℓ := fun _ hq i ↦ Ioo_subset_Ico_self (hq i)

lemma volume_square_ne_top : volume (square ℓ) ≠ ⊤ :=
  (isBounded_squarec.subset square_subset).measure_lt_top.ne

/-- Continuous periodic functions are bounded. -/
lemma exists_bound (hℓ : 0 < ℓ) {g : ℝ² → ℝ} (hg : Continuous g)
    (hp : ∀ k q, g (q + lat ℓ k) = g q) : ∃ K, ∀ q, g q ≤ K := by
  obtain ⟨K, hK⟩ := (isBounded_squarec (ℓ := ℓ)).isCompact_closure.bddAbove_image hg.continuousOn
  refine ⟨K, fun q ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_sub_mem hℓ q
  rw [← sub_add_cancel q (lat ℓ k), hp]
  exact hK (mem_image_of_mem g (subset_closure hk))

/-- The translates of the square cover the plane once. -/
lemma tsum_lintegral_le (hℓ : 0 < ℓ) {g : ℝ² → ℝ≥0∞} (hg : AEMeasurable g) (j : ℤ × ℤ) :
    ∑' k, ∫⁻ q in {q | q - lat ℓ j ∈ squarec ℓ}, g (q - lat ℓ k) ≤ ∫⁻ q, g q := by
  classical
  have hm : MeasurableSet {q : ℝ² | q - lat ℓ j ∈ squarec ℓ} :=
    measurableSet_squarec.preimage (by fun_prop)
  have h1 : ∀ k, ∫⁻ q in {q | q - lat ℓ j ∈ squarec ℓ}, g (q - lat ℓ k) =
      ∫⁻ q, {q | q + lat ℓ (k - j) ∈ squarec ℓ}.indicator g q := by
    intro k
    rw [← lintegral_indicator hm,
      ← lintegral_sub_right_eq_self (fun q ↦ {q | q + lat ℓ (k - j) ∈ squarec ℓ}.indicator g q)
        (lat ℓ k)]
    refine lintegral_congr fun q ↦ ?_
    have h2 : q - lat ℓ k + lat ℓ (k - j) = q - lat ℓ j := by rw [lat_sub]; abel
    by_cases hq : q - lat ℓ j ∈ squarec ℓ
    · rw [indicator_of_mem (by exact hq), indicator_of_mem (by simpa only [mem_ofPred_eq, h2])]
    · rw [indicator_of_notMem (by exact hq),
        indicator_of_notMem (by simpa only [mem_ofPred_eq, h2])]
  simp only [h1]
  have hm' : ∀ k, MeasurableSet {q : ℝ² | q + lat ℓ (k - j) ∈ squarec ℓ} := fun k ↦
    measurableSet_squarec.preimage (by fun_prop)
  rw [← lintegral_tsum fun k ↦ hg.indicator (hm' k)]
  refine lintegral_mono fun q ↦ ?_
  by_cases hq : ∃ k, q + lat ℓ (k - j) ∈ squarec ℓ
  · obtain ⟨k, hk⟩ := hq
    rw [tsum_eq_single k fun k' hk' ↦ indicator_of_notMem (fun h ↦ hk' ?_) _]
    · exact indicator_le_self _ _ _
    · have := lat_unique hℓ h hk
      simpa using this
  · push Not at hq
    simp [indicator, hq]

lemma tsum_volume_le (hℓ : 0 < ℓ) (E : Set ℝ²) :
    ∑' k, volume {q | q ∈ square ℓ ∧ q - lat ℓ k ∈ E} ≤ volume E := by
  have hE := measurableSet_toMeasurable volume E
  have h1 := tsum_lintegral_le hℓ (g := (toMeasurable volume E).indicator 1)
    (measurable_one.indicator hE).aemeasurable 0
  rw [lintegral_indicator_one hE, measure_toMeasurable] at h1
  refine (tsum_le_tsum fun k ↦ ?_).trans h1
  have hE' : MeasurableSet {q : ℝ² | q - lat ℓ k ∈ toMeasurable volume E} :=
    hE.preimage (by fun_prop)
  have h2 : (fun q ↦ (toMeasurable volume E).indicator (1 : ℝ² → ℝ≥0∞) (q - lat ℓ k)) =
      {q : ℝ² | q - lat ℓ k ∈ toMeasurable volume E}.indicator 1 := by
    ext q
    simp [indicator]
  rw [h2, lintegral_indicator_one hE', Measure.restrict_apply hE']
  refine measure_mono fun q hq ↦ ⟨subset_toMeasurable _ _ hq.2, ?_⟩
  have h0 : lat ℓ 0 = 0 := by ext i; fin_cases i <;> simp
  simpa [h0] using square_subset hq.1

/-- A ball is covered by finitely many translates of the square. -/
lemma exists_finset_cover (hℓ : 0 < ℓ) (r : ℝ) : ∃ J : Finset (ℤ × ℤ),
    Metric.closedBall (0 : ℝ²) r ⊆ ⋃ j ∈ J, {q | q - lat ℓ j ∈ squarec ℓ} := by
  obtain ⟨n, hn⟩ := exists_nat_ge (r / ℓ + 1)
  have hn' : r + ℓ ≤ n * ℓ := by
    rw [← div_le_iff₀ hℓ]
    convert hn using 1
    field_simp
  refine ⟨Finset.Icc (-n : ℤ) n ×ˢ Finset.Icc (-n : ℤ) n, fun q hq ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_sub_mem hℓ q
  have key : ∀ (x : ℝ) (a : ℤ), |x| ≤ r → x - ℓ * a ∈ Ico 0 ℓ → a ∈ Finset.Icc (-n : ℤ) n := by
    intro x a hx ha
    have hx' := abs_le.1 hx
    rw [Finset.mem_Icc]
    constructor
    · have : ℓ * (-n : ℝ) ≤ ℓ * a := by linarith [ha.2]
      exact_mod_cast le_of_mul_le_mul_left this hℓ
    · have : ℓ * (a : ℝ) ≤ ℓ * n := by linarith [ha.1]
      exact_mod_cast le_of_mul_le_mul_left this hℓ
  have hx : ∀ i, |q i| ≤ r := fun i ↦
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans (mem_closedBall_zero_iff.1 hq)
  simp only [mem_iUnion]
  refine ⟨k, Finset.mem_product.2 ⟨key _ _ (hx 0) ?_, key _ _ (hx 1) ?_⟩, hk⟩
  · simpa using hk 0
  · simpa using hk 1

/-- Translates of weak derivatives. -/
lemma HasWeakPartialDeriv.comp_sub {j : Fin 2} {g f : ℝ² → ℝ}
    (h : HasWeakPartialDeriv j g f univ) (t : ℝ²) :
    HasWeakPartialDeriv j (fun q ↦ g (q - t)) (fun q ↦ f (q - t)) univ := by
  intro φ hφ hc _
  have h1 := h (fun q ↦ φ (q + t)) (hφ.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight t)) (subset_univ _)
  simp only [Measure.restrict_univ, fderiv_comp_add_right] at h1 ⊢
  rw [← integral_sub_right_eq_self (fun q ↦ f q * fderiv ℝ φ (q + t) _) t,
    ← integral_sub_right_eq_self (fun q ↦ g q * φ (q + t)) t] at h1
  simpa using h1

end Confinement
