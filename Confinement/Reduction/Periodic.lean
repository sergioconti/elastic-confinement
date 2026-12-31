/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# Integrals of periodic functions

`cell` is the unit square `(0,1)²`. A function `g ≥ 0` with `g(x + eᵢ) = g(x)` for almost every `x`
satisfies `∫_{(-n,n)²} g ≤ (2n)² ∫_{(0,1)²} g`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The open unit square. -/
def cell : Set ℝ² := {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1}

/-- The unit square with two of its sides. -/
private def cellc : Set ℝ² := {q | ∀ i, q i ∈ Ico (0 : ℝ) 1}

private lemma measurableSet_cellc : MeasurableSet cellc := by
  rw [cellc, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage (by fun_prop)

lemma measurableSet_cell : MeasurableSet cell := by
  rw [cell, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (by fun_prop)

private lemma cellc_ae_eq : cellc =ᵐ[volume] cell := by
  have h : (univ.pi fun _ : Fin 2 ↦ Ico (0 : ℝ) 1) =ᵐ[volume]
      (univ.pi fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) :=
    (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ))
      (f := fun _ ↦ 0) (g := fun _ ↦ 1)).trans
    (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ))
      (f := fun _ ↦ 0) (g := fun _ ↦ 1)).symm
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 2)).quasiMeasurePreserving.preimage_ae_eq h
  convert h2 using 1 <;> ext q <;> simp [cellc, cell]

lemma volume_cell : volume cell = 1 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 2)).measure_preimage (s := univ.pi fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet
  rw [Real.volume_pi_Ioo] at h
  convert h using 1
  · congr 1
    ext q
    simp [cell]
  · simp

/-- The vectors which are periods of `g` almost everywhere. -/
private def aePeriods {β : Type*} (g : ℝ² → β) : AddSubgroup ℝ² where
  carrier := {v | ∀ᵐ x, g (x + v) = g x}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    have := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae hw
    filter_upwards [hv, this] with x h1 h2
    rw [← add_assoc, h2, h1]
  neg_mem' := by
    intro v hv
    have := (measurePreserving_add_right volume (-v)).quasiMeasurePreserving.ae hv
    filter_upwards [this] with x h1
    rw [← h1, neg_add_cancel_right]

lemma setLIntegral_biUnion_le {ι : Type*} (I : Finset ι) (s : ι → Set ℝ²) (g : ℝ² → ℝ≥0∞) :
    ∫⁻ x in ⋃ k ∈ I, s k, g x ≤ ∑ k ∈ I, ∫⁻ x in s k, g x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (by gcongr)

theorem setLIntegral_box_le {g : ℝ² → ℝ≥0∞}
    (hper : ∀ i : Fin 2, ∀ᵐ x, g (x + EuclideanSpace.single i 1) = g x) (n : ℕ) :
    ∫⁻ x in {x : ℝ² | ∀ i, x i ∈ Ico (-n : ℝ) n}, g x ≤ (2 * n) ^ 2 * ∫⁻ x in cell, g x := by
  let v : (Fin 2 → ℤ) → ℝ² := fun k ↦ ∑ i, k i • EuclideanSpace.single i (1 : ℝ)
  have hv : ∀ k i, v k i = k i := by
    intro k i
    fin_cases i <;> simp [v]
  have hvp : ∀ k, v k ∈ aePeriods g := fun k ↦
    sum_mem fun i _ ↦ zsmul_mem (show _ ∈ aePeriods g from hper i) _
  let I : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ ↦ Finset.Ico (-n : ℤ) n
  have hI : I.card = (2 * n) ^ 2 := by
    simp [I]
    lia
  have hsub : {x : ℝ² | ∀ i, x i ∈ Ico (-n : ℝ) n} ⊆
      ⋃ k ∈ I, (fun x ↦ x - v k) ⁻¹' cellc := by
    intro x hx
    simp only [mem_iUnion]
    refine ⟨fun i ↦ ⌊x i⌋, ?_, fun i ↦ ?_⟩
    · simp only [I, Fintype.mem_piFinset, Finset.mem_Ico]
      exact fun i ↦ ⟨Int.le_floor.2 (by simpa using (hx i).1),
        Int.floor_lt.2 (by simpa using (hx i).2)⟩
    · simp only [PiLp.sub_apply, hv]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hk : ∀ k, ∫⁻ x in (fun x ↦ x - v k) ⁻¹' cellc, g x = ∫⁻ x in cell, g x := by
    intro k
    rw [← setLIntegral_congr cellc_ae_eq]
    have h1 := (measurePreserving_sub_right volume (v k)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subRight (v k)).measurableEmbedding (fun x ↦ g (x + v k)) cellc
    simp only [sub_add_cancel] at h1
    rw [h1]
    exact lintegral_congr_ae (ae_restrict_of_ae (hvp k))
  calc _ ≤ ∫⁻ x in ⋃ k ∈ I, (fun x ↦ x - v k) ⁻¹' cellc, g x := lintegral_mono_set hsub
    _ ≤ ∑ k ∈ I, ∫⁻ x in (fun x ↦ x - v k) ⁻¹' cellc, g x :=
      setLIntegral_biUnion_le I _ g
    _ = _ := by simp only [hk, Finset.sum_const, hI, nsmul_eq_mul]; push_cast; rfl

/-- The integral over a translate of the cell by at most `2`. -/
theorem setLIntegral_cell_sub_le {g : ℝ² → ℝ≥0∞}
    (hper : ∀ i : Fin 2, ∀ᵐ x, g (x + EuclideanSpace.single i 1) = g x) {z : ℝ²} (hz : ‖z‖ ≤ 2) :
    ∫⁻ x in cell, g (x - z) ≤ 36 * ∫⁻ x in cell, g x := by
  have h1 := (measurePreserving_sub_right volume z).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subRight z).measurableEmbedding g ((fun x ↦ x + z) ⁻¹' cell)
  have h2 : (fun x ↦ x - z) ⁻¹' ((fun x ↦ x + z) ⁻¹' cell) = cell := by
    ext x; simp
  rw [h2] at h1
  rw [h1]
  refine (lintegral_mono_set ?_).trans ((setLIntegral_box_le hper 3).trans (le_of_eq ?_))
  · intro x hx i
    have h3 := hx i
    have h4 := abs_le.1 ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z i).trans hz)
    simp only [PiLp.add_apply, mem_Ioo] at h3
    constructor <;> push_cast <;> linarith [h3.1, h3.2, h4.1, h4.2]
  · norm_num

end Confinement
