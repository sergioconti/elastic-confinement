/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Edges

/-!
# Piecewise affine functions

[CM], Section 4.2. On a locally finite triangulation the affine interpolation of the values at the
vertices is well defined and continuous.
-/

open Set Topology Filter

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine interpolation on one triangle. -/
noncomputable def aff (P : Fin 3 → ℝ²) (v : Fin 3 → E) (z : ℝ²) : E := ∑ k, lam P k z • v k

lemma aff_vertex {P : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0) (v : Fin 3 → E) (k : Fin 3) :
    aff P v (P k) = v k := by
  simp [aff, lam_vertex hP, ite_smul]

lemma continuous_aff (P : Fin 3 → ℝ²) (v : Fin 3 → E) : Continuous (aff P v) :=
  continuous_finsetSum _ fun k _ ↦ (continuous_lam P k).smul continuous_const

/-- In a common face the interpolation depends only on the common vertices. -/
lemma aff_eq {P Q : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0)
    (hQ : orient (Q 0) (Q 1) (Q 2) ≠ 0) {v w : Fin 3 → E} (h : ∀ k l, P k = Q l → v k = w l)
    {z : ℝ²} (hz : z ∈ convexHull ℝ (range P ∩ range Q)) : aff P v z = aff Q w z := by
  have hc : Convex ℝ {z | aff P v z = aff Q w z} := fun x hx y hy a b _ _ hab ↦ by
    have e : a • x + b • y = x + b • (y - x) := by
      rw [← eq_sub_iff_add_eq] at hab
      rw [hab, sub_smul, one_smul, smul_sub]
      abel
    have key : ∀ (P : Fin 3 → ℝ²) (v : Fin 3 → E),
        aff P v (x + b • (y - x)) = aff P v x + b • (aff P v y - aff P v x) := fun P v ↦ by
      simp only [aff, lam_line]
      rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_smul, mul_smul, sub_smul]
    rw [mem_ofPred_eq] at hx hy ⊢
    rw [e, key, key, hx, hy]
  refine convexHull_min ?_ hc hz
  rintro _ ⟨⟨k, rfl⟩, ⟨l, hl⟩⟩
  rw [mem_ofPred_eq, aff_vertex hP, ← hl, aff_vertex hQ]
  exact h k l hl.symm

/-- **Piecewise affine functions.** For a conforming and locally finite triangulation of the open
set `Ω`, and values at the vertices, there is one function, continuous in `Ω`, which is the affine
interpolation on each triangle. Outside of `Ω` it is given. -/
theorem exists_interp {S : ι → Fin 3 → ℝ²} {v : ι → Fin 3 → E} {Ω : Set ℝ²} (W₀ : ℝ² → E)
    (hS : ∀ i, orient (S i 0) (S i 1) (S i 2) ≠ 0) (hΩ : ⋃ i, tri (S i) = Ω)
    (hconf : ∀ i j, i ≠ j → tri (S i) ∩ tri (S j) ⊆ convexHull ℝ (range (S i) ∩ range (S j)))
    (hfin : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, {i | (tri (S i) ∩ U).Nonempty}.Finite)
    (hv : ∀ i j k l, S i k = S j l → v i k = v j l) :
    ∃ W : ℝ² → E, (∀ i, ∀ z ∈ tri (S i), W z = aff (S i) (v i) z) ∧ (∀ z ∉ Ω, W z = W₀ z) ∧
      ContinuousOn W Ω := by
  classical
  set W : ℝ² → E :=
    fun z ↦ if h : ∃ i, z ∈ tri (S i) then aff (S h.choose) (v h.choose) z else W₀ z with hW
  have h1 : ∀ i, ∀ z ∈ tri (S i), W z = aff (S i) (v i) z := fun i z hz ↦ by
    have h : ∃ i, z ∈ tri (S i) := ⟨i, hz⟩
    rw [hW]
    dsimp only
    rw [dite_eq_left h]
    by_cases hij : h.choose = i
    · rw [hij]
    · exact aff_eq (hS _) (hS _) (hv _ _) (hconf _ _ hij ⟨h.choose_spec, hz⟩)
  refine ⟨W, h1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hW]
    dsimp only
    rw [dite_eq_right]
    exact fun h ↦ hz (hΩ ▸ mem_iUnion.2 h)
  · obtain ⟨U, hU, hf⟩ := hfin z hz
    -- close to `z` there are finitely many triangles
    have hcont : ContinuousOn W (⋃ i ∈ {i | (tri (S i) ∩ U).Nonempty}, tri (S i)) := by
      have h2 : LocallyFinite fun i : {i | (tri (S i) ∩ U).Nonempty} ↦ tri (S i) := by
        have := hf.to_subtype
        exact locallyFinite_of_finite _
      rw [biUnion_eq_iUnion]
      exact h2.continuousOn_iUnion (fun i ↦ (isCompact_tri _).isClosed) fun i ↦
        (continuous_aff _ _).continuousOn.congr (h1 i)
    have hz' : z ∈ ⋃ i ∈ {i | (tri (S i) ∩ U).Nonempty}, tri (S i) := by
      rw [← hΩ] at hz
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact mem_iUnion₂.2 ⟨i, ⟨z, hi, mem_of_mem_nhds hU⟩, hi⟩
    refine (hcont z hz').mono_of_mem_nhdsWithin ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with y hy hyΩ
    rw [← hΩ] at hyΩ
    obtain ⟨i, hi⟩ := mem_iUnion.1 hyΩ
    exact mem_iUnion₂.2 ⟨i, ⟨y, hi, hy⟩, hi⟩

end Confinement
