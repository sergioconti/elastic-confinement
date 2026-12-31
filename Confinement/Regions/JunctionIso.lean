/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.JunctionField
import Confinement.Isotropy.Main

/-!
# Isotropy in the junctions

[CM], Section 7.1. The filling lemma gives a pair in the junction with a defect between two
multiples of the squared distance to the boundary. By Lemma 5.3 it can be changed inside of the
junction to an admissible pair (`Jt.junction_iso`). The values and the first derivatives of the
scalar do not change at the boundary, so that the contact with the strips remains.
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The distance to the complement is the distance to the boundary. -/
lemma infDist_compl_eq {S : Set ℝ²} (hS : IsOpen S) (hne : S ≠ univ) {x : ℝ²}
    (hx : x ∈ S) : infDist x Sᶜ = infDist x (frontier S) := by
  obtain ⟨y, hy, h1⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hne
  refine le_antisymm (infDist_le_infDist_of_subset (fun z hz ↦ ?_) ⟨y, hy⟩) ?_
  · rw [hS.frontier_eq] at hz
    exact hz.2
  · rw [h1]
    exact infDist_le_dist_of_mem hy

namespace Jt

variable {Q t : Fin 3 → ℝ²}

/-- **[CM], Lemma 5.3, in the junction.** -/
theorem junction_iso (T : ℝ≥0) (hT : 1 ≤ T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ δ : ℝ, 0 < δ → ∃ Cδ : ℝ, 1 ≤ Cδ ∧ ∀ {Q t : Fin 3 → ℝ²} {m : Fin 3 → ℕ} {σ : Fin 3 → ℕ → ℝ}
    {G : Fin 3 → ℕ → ℝ² → ℝ} {W : Fin 3 → ℕ → ℝ² → ℝ²} {Gf : ℝ² → ℝ} {Vf : ℝ² → ℝ²},
    Bornology.IsBounded (Om Q t) → Filled (T : ℝ)⁻¹ (T : ℝ)⁻¹ T T T m Q t σ G W Gf Vf →
    ∃ (Gi : ℝ² → ℝ) (Vi : ℝ² → ℝ²) (Ri : Region), Admissible δ Cδ Gi Vi Ri ∧ Ri.Ω = Om Q t ∧ Ri.A =
    Cδ * T ∧ (∀ q, Ri.β q ≤ C * infDist q (Om Q t)ᶜ) ∧ (∀ q ∉ Om Q t, Gi q = Gf q ∧ Vi q = Vf q) ∧
    (∀ q, DifferentiableAt ℝ (fun x ↦ Gi x - Gf x) q ∧ ‖fderiv ℝ (fun x ↦ Gi x - Gf x) q‖ ≤
    C * infDist q (Om Q t)ᶜ) ∧ LipschitzWith (Cδ * T).toNNReal (fderiv ℝ fun x ↦ Gi x - Gf x) ∧
    ∀ B : ℝ, (∀ q, infDist q (Om Q t)ᶜ ≤ B) →
    LipschitzWith (C * (T + B * (T + B))).toNNReal fun q ↦ Vi q - Vf q := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have T0 : (0 : ℝ) < T := by linarith
  obtain ⟨C, hC, H⟩ := isotropy (c₁ := (T : ℝ)⁻¹) (C₁ := T) (by positivity) T0.le
  refine ⟨C, hC, fun δ hδ ↦ ?_⟩
  obtain ⟨Cδ, hCδ, H⟩ := H δ hδ
  refine ⟨Cδ, hCδ, fun {Q t m σ G W Gf Vf} hb Fi ↦ ?_⟩
  have hne : Om Q t ≠ univ := fun h ↦ by
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℝ ℝ² hb
  have hcne : (Om Q t)ᶜ.Nonempty := nonempty_compl.2 hne
  have two : TwoSided (T : ℝ)⁻¹ T Gf Vf ⟨Om Q t, fun q ↦ infDist q (Om Q t)ᶜ, T⟩ :=
    { isOpen := isOpen_Om
      A_pos := T0
      β_pos := fun q hq ↦ (isOpen_Om.isClosed_compl.notMem_iff_infDist_pos hcne).1 fun h ↦ h hq
      β_zero := fun q hq ↦ infDist_zero_of_mem hq
      β_lip := fun q q' ↦ by
        have := (lipschitz_infDist_pt (Om Q t)ᶜ).dist_le_mul q q'
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at this
        exact this.trans (le_mul_of_one_le_left (norm_nonneg _) hT1)
      lip_F := ⟨T, Fi.lipG⟩
      lip_V := ⟨T, Fi.lipV⟩
      diff_F := Fi.diff
      hess_F :=
        fun q q' h ↦ Fi.grad q (h (left_mem_segment ℝ q q')) q' (h (right_mem_segment ℝ q q'))
      defect := by
        filter_upwards [Fi.two] with q hq hq' d
        have := hq hq' d
        rwa [← infDist_compl_eq isOpen_Om hne hq'] at this }
  obtain ⟨Gi, Vi, Ri, h1, h2, h3, h4, h5, -, h7, h8, h9⟩ := H Gf Vf _ two
  refine ⟨Gi, Vi, Ri, h1, h2, h3, fun q ↦ (h4 q).1, h5, h7,
    h8, fun B hB ↦ h9 T T B Fi.lipV (fun q _ ↦ ?_) hB⟩
  exact norm_fderiv_le_of_lipschitz ℝ Fi.lipG

end Jt

end Confinement
