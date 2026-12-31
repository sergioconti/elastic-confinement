/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Polygon

/-!
# The filling lemma: covering of a neighborhood of the boundary
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The closest point of the boundary. -/
lemma exists_proj {Ω : Set ℝ²} (hΩ : IsOpen Ω) (hc : (Ωᶜ).Nonempty) {z : ℝ²} (hz : z ∈ Ω) :
    ∃ q ∈ frontier Ω, ‖z - q‖ = bd Ω z ∧ ball z (bd Ω z) ⊆ Ω := by
  obtain ⟨q, hq, hd⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist hc z
  have hb : ball z (bd Ω z) ⊆ Ω := ball_infDist_compl_subset
  have h0 : 0 < bd Ω z := (hΩ.isClosed_compl.notMem_iff_infDist_pos hc).1 fun h ↦ h hz
  refine ⟨q, ?_, by rw [bd, hd, dist_eq_norm], hb⟩
  rw [hΩ.frontier_eq]
  refine ⟨closure_mono hb ?_, hq⟩
  rw [closure_ball _ h0.ne', mem_closedBall, dist_comm, ← hd]
  exact le_rfl

namespace PolyData

variable {ι ν : Type} {D : PolyData ι ν} {M Λ μ r₁ m₀ θ σ₁ : ℝ}

/-- If the closest point is on a piece, then it is the foot. -/
lemma proj_side (H : D.Admissible M Λ μ r₁ m₀) {i : ι} {z q : ℝ²} (hz : z ∈ D.Ω)
    (hq : q ∈ D.side i) (hb : ball z ‖z - q‖ ⊆ D.Ω) :
    0 ≤ (D.F i).loc z 0 ∧ (D.F i).loc z 0 ≤ D.ℓ i ∧ (D.F i).loc z 1 = ‖z - q‖ := by
  have hy := H.inside i z hz
  obtain ⟨q1, q2, q3⟩ := hq
  have hn : ‖z - q‖ ^ 2 = ((D.F i).loc z 0 - (D.F i).loc q 0) ^ 2 + (D.F i).loc z 1 ^ 2 := by
    rw [← Frame.norm_loc_sub (F := D.F i), normSq]
    simp [q1]
  have h1 : ‖z - q‖ ≤ (D.F i).loc z 1 := by
    by_contra h
    rw [not_le] at h
    set z' := (D.F i).pt !₂[(D.F i).loc z 0, 0] with hz'
    have h2 : z' ∈ ball z ‖z - q‖ := by
      rw [mem_ball, dist_eq_norm, ← Frame.norm_loc_sub (F := D.F i), hz', Frame.loc_pt]
      refine lt_of_le_of_lt ?_ h
      refine (vec_norm_le _).trans ?_
      simp [abs_of_pos hy]
    have h3 := H.inside i z' (hb h2)
    rw [hz', Frame.loc_pt] at h3
    simp at h3
  have h2 : (D.F i).loc z 1 = ‖z - q‖ := by
    refine le_antisymm ?_ h1
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [hn]
    nlinarith [sq_nonneg ((D.F i).loc z 0 - (D.F i).loc q 0)]
  have h3 : (D.F i).loc z 0 = (D.F i).loc q 0 := by
    rw [← h2] at hn
    have : ((D.F i).loc z 0 - (D.F i).loc q 0) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  exact ⟨h3 ▸ q2, h3 ▸ q3, h2⟩

/-- The three types of regions cover a neighborhood of the boundary. -/
theorem cover (H : D.Admissible M Λ μ r₁ m₀) (hM : 1 ≤ M) (hc : (D.Ωᶜ).Nonempty) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1 / 6) (hσM : σ₁ * (8 * M ^ 2) ≤ 1) {σc σ : ℝ} (hσ : σ ≤ θ * min σ₁ σc / 2)
    {z : ℝ²} (hz : z ∈ D.Ω) (hzσ : bd D.Ω z < 2 * σ) :
    (∃ e, z ∈ D.cone θ σ₁ e) ∨ (∃ v, z ∈ D.mid θ σ₁ v) ∨ z ∈ D.nearΦ σc := by
  obtain ⟨q, hq, hd, hb⟩ := exists_proj H.isOpen hc hz
  have h0 : 0 ≤ bd D.Ω z := infDist_nonneg
  set τ := min σ₁ σc with hτ
  have hτ0 : 0 < τ := by
    by_contra h
    nlinarith
  have hστ : 2 * σ ≤ θ * τ := by linarith
  have hττ : θ * τ ≤ 1 / 6 * τ := by gcongr
  have t1 : τ ≤ σ₁ := min_le_left _ _
  have t2 : τ ≤ σc := min_le_right _ _
  rw [H.bdry] at hq
  rcases hq with hq | hq
  swap
  · exact .inr (.inr ⟨q, hq, by rw [hd]; linarith⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq
  rw [← hd] at hb
  obtain ⟨x0, x1, y1⟩ := proj_side H hz hi hb
  rw [hd] at y1
  -- the closer end
  obtain ⟨b, hb0, hb1⟩ : ∃ b, 0 ≤ (D.fr (i, b)).loc z 0 ∧ (D.fr (i, b)).loc z 0 ≤ D.ℓ i / 2 := by
    rcases le_total ((D.F i).loc z 0) (D.ℓ i / 2) with h | h
    · exact ⟨false, x0, h⟩
    · refine ⟨true, ?_, ?_⟩ <;> rw [(fr_loc (D := D) (i, true) z).2] <;>
          simp only [Bool.cond_true] <;> linarith
  set e : ι × Bool := (i, b) with he
  have hy := y_pos H e hz
  have hye : (D.fr e).loc z 1 < θ * τ := by
    rw [(fr_loc (D := D) e z).1]
    change (D.F i).loc z 1 < _
    linarith
  have hℓ := len_pos H hM i
  rcases lt_or_ge ((D.fr e).loc z 1) (3 * θ * (D.fr e).loc z 0) with h | h
  · refine .inl ⟨e, ?_, ?_, h, by linarith⟩
    · by_contra hx
      have : (D.fr e).loc z 0 = 0 := le_antisymm (not_lt.1 hx) hb0
      rw [this, mul_zero] at h
      linarith
    · change _ < 2 / 3 * D.ℓ i
      linarith
  have hx : (D.fr e).loc z 0 ≤ τ / 3 := by
    have : θ * (3 * (D.fr e).loc z 0) ≤ θ * τ := by linarith
    linarith [le_of_mul_le_mul_left this hθ]
  have hr : ‖z - (D.fr e).p‖ < τ := by
    have := (dist_loc (D := D) e z (D.fr e).p).2.2
    rw [(loc_p (D := D) e).1, (loc_p (D := D) e).2, sub_zero, sub_zero, abs_of_nonneg hb0,
      abs_of_pos hy] at this
    linarith
  rcases H.ends e with hf | ⟨v, hv⟩
  · exact .inr (.inr ⟨_, hf, by linarith⟩)
  have hpe : (D.fr e).p = (D.fr (D.fst v)).p := by
    rcases hv with hv | hv
    · rw [hv]
    · rw [hv, snd_p H]
  have hmid : 2 * θ * (D.fr e).loc z 0 < (D.fr e).loc z 1 := by
    have : 0 ≤ θ * (D.fr e).loc z 0 := by positivity
    rcases this.eq_or_lt with h1 | h1 <;> linarith
  -- the other end at the same vertex
  have other : ∀ e', (D.fr e').p = (D.fr e).p → z ∈ D.cone θ σ₁ e' ∨
      2 * θ * (D.fr e').loc z 0 < (D.fr e').loc z 1 := fun e' hp ↦ by
    have hy' := y_pos H e' hz
    rcases lt_or_ge (2 * θ * (D.fr e').loc z 0) ((D.fr e').loc z 1) with h1 | h1
    · exact .inr h1
    · have h2 : 0 < θ * (D.fr e').loc z 0 := by linarith
      have h3 := pos_of_mul_pos_right h2 hθ.le
      obtain ⟨d0, d1, -⟩ := dist_loc (D := D) e' z (D.fr e').p
      rw [(loc_p (D := D) e').1, sub_zero, hp] at d0
      rw [(loc_p (D := D) e').2, sub_zero, hp] at d1
      have d0' := (le_abs_self _).trans d0
      have d1' := (le_abs_self _).trans d1
      have h4 : σ₁ ≤ 1 / (8 * M ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        exact hσM
      have h5 : 1 / (8 * M ^ 2) ≤ 1 / (8 * M) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h6 : 1 / (8 * M) = 1 / M / 8 := by rw [div_div, mul_comm]
      have h7 := H.length e'.1
      have h8 : 0 < 1 / M := by positivity
      exact .inl ⟨h3, by linarith, by linarith, by linarith⟩
  rcases hv with hv | hv
  · rcases other (D.snd v) (by rw [snd_p H, hpe]) with h1 | h1
    · exact .inl ⟨_, h1⟩
    · exact .inr (.inl ⟨v, by rw [← hpe]; linarith, by rwa [← hv], h1⟩)
  · rcases other (D.fst v) hpe.symm with h1 | h1
    · exact .inl ⟨_, h1⟩
    · exact .inr (.inl ⟨v, by rw [← hpe]; linarith, h1, by rwa [← hv]⟩)

end PolyData

end Confinement
