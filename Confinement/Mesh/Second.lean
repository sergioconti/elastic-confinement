/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Opposite
import Confinement.Mesh.SiteSummary
import Confinement.Mesh.Creases

/-!
# The second triangulation

[CM], Sections 4.3 and 4.5. The triangles of the second triangulation of all affine triangles form a
triangulation: each edge is also an edge of a second triangle, on the other side, and triangles at a
site with overlapping sectors coincide.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

section

variable (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)
  (Y : Coord β A₀ a₀)

include hA ha ha' hβ

variable {N : ℕ} {x : Key × ℕ → ℝ} {κ : ℝ}
  (hS : ∀ q, Sited (κ * edgeH (eA q.1) (eB q.1) ^ 2) N (Y.S q) (qt N x q))

include hS

/-- **Overlapping sectors.** -/
theorem overlap {q q' : Fc β A₀ a₀}
    {z s a b z' a' b' ξ : ℝ²} (T : Tr N (Y.S q) (qt N x q) z s a b)
    (T' : Tr N (Y.S q') (qt N x q') z' s a' b') (h1 : ξ ∈ ocone (a - s) (b - s))
    (h2 : ξ ∈ ocone (a' - s) (b' - s)) : q = q' ∧ z = z' ∧ a = a' ∧ b = b' := by
  by_cases hq : q = q'
  · subst hq
    exact ⟨rfl, T.overlap (hS q) T' h1 h2⟩
  · exfalso
    obtain ⟨ε, hε, H⟩ := T.near (hS q) h1
    obtain ⟨ε', hε', H'⟩ := T'.near (hS q') h2
    have hm : 0 < min ε ε' := lt_min hε hε'
    exact Y.no_common hA ha ha' hβ hq (H _ hm (min_le_left _ _))
      ((mem_tri_iff (Y.orient_S hA ha ha' hβ q')).2 fun l ↦ (H' _ hm (min_le_right _ _) l).le)

variable (hκ : 0 < κ)
  (hD : ∀ q, ∀ s s', s ≠ s' → (Dual N (Y.S q) (qt N x q) s s').Nonempty → ∃ z₁ z₂,
    κ * edgeH (eA q.1) (eB q.1) ≤ dist z₁ z₂ ∧ Dual N (Y.S q) (qt N x q) s s' = segment ℝ z₁ z₂ ∧
    IsEnd N (Y.S q) (qt N x q) s s' z₁ ∧ IsEnd N (Y.S q) (qt N x q) s s' z₂)
  (hC : ∀ q q' l m, SameEdge (Y.S q) (Y.S q') l m → ∀ i ≤ N, ∃ j ≤ N,
    (sp (Y.S q) (qt N x q) l i = sp (Y.S q') (qt N x q') m j ∧
      sp (Y.S q) (qt N x q) l (i + 1) = sp (Y.S q') (qt N x q') m (j + 1)) ∨
    (sp (Y.S q) (qt N x q) l i = sp (Y.S q') (qt N x q') m (j + 1) ∧
      sp (Y.S q) (qt N x q) l (i + 1) = sp (Y.S q') (qt N x q') m j))

include hκ hD hC

/-- **The other side of an edge.** -/
theorem exists_across {q : Fc β A₀ a₀} {z s₁ s₂ s₃ : ℝ²}
  (T : Tr N (Y.S q) (qt N x q) z s₁ s₂ s₃) : ∃ q' z' s₄, Tr N (Y.S q') (qt N x q') z' s₂ s₁ s₄ ∧
  (∃ e : ℝ, 0 < e ∧ z = z' + e • J (s₂ - s₁) ∧ κ * edgeH (eA q.1) (eB q.1) ≤ dist z z') ∧
      -- the neighbor is in the same affine triangle, or the edge is on a side
      (q' = q ∨ ∃ l m, (q ≠ q' ∧ SameEdge (Y.S q) (Y.S q') l m) ∧
      ∃ i ≤ N, (s₁ = sp (Y.S q) (qt N x q) l i ∧ s₂ = sp (Y.S q) (qt N x q) l (i + 1)) ∨
      (s₁ = sp (Y.S q) (qt N x q) l (i + 1) ∧ s₂ = sp (Y.S q) (qt N x q) l i)) := by
  have hl := edgeH_e_pos q.1
  have hz : z ∈ Dual N (Y.S q) (qt N x q) s₁ s₂ := ⟨T.v.mem, T.v.c₁, T.v.c₂⟩
  obtain ⟨z', e, he, hk, hd, H⟩ := T.other (by positivity) (hD q s₁ s₂ T.v.n₁₂ ⟨z, hz⟩)
  rcases H with ⟨s₄, h4⟩ | ⟨hz', l, i, hi, hs⟩
  · exact ⟨q, z', s₄, h4, ⟨e, he, hk, hd⟩, .inl rfl⟩
  -- the edge is on the side `l`
  obtain ⟨q', m, hne, hside⟩ := Y.neighbor hA ha ha' hβ q l
  obtain ⟨j, hj, hc⟩ := hC q q' l m hside i hi
  have hI := dual_interval (hS q') (l := m) hj
  have hm : z' ∈ Dual N (Y.S q') (qt N x q') s₁ s₂ := by
    have hI' := hI
    rw [midpoint_comm] at hI'
    rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
      rw [hz', e1, e2, c1, c2]
    exacts [hI, ⟨hI'.1, hI'.2.2, hI'.2.1⟩, ⟨hI'.1, hI'.2.2, hI'.2.1⟩, hI]
  have h0 : lam (Y.S q) l z' = 0 := by
    have k1 := sp_mem_side (hS q) l i
    have k2 := sp_mem_side (hS q) l (i + 1)
    have k3 : lam (Y.S q) l s₁ = 0 ∧ lam (Y.S q) l s₂ = 0 := by
      rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      exacts [⟨k1, k2⟩, ⟨k2, k1⟩]
    have k4 : z' = s₁ + (1 / 2 : ℝ) • (s₂ - s₁) := by
      rw [hz', midpoint_eq_smul_add, invOf_eq_inv]
      module
    rw [k4, lam_line, k3.1, k3.2]
    ring
  -- the other end of the dual edge in the neighbor
  obtain ⟨w₁, w₂, hw, hDe, E₁, E₂⟩ := dual_segment (hS q') T.v.n₁₂ ⟨z', hm⟩
  have hw' :
      ∃ w u, w ∈ Dual N (Y.S q') (qt N x q') s₁ s₂ ∧ Vtx N (Y.S q') (qt N x q') w s₁ s₂ u := by
    have hw₁ : w₁ ∈ Dual N (Y.S q') (qt N x q') s₁ s₂ := hDe ▸ left_mem_segment ℝ _ _
    have hw₂ : w₂ ∈ Dual N (Y.S q') (qt N x q') s₁ s₂ := hDe ▸ right_mem_segment ℝ _ _
    rcases E₁ with ⟨u, hu⟩ | E₁
    · exact ⟨w₁, u, hw₁, hu⟩
    rcases E₂ with ⟨u, hu⟩ | E₂
    · exact ⟨w₂, u, hw₂, hu⟩
    · exact absurd (E₁.1.trans E₂.1.symm) hw
  obtain ⟨w, u, hwD, hu⟩ := hw'
  have f1 := sub_of_gap T.v.n₁₂ (Dual.gap_eq hm) (Dual.gap_eq hwD)
  obtain ⟨f, hf⟩ : ∃ f, f = ⟪w - z', J (s₂ - s₁)⟫ / ⟪J (s₂ - s₁), J (s₂ - s₁)⟫ := ⟨_, rfl⟩
  rw [← hf] at f1
  have f0 : f < 0 := by
    have k1 := Y.neighbor_side hA ha ha' hβ hne hside (hu.lam_pos (hS q'))
    have k2 := T.v.lam_pos (hS q) l
    have k3 : w = z' + (f / e) • (z - z') := by
      rw [hk, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ he.ne', ← f1, add_sub_cancel]
    rw [k3, lam_line, h0, zero_add, sub_zero] at k1
    have k4 : f / e < 0 := by
      by_contra! hcon
      exact absurd k1 (mul_nonneg hcon k2.le).not_gt
    by_contra! hcon
    exact absurd k4 (div_nonneg hcon he.le).not_gt
  refine ⟨q', w, u, ⟨hu.swap, ?_⟩, ⟨e - f, by linarith, ?_, ?_⟩,
    .inr ⟨l, m, ⟨hne, hside⟩, i, hi, hs⟩⟩
  · rw [cr_flip]
    have g1 := gap_add s₁ u z' (w - z')
    rw [add_sub_cancel, hu.gap_eq.2, f1, real_inner_smul_left, ← cr_eq] at g1
    have g2 := (closest_iff hm.2.1.1).1 hm.2.1 u hu.c₃.1
    have g3 : 0 ≤ -f * -cr (s₂ - s₁) (u - s₁) := by linarith
    have g4 := (mul_nonneg_iff_of_pos_left (by linarith : 0 < -f)).1 g3
    exact lt_of_le_of_ne g4 fun h0 ↦ hu.cr_ne (neg_eq_zero.1 h0.symm)
  · have g1 : w = z' + f • J (s₂ - s₁) := by rw [← f1, add_sub_cancel]
    rw [g1, hk]
    module
  · have g1 : z - w = (e - f) • J (s₂ - s₁) := by
      rw [← sub_sub_sub_cancel_right z w z', f1, hk]
      module
    have g2 : z - z' = e • J (s₂ - s₁) := by
      rw [hk]
      module
    refine hd.trans ?_
    rw [dist_eq_norm, dist_eq_norm, g1, g2, norm_smul, norm_smul, Real.norm_of_nonneg he.le,
      Real.norm_of_nonneg (by linarith)]
    gcongr
    linarith

end

end Dyadic

end Confinement
