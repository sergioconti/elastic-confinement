/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Meet

/-!
# The regions cover the triangle

[CM], Section 7.2, "Coverage and traces". Every point of an affine triangle is in a junction, or in
a corridor, or in the cell of a site (`Lines.cover`). Close to a circumcenter this is `Fan.cover`.
Otherwise at most one edge has to be considered. No information on the components of the complement
of the corridors and junctions is needed.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {M : MeshOK κ K N x Y} {ε : ℝ}
  {Q t na nb : Dart N x Y → ℝ²} {L : Dart N x Y → ℝ} (H : Lines M ε Q t na nb L) (hε : Small κ K ε)

include H

/-- The lines of an artificial edge with the opposite orientation. -/
lemma Lines.op_lines {h : Dart N x Y} (hq : (h.op M).q = h.q)
    (z : ℝ²) : la Q na (h.op M) z = -lb Q nb h z ∧ lb Q nb (h.op M) z = -la Q na h z := by
  refine ⟨H.op h hq z, ?_⟩
  have := H.op (h.op M) (op_q M hq) z
  rw [op_op] at this
  linarith

include hε

/-- If the second site is further away, the point is on the side of the first site. -/
lemma Lines.side_a {h : Dart N x Y} {z : ℝ²} (hz : z ∈ tri (Y.S h.q))
    (h1 : mG κ K / 2 * h.len ^ 2 ≤ gap h.s₁ h.s₂ z) : la Q na h z ≤ 0 := by
  by_contra! h2
  have h3 := (H.gap_near hε.one h hz).1 h2.le
  have hl2 : 0 < h.len ^ 2 := pow_pos h.len_pos 2
  have h4 : 6 * K ^ 2 * ε < mG κ K / 2 := by
    have := mul_nonneg (sq_nonneg K) H.ε_nonneg
    linarith [hε.far]
  have h5 := mul_lt_mul_of_pos_right h4 hl2
  linarith

lemma Lines.side_b {h : Dart N x Y} {z : ℝ²} (hz : z ∈ tri (Y.S h.q))
    (h1 : mG κ K / 2 * h.len ^ 2 ≤ gap h.s₂ h.s₁ z) : 0 ≤ lb Q nb h z := by
  by_contra! h2
  have h3 := (H.gap_near hε.one h hz).2.2.2 h2.le
  have hl2 : 0 < h.len ^ 2 := pow_pos h.len_pos 2
  have h4 : 6 * K ^ 2 * ε < mG κ K / 2 := by
    have := mul_nonneg (sq_nonneg K) H.ε_nonneg
    linarith [hε.far]
  have h5 := mul_lt_mul_of_pos_right h4 hl2
  have h6 : gap h.s₂ h.s₁ z = -gap h.s₁ h.s₂ z := by
    simp only [gap]
    ring
  linarith

/-- If the third site is further away, the point is outside of the junction. -/
lemma Lines.side_h {h : Dart N x Y} {z : ℝ²} (hz : z ∈ tri (Y.S h.q)) (h1 : 0 ≤ la Q na h z)
    (h2 : lb Q nb h z ≤ 0) (h3 : mG κ K / 2 * h.len ^ 2 ≤ gap h.s₁ h.s₃ z) : lh Q t h z ≤ 0 := by
  by_contra! h4
  have h5 := (H.gap_third hε.one h hz h1 h2).2 h4.le
  have hl2 : 0 < h.len ^ 2 := pow_pos h.len_pos 2
  have h6 : 12 * K ^ 2 * ε < mG κ K / 2 := by
    have := mul_nonneg (sq_nonneg K) H.ε_nonneg
    linarith [hε.far]
  have h7 := mul_lt_mul_of_pos_right h6 hl2
  linarith

omit H hε in lemma len_q {h : Dart N x Y} {q : Fc R.β R.A a₀}
    (hq : h.q = q) : h.len = edgeH (eA q.1) (eB q.1) := by rw [len, hq]

/-- **A criterion for the cell of `s`**: for each other site either it is further away, or the point
is on the correct side of the strip. -/
lemma Lines.mem_cell {q : Fc R.β R.A a₀} {s z : ℝ²} (hz : z ∈ tri (Y.S q))
    (H' : ∀ v ∈ sites N (Y.S q) (qt N x q),
    v ≠ s → mG κ K / 2 * edgeH (eA q.1) (eB q.1) ^ 2 ≤ gap s v z ∨ ∃ e : Dart N x Y,
    e.q = q ∧ ((e.s₁ = s ∧ e.s₂ = v ∧ la Q na e z ≤ 0) ∨ (e.s₁ = v ∧ e.s₂ = s ∧ 0 ≤ lb Q nb e z))) :
    z ∈ cell Q na nb q s := by
  refine ⟨hz, fun h hq ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · subst hs
    rcases H' h.s₂ (by rw [← hq]; exact h.tr.v.c₂.1) h.tr.v.n₁₂.symm
      with h1 | ⟨e, he, ⟨a, b, c⟩ | ⟨a, b, c⟩⟩
    · rw [← len_q hq] at h1
      exact H.side_a hε (by rwa [hq]) h1
    · rwa [unique M a.symm b.symm]
    · have e1 : h = e.op M :=
        unique M (b.symm.trans (e.op_spec M).1.symm) (a.symm.trans (e.op_spec M).2.1.symm)
      rw [e1, (H.op_lines (by rw [← e1, hq, he]) z).1]
      linarith
  · subst hs
    rcases H' h.s₁ (by rw [← hq]; exact h.tr.v.c₁.1) h.tr.v.n₁₂
      with h1 | ⟨e, he, ⟨a, b, c⟩ | ⟨a, b, c⟩⟩
    · rw [← len_q hq] at h1
      exact H.side_b hε (by rwa [hq]) h1
    · have e1 : h = e.op M :=
        unique M (b.symm.trans (e.op_spec M).1.symm) (a.symm.trans (e.op_spec M).2.1.symm)
      rw [e1, (H.op_lines (by rw [← e1, hq, he]) z).2]
      linarith
    · rwa [unique M a.symm b.symm]

/-- **A criterion for the corridor.** -/
lemma Lines.mem_corridor {h : Dart N x Y} {z : ℝ²} (hz : z ∈ tri (Y.S h.q)) (h1 : 0 ≤ la Q na h z)
    (h2 : lb Q nb h z ≤ 0) (h3 : lh Q t h z ≤ 0 ∨ mG κ K / 2 * h.len ^ 2 ≤ gap h.s₁ h.s₃ z)
    (h4 : (h.op M).q = h.q → mG κ K / 2 * h.len ^ 2 ≤ gap h.s₂ (h.op M).s₃ z) :
    z ∈ corridor M Q t na nb h := by
  refine ⟨hz, h1, h2, h3.elim id (H.side_h hε hz h1 h2), fun hq ↦ ?_⟩
  obtain ⟨e1, e2⟩ := H.op_lines hq z
  refine H.side_h hε (by rwa [hq]) (by rw [e1]; linarith) (by rw [e2]; linarith) ?_
  rw [(h.op_spec M).1, len_q hq]
  exact h4 hq

/-- **The regions cover the triangle.** -/
theorem Lines.cover {q : Fc R.β R.A a₀} {z : ℝ²} (hz : z ∈ tri (Y.S q)) :
    (∃ h : Dart N x Y, h.q = q ∧ z ∈ junction Q t h) ∨ (∃ h : Dart N x Y, h.q = q ∧
    z ∈ corridor M Q t na nb h) ∨ ∃ s ∈ sites N (Y.S q) (qt N x q), z ∈ cell Q na nb q s := by
  have hl2 : 0 < edgeH (eA q.1) (eB q.1) ^ 2 := pow_pos (edgeH_e_pos q.1) 2
  obtain ⟨s, hs, H₁ | ⟨h, rfl, hsh, H₁⟩ | ⟨h, rfl, hh⟩⟩ := near_cases M hz
  · -- close to one site
    refine .inr (.inr ⟨s, hs.1, H.mem_cell hε hz fun v hv hvs ↦ .inl (le_trans ?_ (H₁ v hv hvs))⟩)
    have hκ := M.κ_pos
    have hK := M.one_le
    have : 0 ≤ mG κ K := by unfold mG; positivity
    gcongr
    linarith
  · -- close to one edge
    obtain ⟨m0, m1⟩ := mG_le M h
    change 0 < h.len ^ 2 at hl2
    change ∀ v ∈ _, _ → _ → mG κ K * h.len ^ 2 ≤ _ at H₁
    obtain ⟨g1, g2, g3, g4⟩ := H.gap_near hε.one h hz
    have h6 : 6 * K ^ 2 * ε * h.len ^ 2 ≤ mG κ K / 2 * h.len ^ 2 := by
      have := mul_nonneg (sq_nonneg K) H.ε_nonneg
      gcongr
      linarith [hε.far]
    have h7 : 0 < mG κ K * h.len ^ 2 := mul_pos m0 hl2
    have tr : ∀ a b v : ℝ², gap a v z = gap b v z + gap a b z := fun a b v ↦ by
      simp only [gap]
      ring
    have hfl : gap h.s₂ h.s₁ z = -gap h.s₁ h.s₂ z := by
      simp only [gap]
      ring
    have c12 : (0 ≤ gap h.s₁ h.s₂ z ∧ s = h.s₁) ∨ (gap h.s₁ h.s₂ z ≤ 0 ∧ s = h.s₂) := by
      rcases hsh with rfl | rfl
      · exact .inl ⟨(closest_iff hs.1).1 hs _ h.tr.v.c₂.1, rfl⟩
      · have := (closest_iff hs.1).1 hs _ h.tr.v.c₁.1
        exact .inr ⟨by linarith, rfl⟩
    -- the other sites are far from both
    have f1 : -(6 * K ^ 2 * ε * h.len ^ 2) ≤ gap h.s₁ h.s₂ z → ∀ v ∈ sites N (Y.S h.q) (qt N x h.q),
        v ≠ h.s₁ → v ≠ h.s₂ → mG κ K / 2 * h.len ^ 2 ≤ gap h.s₁ v z := fun h0 v hv n1 n2 ↦ by
      have k := H₁ v hv n1 n2
      rcases c12 with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · linarith
      · linarith [tr h.s₁ h.s₂ v]
    have f2 : gap h.s₁ h.s₂ z ≤ 6 * K ^ 2 * ε * h.len ^ 2 → ∀ v ∈ sites N (Y.S h.q) (qt N x h.q),
        v ≠ h.s₁ → v ≠ h.s₂ → mG κ K / 2 * h.len ^ 2 ≤ gap h.s₂ v z := fun h0 v hv n1 n2 ↦ by
      have k := H₁ v hv n1 n2
      rcases c12 with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · linarith [tr h.s₂ h.s₁ v]
      · linarith
    rcases le_total (la Q na h z) 0 with a1 | a1
    · refine .inr (.inr ⟨h.s₁, h.tr.v.c₁.1, H.mem_cell hε hz fun v hv hvs ↦ ?_⟩)
      by_cases hv2 : v = h.s₂
      · exact .inr ⟨h, rfl, .inl ⟨rfl, hv2.symm, a1⟩⟩
      · exact .inl (f1 (g2 a1) v hv hvs hv2)
    rcases le_total (lb Q nb h z) 0 with b1 | b1
    · refine .inr (.inl ⟨h, rfl, H.mem_corridor hε hz a1 b1 (.inr ?_) fun hq ↦ ?_⟩)
      · exact f1 (g4 b1) _ h.tr.v.c₃.1 h.tr.v.n₁₃.symm h.tr.v.n₂₃.symm
      · have h3 := op_third M h
        unfold IsSite at h3
        push Not at h3
        exact f2 (g1 a1) _ (by rw [← hq]; exact (h.op M).tr.v.c₃.1) h3.1 h3.2.1
    · refine .inr (.inr ⟨h.s₂, h.tr.v.c₂.1, H.mem_cell hε hz fun v hv hvs ↦ ?_⟩)
      by_cases hv2 : v = h.s₁
      · exact .inr ⟨h, rfl, .inr ⟨hv2.symm, rfl, b1⟩⟩
      · exact .inl (f2 (g3 b1) v hv hv2 hvs)
  · -- close to a circumcenter
    obtain ⟨m0, m1⟩ := mG_le M h
    change 0 < h.len ^ 2 at hl2
    have far : ∀ s v, IsSite h s → v ∈ sites N (Y.S h.q) (qt N x h.q) → ¬ IsSite h v →
        mG κ K / 2 * h.len ^ 2 ≤ gap s v z := fun s v h1 h2 h3 ↦ by
      refine le_trans ?_ (center_far M hh h1 h2 h3)
      gcongr
      linarith
    rcases Fan.cover (H.fan hε h) z with h1 | ⟨i, h1, h2, h3⟩ | ⟨i, h1, h2⟩
    · exact .inl ⟨h, rfl, h1 0, h1 1, h1 2⟩
    · have T := tr3_tri h i
      obtain ⟨q1, q2, q3⟩ := tri_q T
      rw [Fan.b, tr3_succ] at h2
      refine .inr (.inl ⟨tr3 h i, q1, H.mem_corridor hε (by rwa [q1]) h1 h2 (.inl h3) fun hq ↦ ?_⟩)
      have h4 := op_third M (tr3 h i)
      rw [← site_of_tri T] at h4
      rw [q3]
      refine far _ _ ((site_of_tri T _).2 (.inr (.inl rfl))) ?_ h4
      rw [← q1, ← hq]
      exact ((tr3 h i).op M).tr.v.c₃.1
    · have T := tr3_tri h i
      rw [Fan.b, tr3_succ] at h2
      rw [Fan.a, tr3_succ] at h1
      generalize tr3 h i = e at T h1 h2
      obtain ⟨q1, q2, q3⟩ := tri_q T
      refine .inr (.inr ⟨e.s₂, by rw [← q1]; exact e.tr.v.c₂.1, H.mem_cell hε hz fun v hv hvs ↦ ?_⟩)
      by_cases hv' : IsSite h v
      · rw [site_of_tri T] at hv'
        rcases hv' with rfl | rfl | rfl
        · exact .inr ⟨e, q1, .inr ⟨rfl, rfl, h2⟩⟩
        · exact absurd rfl hvs
        · exact .inr ⟨e.nxt, q1, .inl ⟨rfl, rfl, h1⟩⟩
      · exact .inl (far _ _ ((site_of_tri T _).2 (.inr (.inl rfl))) hv hv')

end Dyadic.Dart

end Confinement
