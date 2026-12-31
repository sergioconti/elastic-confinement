/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.TentsMesh
import Confinement.Regions.Side

/-!
# Points in two affine triangles

[CM], Section 7.2, "Coverage and traces". A point in two affine triangles, which is not a site, is
in the interior of a genuine edge, and the two triangles are the ones of the edge
(`Dyadic.Dart.two_tri`). Each site of a triangle belongs to a dart of the triangle
(`Dyadic.Dart.site_dart`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma sum_from {E : Type*} [AddCommGroup E] (l : Fin 3)
    (f : Fin 3 → E) : ∑ i, f i = f l + f (l + 1) + f (l + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases l
  · rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    abel
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    abel

/-- Two pairs which agree with the same unordered pair agree up to the order. -/
lemma match_pair {α : Type*} {a b a' b' p q p' q' : α}
    (h1 : (a = p ∧ b = q) ∨ (a = q ∧ b = p)) (h2 : (a' = p' ∧ b' = q') ∨ (a' = q' ∧ b' = p'))
    (h3 : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p')) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

/-- Two adjacent sites on a side are the sites of a dart. -/
lemma edge_dart (M : MeshOK κ K N x Y) (q : Fc R.β R.A a₀) (l : Fin 3) {i : ℕ} (hi : i ≤ N) :
    ∃ h : Dart N x Y, h.q = q ∧ ((h.s₁ = sp (Y.S q) (qt N x q) l i ∧ h.s₂ = sp (Y.S q) (qt N x q)
    l (i + 1)) ∨ (h.s₁ = sp (Y.S q) (qt N x q) l (i + 1) ∧ h.s₂ = sp (Y.S q) (qt N x q) l i)) :=
  exists_dart M (sp_ne (M.sited q) l hi) ⟨_, dual_interval (M.sited q) hi⟩

/-- **Every site** of a triangle is the first site of a dart. -/
theorem site_dart (M : MeshOK κ K N x Y) {q : Fc R.β R.A a₀} {s : ℝ²}
    (hs : s ∈ sites N (Y.S q) (qt N x q)) : ∃ h : Dart N x Y, h.q = q ∧ h.s₁ = s := by
  obtain ⟨⟨l, i⟩, rfl⟩ := hs
  obtain ⟨h, hq, h1 | h1⟩ := edge_dart M q l (Nat.le_of_lt_succ i.2)
  · exact ⟨h, hq, h1.1⟩
  · exact ⟨h.nxt, hq, h1.2⟩

/-- **A point in two triangles** is a site, or it is in the interior of the edge between them. -/
theorem two_tri (M : MeshOK κ K N x Y) {q q' : Fc R.β R.A a₀}
    (hne : q ≠ q') {z : ℝ²} (h1 : z ∈ tri (Y.S q)) (h2 : z ∈ tri (Y.S q'))
    (hz : z ∉ sites N (Y.S q) (qt N x q)) : ∃ e : Dart N x Y,
    e.q = q ∧ (e.op M).q = q' ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = e.s₁ + t • e.vec := by
  have hS := M.sited q
  -- the side
  have hex : ∃ l, Y.S q l ∉ range (Y.S q') := by
    by_contra! hall
    exact hne (Y.ext_S M.hA M.ha M.ha' M.hβ hall)
  obtain ⟨l, hl⟩ := hex
  have hO := Y.orient_S M.hA M.ha M.ha' M.hβ q
  have hc := Y.conform_S M.hA M.ha M.ha' M.hβ q q' ⟨h1, h2⟩
  have hlz := lam_eq_zero hO hl hc
  obtain ⟨i, hi, hs⟩ := exists_interval hS h1 hlz
  -- the common vertices
  have vtx : ∀ m : Fin 3, m ≠ l → Y.S q m ∈ range (Y.S q') := fun m hm ↦ by
    by_contra h3
    have h4 := lam_eq_zero hO h3 hc
    obtain ⟨s1, s2⟩ := sum_lam hO z
    rw [sum_from l, hlz, zero_add] at s1
    rw [sum_from l, hlz, zero_smul, zero_add] at s2
    have p0 : Y.S q (l + 1) = sp (Y.S q) (qt N x q) l 0 := by rw [sp, hS.zero, zero_smul, add_zero]
    have p1 : Y.S q (l + 2) = sp (Y.S q) (qt N x q) l (N + 1) := by
      rw [sp, hS.one, one_smul, add_sub_cancel]
    rcases (by decide : ∀ l m : Fin 3, m ≠ l → m = l + 1 ∨ m = l + 2) l m hm with e | e
    · rw [e] at h4
      rw [h4, zero_add] at s1
      rw [h4, s1, zero_smul, one_smul, zero_add, p1] at s2
      exact hz (by rw [← s2]; exact sp_mem hS l le_rfl)
    · rw [e] at h4
      rw [h4, add_zero] at s1
      rw [h4, s1, zero_smul, one_smul, add_zero, p0] at s2
      exact hz (by rw [← s2]; exact sp_mem hS l (Nat.zero_le _))
  obtain ⟨m, hm⟩ : ∃ m, SameEdge (Y.S q) (Y.S q') l m := by
    obtain ⟨j₁, hj₁⟩ := vtx _ (add_one_ne l)
    obtain ⟨j₂, hj₂⟩ := vtx _ (add_two_ne l)
    have hj : j₁ ≠ j₂ := fun e ↦ by
      rw [e, hj₂] at hj₁
      exact (by decide : ∀ l : Fin 3, l + 2 ≠ l + 1) l (injective_of_orient hO hj₁)
    obtain ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (by decide : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
      ∃ m, (j₁ = m + 1 ∧ j₂ = m + 2) ∨ (j₁ = m + 2 ∧ j₂ = m + 1)) j₁ j₂ hj
    exacts [⟨m, .inl ⟨hj₁.symm, hj₂.symm⟩⟩, ⟨m, .inr ⟨hj₁.symm, hj₂.symm⟩⟩]
  obtain ⟨j, hj, cs⟩ := M.common q q' l m hm i hi
  obtain ⟨e, he, e1⟩ := edge_dart M q l hi
  obtain ⟨e', he', e2⟩ := edge_dart M q' m hj
  have h3 : e' = e.op M := by
    have h4 : e' ≠ e := fun h ↦ hne (by rw [← he, ← he', h])
    exact (eq_or_op M (h := e') (e := e) (match_pair e1 e2 cs)).resolve_left h4
  refine ⟨e, he, by rw [← h3, he'], ?_⟩
  have h5 : z ∈ segment ℝ e.s₁ e.s₂ := by
    rcases e1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    · exact hs
    · rw [segment_symm]; exact hs
  have n1 : z ≠ e.s₁ := fun h ↦ hz (by rw [h, ← he]; exact e.tr.v.c₁.1)
  have n2 : z ≠ e.s₂ := fun h ↦ hz (by rw [h, ← he]; exact e.tr.v.c₂.1)
  rw [segment_eq_image'] at h5
  obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := h5
  refine ⟨t, t0.lt_of_ne' fun h ↦ n1 (by rw [h]; simp), t1.lt_of_ne fun h ↦ n2 (by rw [h]; simp),
    rfl⟩

end Dyadic.Dart

end Confinement
