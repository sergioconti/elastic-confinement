/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Interp
import Confinement.Mesh.Nodes
import Confinement.Mesh.Star

/-!
# The affine triangles

[CM], Section 4.2. The triangulation of `Ω` is subdivided with the centers and with two nodes for
each edge. First we divide the triangles with the centers and the midpoints of the edges. An index
`(p, s)` stands for the quarter of the diamond at the edge `p`, with the larger endpoint of the edge
if `s` is true, the smaller one otherwise. Then we divide each diamond into the six affine triangles
of `face`. The index `(p, some s)` stands for the triangle with the vertices endpoint, node, center
in the quarter `(p, s)`, and `(p, none)` for the triangle with both nodes and with the endpoint
`side p`. So the two triangles with both nodes correspond to the two indices of the edge.
-/

open Set Metric Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

/-- The index of the larger endpoint. -/
noncomputable def kA (p : Ed β A₀ a₀) : Fin 3 := open Classical in
    if Larger (T β A₀ a₀ p.1 (p.2 + 1)) (T β A₀ a₀ p.1 (p.2 + 2)) then p.2 + 1 else p.2 + 2

/-- The index of the smaller endpoint. -/
noncomputable def kB (p : Ed β A₀ a₀) : Fin 3 := open Classical in
    if Larger (T β A₀ a₀ p.1 (p.2 + 1)) (T β A₀ a₀ p.1 (p.2 + 2)) then p.2 + 2 else p.2 + 1

lemma eA_eq (p : Ed β A₀ a₀) : eA p = T β A₀ a₀ p.1 (kA p) := by
  rw [eA, kA]
  split_ifs <;> rfl

lemma eB_eq (p : Ed β A₀ a₀) : eB p = T β A₀ a₀ p.1 (kB p) := by
  rw [eB, kB]
  split_ifs <;> rfl

lemma kAB (p : Ed β A₀ a₀) : kA p ≠ p.2 ∧ kB p ≠ p.2 ∧ kA p ≠ kB p ∧
    ∀ k, k ≠ p.2 → k = kA p ∨ k = kB p := by
  have e :
      ∀ l : Fin 3, (l + 1 ≠ l ∧ l + 2 ≠ l ∧ l + 1 ≠ l + 2 ∧ ∀ k, k ≠ l → k = l + 1 ∨ k = l + 2) ∧
      (l + 2 ≠ l ∧ l + 1 ≠ l ∧ l + 2 ≠ l + 1 ∧ ∀ k, k ≠ l → k = l + 2 ∨ k = l + 1) := by decide
  rw [kA, kB]
  split_ifs
  exacts [(e p.2).1, (e p.2).2]

/-- The point with coordinate `y` on the edge. -/
lemma lam_epos (p : Ed β A₀ a₀) (y : ℝ) (k : Fin 3) :
    lam (T β A₀ a₀ p.1) k (epos (eA p) (eB p) !₂[y, 0]) =
      if k = kA p then (1 + y) / 2 else if k = kB p then (1 - y) / 2 else 0 := by
  obtain ⟨h1, h2, -, -⟩ := edgeFrame_spec (atEdge p).facts.1
  have hab := (kAB p).2.2.1
  have e : epos (eA p) (eB p) !₂[y, 0] = epos (eA p) (eB p) !₂[-1, 0] +
      ((1 + y) / 2) • (epos (eA p) (eB p) !₂[1, 0] - epos (eA p) (eB p) !₂[-1, 0]) := by
    simp only [epos, Confinement.pos]
    have e1 : (!₂[y, 0] : ℝ²) = !₂[-1, 0] + ((1 + y) / 2) • (!₂[1, 0] - !₂[-1, 0]) := by
      ext i
      fin_cases i
      · simp
        ring
      · simp
    rw [e1, map_add, map_smul, map_sub]
    module
  rw [← h1, ← h2] at e
  rw [e, lam_line, eA_eq, eB_eq, lam_vertex (orient_T _), lam_vertex (orient_T _)]
  by_cases h3 : k = kA p
  · rw [ite_eq_left h3, ite_eq_left h3.symm, ite_eq_right (h3 ▸ hab.symm)]
    ring
  · rw [ite_eq_right h3, ite_eq_right (Ne.symm h3)]
    by_cases h4 : k = kB p
    · rw [ite_eq_left h4, ite_eq_left h4.symm]
      ring
    · rw [ite_eq_right h4, ite_eq_right (Ne.symm h4)]
      ring

/-- **The circumcenter is an interior point.** -/
lemma lam_cc_pos (t : Idx β A₀ a₀) (k : Fin 3) : 0 < lam (T β A₀ a₀ t) k (cc (T β A₀ a₀ t)) := by
  have hE := atEdge ((t, 0) : Ed β A₀ a₀)
  have hσ := onSideOf_side ((t, 0) : Ed β A₀ a₀)
  obtain ⟨hAB, h0, hα, hβ, hr⟩ := hE.facts
  have hs := ctg_sum h0
  rw [hr] at hs
  replace hα := cots_pos _ hα
  replace hβ := cots_pos _ hβ
  have hr0 : 0 < cotAt (T β A₀ a₀ t) 0 := cots_pos _ ⟨β, A₀, a₀, t, 0, rfl⟩
  obtain ⟨e, he⟩ := hE.perm
  have hc := hE.coord hσ
  have h1 := cc_eq hE hσ
  dsimp only at hc h1 hs hα hβ hr0 he
  generalize ctg (eA (t, 0)) (eB (t, 0)) (T β A₀ a₀ t 0) = α at *
  generalize ctg (eB (t, 0)) (T β A₀ a₀ t 0) (eA (t, 0)) = γ at *
  generalize cotAt (T β A₀ a₀ t) 0 = r at *
  -- the weights
  obtain ⟨w, hw⟩ :
      ∃ w : Fin 3 → ℝ, w = ![(1 - r * γ) / 2, (1 - r * α) / 2, r * (α + γ) / 2] := ⟨_, rfl⟩
  have p1 := mul_pos hα hβ
  have p2 := mul_pos hr0 hα
  have p3 := mul_pos hr0 hβ
  have hw0 : ∀ i, 0 < w i := by
    intro i
    rw [hw]
    fin_cases i
    · change 0 < (1 - r * γ) / 2
      linarith
    · change 0 < (1 - r * α) / 2
      linarith
    · change 0 < r * (α + γ) / 2
      linarith
  have hw1 : ∑ i, w i = 1 := by
    rw [hw, Fin.sum_univ_three]
    change (1 - r * γ) / 2 + (1 - r * α) / 2 + r * (α + γ) / 2 = 1
    ring
  have hs0 : α + γ ≠ 0 := by positivity
  have hc1 : (!₂[0, r] : ℝ²) = ∑ i, w i • tv α γ i := by
    rw [Fin.sum_univ_three, hw]
    ext i
    fin_cases i
    · change 0 =
        (1 - r * γ) / 2 * 1 + (1 - r * α) / 2 * (-1) + r * (α + γ) / 2 * (1 - α * (2 / (α + γ)))
      field_simp
      ring
    · change r = (1 - r * γ) / 2 * 0 + (1 - r * α) / 2 * 0 + r * (α + γ) / 2 * (2 / (α + γ))
      field_simp
      ring
  have h2 : cc (T β A₀ a₀ t) = ∑ i, (w ∘ e.symm) i • T β A₀ a₀ t i := by
    rw [h1, hc1, spos_eq, ← pos_sum _ _ _ hw1,
      ← Equiv.sum_comp e fun i ↦ (w ∘ e.symm) i • T β A₀ a₀ t i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.comp_apply, e.symm_apply_apply, ← spos_eq, ← hc i, he, Function.comp_apply]
  have hw2 : ∑ i, (w ∘ e.symm) i = 1 := by
    rw [← hw1]
    exact Equiv.sum_comp e.symm w
  rw [h2, lam_sum (orient_T t) hw2]
  exact hw0 _

/-! ### The quarters of the diamonds -/

/-- The midpoint of the edge. -/
noncomputable def mid (p : Ed β A₀ a₀) : ℝ² := epos (eA p) (eB p) !₂[0, 0]

lemma mid_opp {p q : Ed β A₀ a₀} (h : Opp p q) : mid p = mid q := by
  rw [mid, mid, h.ends.1, h.ends.2]

/-- The quarters of the diamonds. -/
noncomputable def qu (q : Ed β A₀ a₀ × Bool) : Fin 3 → ℝ² :=
  ![if q.2 then eA q.1 else eB q.1, mid q.1, cc (T β A₀ a₀ q.1.1)]

/-- The endpoint of the affine triangle. -/
noncomputable def kE (q : Ed β A₀ a₀ × Bool) : Fin 3 := if q.2 then kA q.1 else kB q.1

lemma kE_ne (q : Ed β A₀ a₀ × Bool) : kE q ≠ q.1.2 := by
  rw [kE]
  split_ifs
  exacts [(kAB q.1).1, (kAB q.1).2.1]

lemma qu_eq (q : Ed β A₀ a₀ × Bool) : qu q = sm (T β A₀ a₀ q.1.1) (cc (T β A₀ a₀ q.1.1))
    (fun l ↦ mid (q.1.1, l)) q.1.2 (kE q) := by
  have e : (if q.2 then eA q.1 else eB q.1) = T β A₀ a₀ q.1.1 (kE q) := by
    rw [kE, eA_eq, eB_eq]
    split_ifs <;> rfl
  rw [qu, sm, e]

lemma qu_zero (q : Ed β A₀ a₀ × Bool) : qu q 0 = T β A₀ a₀ q.1.1 (kE q) := by
  rw [qu_eq]
  rfl

/-- The six triangles in one triangle. -/
theorem star_mid (t : Idx β A₀ a₀) :
    Star (T β A₀ a₀ t) (cc (T β A₀ a₀ t)) fun l ↦ mid (t, l) := by
  refine ⟨orient_T t, lam_cc_pos t, fun l ↦ ?_, fun l k hk ↦ ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := kAB ((t, l) : Ed β A₀ a₀)
    exact (lam_epos (t, l) _ l).trans (by rw [ite_eq_right h1.symm, ite_eq_right h2.symm])
  · refine lt_of_lt_of_eq ?_ (lam_epos (t, l) _ k).symm
    rcases (kAB ((t, l) : Ed β A₀ a₀)).2.2.2 k hk with h3 | h3
    · rw [ite_eq_left h3]
      linarith
    · rw [ite_eq_right (h3 ▸ (kAB ((t, l) : Ed β A₀ a₀)).2.2.1.symm), ite_eq_left h3]
      linarith

lemma orient_qu (q : Ed β A₀ a₀ × Bool) : orient (qu q 0) (qu q 1) (qu q 2) ≠ 0 := by
  rw [qu_eq]
  exact (star_mid q.1.1).orient_sm (kE_ne q)

lemma qu_subset_T (q : Ed β A₀ a₀ × Bool) : tri (qu q) ⊆ tri (T β A₀ a₀ q.1.1) := by
  rw [qu_eq]
  exact (star_mid q.1.1).subset _ _

/-- The six triangles cover the triangle. -/
lemma qu_cover_T (t : Idx β A₀ a₀) {z : ℝ²} (hz : z ∈ tri (T β A₀ a₀ t)) :
    ∃ q : Ed β A₀ a₀ × Bool, q.1.1 = t ∧ z ∈ tri (qu q) := by
  obtain ⟨l, k, hk, h⟩ := (star_mid t).cover hz
  rcases (kAB ((t, l) : Ed β A₀ a₀)).2.2.2 k hk with h3 | h3
  · refine ⟨((t, l), true), rfl, ?_⟩
    rw [qu_eq]
    subst h3
    exact h
  · refine ⟨((t, l), false), rfl, ?_⟩
    rw [qu_eq]
    subst h3
    exact h

section

variable (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)

include hA ha ha' hβ

/-- **The quarters meet in common faces.** -/
theorem conform_qu {q q' : Ed β A₀ a₀ × Bool} (hne : q ≠ q') :
    tri (qu q) ∩ tri (qu q') ⊆ convexHull ℝ (range (qu q) ∩ range (qu q')) := by
  rw [qu_eq, qu_eq]
  by_cases ht : q.1.1 = q'.1.1
  · obtain ⟨⟨t, l⟩, s⟩ := q
    obtain ⟨⟨t', l'⟩, s'⟩ := q'
    change t = t' at ht
    subst ht
    refine (star_mid t).conform (kE_ne _) (kE_ne _) fun h ↦ ?_
    obtain ⟨h1, h2⟩ := h
    change l = l' at h1
    subst h1
    have h3 := (kAB ((t, l) : Ed β A₀ a₀)).2.2.1
    cases s <;> cases s'
    exacts [hne rfl, h3 h2.symm, h3 h2, hne rfl]
  · refine (star_mid _).conform_two (star_mid _) (conform_T hA ha.le ha' hβ ht).le
      (not_range_subset hA ha.le ha' hβ ht) (not_range_subset hA ha.le ha' hβ (Ne.symm ht))
      (fun l m h ↦ ?_) (kE_ne _) (kE_ne _)
    exact mid_opp (p := (q.1.1, l)) (q := (q'.1.1, m)) ⟨ht, h⟩

/-- **Values at the vertices of the quarters.** Values which are given by a function at the vertices
of the triangulation, and which are the same for the two indices of an edge, do not depend on the
quarter. -/
theorem compat_qu {E : Type*} (f : ℝ² → E) (n : Ed β A₀ a₀ → E) (c : Idx β A₀ a₀ → E)
    (hn : ∀ p, n (Dyadic.opp p) = n p) (q q' : Ed β A₀ a₀ × Bool) (i j : Fin 3)
    (h : qu q i = qu q' j) : (![f (qu q 0), n q.1, c q.1.1] : Fin 3 → E) i =
    (![f (qu q' 0), n q'.1, c q'.1.1] : Fin 3 → E) j := by
  have e0 : ∀ q : Ed β A₀ a₀ × Bool, qu q 0 = T β A₀ a₀ q.1.1 (kE q) := fun q ↦ by rw [qu_eq]; rfl
  have hin : ∀ (q : Ed β A₀ a₀ × Bool) (i : Fin 3), qu q i ∈ tri (T β A₀ a₀ q.1.1) :=
    fun q i ↦ qu_subset_T q (subset_convexHull ℝ _ (mem_range_self i))
  have hcon : ∀ t u : Idx β A₀ a₀, t ≠ u → tri (T β A₀ a₀ t) ∩ tri (T β A₀ a₀ u) ⊆ convexHull ℝ
      (range (T β A₀ a₀ t) ∩ range (T β A₀ a₀ u)) := fun t u h ↦ (conform_T hA ha.le ha' hβ h).le
  -- a center is in one triangle only
  have cen : ∀ t u : Idx β A₀ a₀, cc (T β A₀ a₀ t) ∈ tri (T β A₀ a₀ u) → t = u := fun t u h ↦ by
    by_contra hne
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := not_subset.1 (not_range_subset hA ha.le ha' hβ hne)
    exact (lam_cc_pos t j).ne' (lam_eq_zero (orient_T t) hj
      (hcon t u hne ⟨(mem_tri_iff (orient_T t)).2 fun k ↦ (lam_cc_pos t k).le, h⟩))
  -- a center is not on the boundary
  have cen' : ∀ (t : Idx β A₀ a₀) (q : Ed β A₀ a₀ × Bool), cc (T β A₀ a₀ t) = qu q 0 ∨
      cc (T β A₀ a₀ t) = mid q.1 → False := fun t q h ↦ by
    have h1 : t = q.1.1 := cen _ _ (by
      rcases h with h | h <;> rw [h]
      exacts [hin q 0, hin q 1])
    subst h1
    have h2 := lam_cc_pos q.1.1 q.1.2
    rcases h with h | h <;> rw [h] at h2
    · rw [e0, lam_vertex (orient_T _), ite_eq_right (kE_ne q)] at h2
      exact lt_irrefl _ h2
    · exact h2.ne' ((star_mid q.1.1).M_zero q.1.2)
  -- a midpoint is not a vertex
  have nod : ∀ q q' : Ed β A₀ a₀ × Bool, mid q.1 = qu q' 0 → False := fun q q' h ↦ by
    have h1 : ∃ m, mid q.1 = T β A₀ a₀ q.1.1 m := by
      by_cases ht : q'.1.1 = q.1.1
      · rw [h, e0, ht]
        exact ⟨_, rfl⟩
      · have h2 : T β A₀ a₀ q'.1.1 (kE q') ∈ tri (T β A₀ a₀ q.1.1) := by
          rw [← e0, ← h]
          exact hin q 1
        obtain ⟨m, hm⟩ := (star_mid q'.1.1).common_vertex (hcon _ _ ht) h2
        exact ⟨m, by rw [h, e0, hm]⟩
    obtain ⟨m, hm⟩ := h1
    have h2 := (star_mid q.1.1).M_lt q.1.2 m
    have h3 : lam (T β A₀ a₀ q.1.1) m (mid (q.1.1, q.1.2)) = 1 := by
      change lam (T β A₀ a₀ q.1.1) m (mid q.1) = 1
      rw [hm, lam_vertex (orient_T _), ite_eq_left rfl]
    linarith
  -- a midpoint determines the edge
  have nodn : ∀ p p' : Ed β A₀ a₀, mid p = mid p' → n p = n p' := fun p p' h ↦ by
    have hp : ∀ p : Ed β A₀ a₀, ∀ j, j ≠ p.2 → 0 < lam (T β A₀ a₀ p.1) j (mid p) :=
      fun p j hj ↦ (star_mid p.1).M_pos p.2 j hj
    by_cases ht : p.1 = p'.1
    · obtain ⟨t, l⟩ := p
      obtain ⟨t', l'⟩ := p'
      change t = t' at ht
      subst ht
      have : l = l' := by
        by_contra hl
        have h1 := hp (t, l') l hl
        rw [← h] at h1
        exact h1.ne' ((star_mid t).M_zero l)
      rw [this]
    · have hz : mid p ∈ tri (T β A₀ a₀ p.1) ∩ tri (T β A₀ a₀ p'.1) :=
        ⟨hin (p, true) 1, h ▸ hin (p', true) 1⟩
      obtain ⟨m, hs⟩ := (star_mid p.1).common_side (hcon _ _ ht) (hp p) hz
      have hm : m = p'.2 := Star.same_side (star_mid p'.1) (hcon _ _ ht)
        (not_range_subset hA ha.le ha' hβ ht) hs (h ▸ hp p') hz
      subst hm
      rw [Opp.eq hA ha ha' hβ (p := p) (q := p') ⟨ht, hs⟩, hn]
  fin_cases i <;> fin_cases j
  · exact congrArg f h
  · exact (nod q' q h.symm).elim
  · exact (cen' _ q (.inl h.symm)).elim
  · exact (nod q q' h).elim
  · exact nodn _ _ h
  · exact (cen' _ q (.inr h.symm)).elim
  · exact (cen' _ q' (.inl h)).elim
  · exact (cen' _ q' (.inr h)).elim
  · exact congrArg c (cen _ _ (by
      have h1 : cc (T β A₀ a₀ q.1.1) = qu q' 2 := h
      rw [h1]
      exact hin q' 2))

end

end Dyadic

end Confinement
