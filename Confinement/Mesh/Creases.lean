/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.PairJumps

/-!
# The creases

[CM], Sections 4.2 and 4.3. Two different affine triangles with two common vertices form a crease of
one of the types of `Crease`. Each side of an affine triangle is also a side of another one, on the
other side.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

/-- What a vertex of an affine triangle is: a vertex of the triangulation, a node or a center. -/
abbrev Vert (β : ℝ² → ℝ) (A₀ a₀ : ℝ) := ℝ² ⊕ Ed β A₀ a₀ ⊕ Idx β A₀ a₀

/-- The vertices of an affine triangle. -/
noncomputable def vid (q : Fc β A₀ a₀) : Fin 3 → Vert β A₀ a₀ :=
  vals .inl (fun p ↦ .inr (.inl p)) (fun t ↦ .inr (.inr t)) q

lemma vid_some (p : Ed β A₀ a₀) (s : Bool) :
    vid (p, some s) = ![.inl (ep s p), .inr (.inl p), .inr (.inr p.1)] := vals_some _ _ _ _ _

lemma vid_none (p : Ed β A₀ a₀) : vid (p, none) =
    ![.inl (ep (side p) p), .inr (.inl (sd true p)), .inr (.inl (sd false p))] := rfl

lemma some_inv {a : ℝ²} {p : Ed β A₀ a₀} {t : Idx β A₀ a₀} (j : Fin 3) {f : Fin 3 → Vert β A₀ a₀}
    (hf : f = ![.inl a, .inr (.inl p), .inr (.inr t)]) :
    (∀ x, .inl x = f j → x = a) ∧ (∀ p', .inr (.inl p') = f j → p' = p) ∧
      ∀ t', .inr (.inr t') = f j → t' = t := by
  subst hf
  revert j
  refine forall_three ?_ ?_ ?_ <;> refine ⟨fun x h ↦ ?_, fun x h ↦ ?_, fun x h ↦ ?_⟩ <;> cases h <;>
    rfl

lemma none_inv {a : ℝ²} {p p₂ : Ed β A₀ a₀} (j : Fin 3) {f : Fin 3 → Vert β A₀ a₀}
    (hf : f = ![.inl a, .inr (.inl p), .inr (.inl p₂)]) :
    (∀ x, .inl x = f j → x = a) ∧ (∀ p', .inr (.inl p') = f j → p' = p ∨ p' = p₂) ∧
      ∀ t', .inr (.inr t') = f j → False := by
  subst hf
  revert j
  refine forall_three ?_ ?_ ?_ <;> refine ⟨fun x h ↦ ?_, fun x h ↦ ?_, fun x h ↦ ?_⟩ <;> cases h
  exacts [rfl, .inl rfl, .inr rfl]

/-- Each vertex of a triangle, except the opposite one, is an endpoint of the edge. -/
lemma exists_half (p : Ed β A₀ a₀) (k : Fin 3) (hk : k ≠ p.2) : ∃ s, kE (p, s) = k := by
  rcases (kAB p).2.2.2 k hk with e | e
  · refine ⟨true, ?_⟩
    rw [kE, ite_eq_left rfl]
    exact e.symm
  · refine ⟨false, ?_⟩
    rw [kE, ite_eq_right Bool.false_ne_true]
    exact e.symm

/-- The endpoint determines the half of the edge. -/
lemma ep_injective {p : Ed β A₀ a₀} {s s' : Bool} (h : ep s p = ep s' p) : s = s' := by
  have h1 := (atEdge p).facts.1
  cases s <;> cases s'
  exacts [rfl, absurd h.symm h1, absurd h h1, rfl]

lemma opp_ne (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) (p : Ed β A₀ a₀) : p ≠ opp p :=
  fun h ↦ (opp_spec hA ha ha' hβ p).1 (congrArg (fun p ↦ p.1) h)

section

variable (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)

include hA ha ha' hβ

/-- The side and the endpoint determine the index. -/
lemma eq_of_sd {p p' : Ed β A₀ a₀} {σ σ' : Bool} (h : sd σ p = sd σ' p') :
    σ = σ' ∧ (∀ s s', ep s p = ep s' p' → s = s') ∧ ∀ τ, sd τ p = sd τ p' := by
  refine ⟨?_, fun s s' h1 ↦ ?_, fun τ ↦ ?_⟩
  · rw [← side_sd hA ha ha' hβ σ p, h, side_sd hA ha ha' hβ]
  · rw [← ep_sd hA ha ha' hβ s' σ' p', ← h, ep_sd hA ha ha' hβ] at h1
    exact ep_injective h1
  · rw [← sd_sd hA ha ha' hβ τ σ p, h, sd_sd hA ha ha' hβ]

variable (Y : Coord β A₀ a₀)

/-- The points determine the vertices. -/
lemma Coord.vid_eq {q q' : Fc β A₀ a₀} {i j : Fin 3} (h : Y.S q i = Y.S q' j) :
    vid q i = vid q' j := Y.compat hA ha ha' hβ _ _ _ q q' i j h

/-- Different affine triangles have different vertices. -/
lemma Coord.ext_S {q q' : Fc β A₀ a₀} (h : ∀ i, Y.S q i ∈ range (Y.S q')) : q = q' := by
  choose j hj using h
  have hv := fun i ↦ Y.vid_eq hA ha ha' hβ (hj i).symm
  clear hj
  obtain ⟨p, _ | s⟩ := q <;> obtain ⟨p', _ | s'⟩ := q'
  · -- two nodes
    have h0 := (none_inv _ (vid_none p')).1 _ (hv 0)
    obtain ⟨σ', h⟩ : ∃ σ', sd true p = sd σ' p' := by
      rcases (none_inv _ (vid_none p')).2.1 _ (hv 1) with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    obtain ⟨-, e1, e2⟩ := eq_of_sd hA ha ha' hβ h
    have e3 := e2 (side p)
    rw [sd_side, e1 _ _ h0, sd_side] at e3
    rw [e3]
  · have e1 := (some_inv _ (vid_some p' s')).2.1 _ (hv 1)
    have e2 := (some_inv _ (vid_some p' s')).2.1 _ (hv 2)
    exact absurd (eq_of_sd hA ha ha' hβ (e1.trans e2.symm)).1 (by decide)
  · exact ((none_inv _ (vid_none p')).2.2 _ ((congrFun (vid_some p s) 2).symm.trans (hv 2))).elim
  · have e1 := (some_inv _ (vid_some p' s')).2.1 _ ((congrFun (vid_some p s) 1).symm.trans (hv 1))
    have e2 := (some_inv _ (vid_some p' s')).1 _ ((congrFun (vid_some p s) 0).symm.trans (hv 0))
    subst e1
    rw [ep_injective e2]

/-- **The creases.** Two different affine triangles with two common vertices form a crease. -/
theorem Coord.crease {q q' : Fc β A₀ a₀} (hne : q ≠ q') {i j i' j' : Fin 3} (hij : i ≠ j)
    (h1 : Y.S q i = Y.S q' i') (h2 : Y.S q j = Y.S q' j') : Crease q q' := by
  have v1 := Y.vid_eq hA ha ha' hβ h1
  have v2 := Y.vid_eq hA ha ha' hβ h2
  clear h1 h2
  have hc : ∃ i₁ i₂ : Fin 3, vid q 0 = vid q' i₁ ∧ vid q 1 = vid q' i₂ ∨
      vid q 0 = vid q' i₁ ∧ vid q 2 = vid q' i₂ ∨ vid q 1 = vid q' i₁ ∧ vid q 2 = vid q' i₂ := by
    rcases (by decide : ∀ i j : Fin 3, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨
      (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) i j hij with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨_, _, .inl ⟨v1, v2⟩⟩, ⟨_, _, .inl ⟨v2, v1⟩⟩, ⟨_, _, .inr (.inl ⟨v1, v2⟩)⟩,
      ⟨_, _, .inr (.inl ⟨v2, v1⟩)⟩, ⟨_, _, .inr (.inr ⟨v1, v2⟩)⟩, ⟨_, _, .inr (.inr ⟨v2, v1⟩)⟩]
  clear v1 v2 hij
  obtain ⟨i₁, i₂, hc⟩ := hc
  obtain ⟨p, _ | s⟩ := q <;> obtain ⟨p', _ | s'⟩ := q'
  · -- a common node
    have hn : ∃ σ σ', sd σ p = sd σ' p' := by
      have key : ∀ σ i, (.inr (.inl (sd σ p)) : Vert β A₀ a₀) = vid (p', none) i →
          ∃ σ σ', sd σ p = sd σ' p' := fun σ i h ↦ by
        rcases (none_inv _ (vid_none p')).2.1 _ h with h | h
        exacts [⟨_, _, h⟩, ⟨_, _, h⟩]
      rcases hc with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      exacts [key true _ h, key false _ h, key false _ h]
    obtain ⟨σ, σ', h⟩ := hn
    have e3 := (eq_of_sd hA ha ha' hβ h).2.2 (side p')
    rw [sd_side, sd] at e3
    split_ifs at e3
    · exact absurd (by rw [e3]) hne
    · rw [← e3]
      exact .node_node p
  · have hI := fun i ↦ some_inv i (vid_some p' s')
    have hn : (∃ σ, sd σ p = p') ∧ ep (side p) p = ep s' p' := by
      rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨⟨_, (hI _).2.1 _ h'⟩, (hI _).1 _ h⟩
      · exact ⟨⟨_, (hI _).2.1 _ h'⟩, (hI _).1 _ h⟩
      · exact absurd (eq_of_sd hA ha ha' hβ (((hI _).2.1 _ h).trans ((hI _).2.1 _ h').symm)).1
          (by decide)
    obtain ⟨⟨σ, h⟩, he⟩ := hn
    rw [← h, ep_sd hA ha ha' hβ] at he
    have e1 := ep_injective he
    have e2 : p = sd s' p' := by rw [← e1, ← h, sd_sd hA ha ha' hβ, sd_side]
    rw [e2]
    exact .endpoint_node p' s'
  · rw [vid_some] at hc
    have hI := fun i ↦ none_inv i (vid_none p')
    have hn : (∃ σ, p = sd σ p') ∧ ep s p = ep (side p') p' := by
      rcases hc with ⟨h, h'⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · refine ⟨?_, (hI _).1 _ h⟩
        rcases (hI _).2.1 _ h' with h | h
        exacts [⟨_, h⟩, ⟨_, h⟩]
      · exact ((hI _).2.2 _ h).elim
      · exact ((hI _).2.2 _ h).elim
    obtain ⟨⟨σ, h⟩, he⟩ := hn
    rw [h, ep_sd hA ha ha' hβ] at he
    have e1 := ep_injective he
    have e2 : p' = sd s p := by rw [e1, h, sd_sd hA ha ha' hβ, sd_side]
    rw [e2]
    exact .node_endpoint p s
  · rw [vid_some p] at hc
    have hI := fun i ↦ some_inv i (vid_some p' s')
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · have e1 := (hI _).2.1 _ h'
      have e2 := (hI _).1 _ h
      subst e1
      exact absurd (by rw [ep_injective e2]) hne
    · have e1 := (hI _).2.2 _ h'
      have e2 := (hI _).1 _ h
      obtain ⟨t, l⟩ := p
      obtain ⟨t', l'⟩ := p'
      change t = t' at e1
      subst e1
      refine .endpoint_center t l l' s s' (fun hl ↦ ?_) ?_
      · subst hl
        exact hne (by rw [ep_injective e2])
      · exact injective_of_orient (orient_T t)
          ((qu_zero ((t, l), s)).symm.trans (e2.trans (qu_zero ((t, l'), s'))))
    · have e1 := (hI _).2.1 _ h
      subst e1
      have hs : s' = !s := by
        cases s <;> cases s'
        exacts [absurd rfl hne, rfl, rfl, absurd rfl hne]
      subst hs
      exact .node_center p s

/-- The third vertex of a neighbor is a different one. -/
lemma Coord.third {q q' : Fc β A₀ a₀} (hne : q ≠ q') {l m : Fin 3}
    (h : SameEdge (Y.S q) (Y.S q') l m) : Y.S q l ∉ range (Y.S q') := by
  rintro ⟨j, hj⟩
  refine hne (Y.ext_S hA ha ha' hβ fun i ↦ ?_)
  rcases (by decide : ∀ l i : Fin 3, i = l ∨ i = l + 1 ∨ i = l + 2) l i with e | e | e <;> rw [e]
  · exact ⟨j, hj⟩
  · rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [⟨_, h1.symm⟩, ⟨_, h1.symm⟩]
  · rcases h with ⟨-, h1⟩ | ⟨-, h1⟩
    exacts [⟨_, h1.symm⟩, ⟨_, h1.symm⟩]

/-- Different affine triangles have no common interior point. -/
lemma Coord.no_common {q q' : Fc β A₀ a₀} (hne : q ≠ q') {z : ℝ²}
    (h1 : ∀ l, 0 < lam (Y.S q) l z) (h2 : z ∈ tri (Y.S q')) : False := by
  have hex : ∃ l, Y.S q l ∉ range (Y.S q') := by
    by_contra! hall
    exact hne (Y.ext_S hA ha ha' hβ hall)
  obtain ⟨l, hl⟩ := hex
  have ho := Y.orient_S hA ha ha' hβ q
  have hz : z ∈ tri (Y.S q) := (mem_tri_iff ho).2 fun l ↦ (h1 l).le
  exact (h1 l).ne' (lam_eq_zero ho hl (Y.conform_S hA ha ha' hβ q q' ⟨hz, h2⟩))

omit hA ha ha' hβ in
lemma sameEdge_three {P Q : Fin 3 → ℝ²} : (P 1 = Q 1 ∧ P 2 = Q 2 → SameEdge P Q 0 0) ∧
    (P 2 = Q 2 ∧ P 0 = Q 0 → SameEdge P Q 1 1) ∧ (P 0 = Q 0 ∧ P 1 = Q 1 → SameEdge P Q 2 2) ∧
    (P 2 = Q 1 ∧ P 0 = Q 0 → SameEdge P Q 1 2) ∧ (P 0 = Q 0 ∧ P 1 = Q 2 → SameEdge P Q 2 1) :=
  ⟨.inl, .inl, .inl, .inr, .inr⟩

omit hA ha ha' hβ in
/-- The vertices, one by one. -/
lemma Coord.S_three (p : Ed β A₀ a₀) : (∀ s, Y.S (p, some s) 0 = ep s p ∧
    Y.S (p, some s) 1 = Y.nd p ∧ Y.S (p, some s) 2 = cc (T β A₀ a₀ p.1)) ∧
    Y.S (p, none) 0 = ep (side p) p ∧ Y.S (p, none) 1 = Y.nd (sd true p) ∧
    Y.S (p, none) 2 = Y.nd (sd false p) := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [Y.S_some]
    exact ⟨rfl, rfl, rfl⟩
  · rw [Y.S_none]
    exact ⟨rfl, rfl, rfl⟩

/-- The neighbors of the triangles with two nodes. -/
lemma Coord.neighbor_none (p : Ed β A₀ a₀) (l : Fin 3) :
    ∃ q' m, (p, none) ≠ q' ∧ SameEdge (Y.S (p, none)) (Y.S q') l m := by
  obtain ⟨-, a0, a1, a2⟩ := Y.S_three p
  obtain ⟨-, -, b1, b2⟩ := Y.S_three (opp p)
  have c := fun σ ↦ (Y.S_three (sd σ p)).1 (side p)
  simp only [ep_sd hA ha ha' hβ] at c
  rw [sd_opp hA ha ha' hβ] at b1 b2
  have hne : ∀ σ, ((p, none) : Fc β A₀ a₀) ≠ (sd σ p, some (side p)) := fun σ e ↦
    Option.some_ne_none _ (congrArg Prod.snd e).symm
  have h0 := (sameEdge_three (P := Y.S (p, none)) (Q := Y.S (opp p, none))).1
    ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  have h1 := (sameEdge_three (P := Y.S (p, none)) (Q := Y.S (sd false p, some (side p)))).2.2.2.1
    ⟨a2.trans (c false).2.1.symm, a0.trans (c false).1.symm⟩
  have h2 := (sameEdge_three (P := Y.S (p, none)) (Q := Y.S (sd true p, some (side p)))).2.2.1
    ⟨a0.trans (c true).1.symm, a1.trans (c true).2.1.symm⟩
  revert l
  refine forall_three ⟨_, _, fun e ↦ ?_, h0⟩ ⟨_, _, hne _, h1⟩ ⟨_, _, hne _, h2⟩
  exact opp_ne hA ha ha' hβ p (congrArg Prod.fst e)

/-- The neighbors of the triangles with a center. -/
lemma Coord.neighbor_some (p : Ed β A₀ a₀) (s : Bool) (l : Fin 3) :
    ∃ q' m, (p, some s) ≠ q' ∧ SameEdge (Y.S (p, some s)) (Y.S q') l m := by
  obtain ⟨a0, a1, a2⟩ := (Y.S_three p).1 s
  obtain ⟨-, b1, b2⟩ := (Y.S_three p).1 !s
  obtain ⟨-, c0, c1, c2⟩ := Y.S_three (sd s p)
  rw [side_sd hA ha ha' hβ, ep_sd hA ha ha' hβ] at c0
  rw [sd_sd hA ha ha' hβ] at c1 c2
  have hne : ((p, some s) : Fc β A₀ a₀) ≠ (sd s p, none) := fun e ↦
    Option.some_ne_none _ (congrArg Prod.snd e)
  have h0 := (sameEdge_three (P := Y.S (p, some s)) (Q := Y.S (p, some !s))).1
    ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  obtain ⟨m', hm1, hm2⟩ := (by decide : ∀ a b : Fin 3, ∃ c, c ≠ a ∧ c ≠ b) p.2 (kE (p, s))
  obtain ⟨p', hp'⟩ : ∃ p' : Ed β A₀ a₀, p' = (p.1, m') := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ := exists_half p' (kE (p, s)) (by rw [hp']; exact hm2.symm)
  have hp1 : p'.1 = p.1 := by rw [hp']
  have e3 : ep s' p' = ep s p := by
    refine (qu_zero (p', s')).trans (Eq.trans ?_ (qu_zero (p, s)).symm)
    rw [hs']
    exact congrArg (fun t ↦ T β A₀ a₀ t (kE (p, s))) hp1
  obtain ⟨d0, -, d2⟩ := (Y.S_three p').1 s'
  rw [e3] at d0
  rw [hp1] at d2
  have h1 := (sameEdge_three (P := Y.S (p, some s)) (Q := Y.S (p', some s'))).2.1
    ⟨a2.trans d2.symm, a0.trans d0.symm⟩
  have h2 : ∃ m, SameEdge (Y.S (p, some s)) (Y.S (sd s p, none)) 2 m := by
    have e := sd_side p
    cases h : side p <;> rw [h] at e
    · rw [e] at c2
      exact ⟨_, sameEdge_three.2.2.2.2 ⟨a0.trans c0.symm, a1.trans c2.symm⟩⟩
    · rw [e] at c1
      exact ⟨_, sameEdge_three.2.2.1 ⟨a0.trans c0.symm, a1.trans c1.symm⟩⟩
  obtain ⟨m, h2⟩ := h2
  revert l
  refine forall_three ⟨_, _, fun e ↦ ?_, h0⟩ ⟨_, _, fun e ↦ ?_, h1⟩ ⟨_, _, hne, h2⟩
  · have h3 := Option.some_injective _ (congrArg Prod.snd e)
    cases s <;> exact absurd h3 (by decide)
  · refine hm1 ?_
    have h3 : p = p' := congrArg Prod.fst e
    rw [h3, hp']

/-- **The neighbor.** Each side of an affine triangle is also a side of another one. -/
theorem Coord.neighbor (q : Fc β A₀ a₀) (l : Fin 3) :
    ∃ q' m, q ≠ q' ∧ SameEdge (Y.S q) (Y.S q') l m := by
  obtain ⟨p, _ | s⟩ := q
  exacts [Y.neighbor_none hA ha ha' hβ p l, Y.neighbor_some hA ha ha' hβ p s l]

/-- The neighbor is on the other side. -/
lemma Coord.neighbor_side {q q' : Fc β A₀ a₀} (hne : q ≠ q') {l m : Fin 3}
    (h : SameEdge (Y.S q) (Y.S q') l m) {z : ℝ²} (hz : ∀ m, 0 < lam (Y.S q') m z) :
    lam (Y.S q) l z < 0 := by
  have ho := Y.orient_S hA ha ha' hβ q
  have hv : lam (Y.S q) l (Y.S q' m) < 0 := by
    by_contra! hcon
    obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ := exists_common ho (Y.orient_S hA ha ha' hβ q') h (by
      rw [orient_cyc]
      rw [lam] at hcon
      have h3 := mul_nonneg hcon (sq_nonneg (orient (Y.S q 0) (Y.S q 1) (Y.S q 2)))
      have h4 :
          orient (Y.S q (l + 1)) (Y.S q (l + 2)) (Y.S q' m) / orient (Y.S q 0) (Y.S q 1) (Y.S q 2) *
          orient (Y.S q 0) (Y.S q 1) (Y.S q 2) ^ 2 = orient (Y.S q 0) (Y.S q 1) (Y.S q 2) *
          orient (Y.S q (l + 1)) (Y.S q (l + 2)) (Y.S q' m) := by
        field_simp
      rwa [h4] at h3)
    exact hw.ne' (lam_eq_zero ho (Y.third hA ha ha' hβ hne h)
      (Y.conform_S hA ha ha' hβ q q' ⟨hw1, hw2⟩))
  obtain ⟨s1, s2⟩ := sum_lam (Y.orient_S hA ha ha' hβ q') z
  have h3 := lam_comb (Y.S q) (Y.S q') s1 l
  rw [s2] at h3
  have v : lam (Y.S q) l (Y.S q (l + 1)) = 0 ∧ lam (Y.S q) l (Y.S q (l + 2)) = 0 := by
    rw [lam_vertex ho, lam_vertex ho, ite_eq_right (add_one_ne l), ite_eq_right (add_two_ne l)]
    exact ⟨rfl, rfl⟩
  have v' : lam (Y.S q) l (Y.S q' (m + 1)) = 0 ∧ lam (Y.S q) l (Y.S q' (m + 2)) = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
    exacts [v, v.symm]
  have h4 : lam (Y.S q) l z = lam (Y.S q') m z * lam (Y.S q) l (Y.S q' m) := by
    rw [h3]
    refine Finset.sum_eq_single m (fun k _ hk ↦ ?_) fun h ↦ absurd (Finset.mem_univ m) h
    rcases (by decide : ∀ l i : Fin 3, i = l ∨ i = l + 1 ∨ i = l + 2) m k with e | e | e
    · exact absurd e hk
    · rw [e, v'.1, mul_zero]
    · rw [e, v'.2, mul_zero]
  rw [h4]
  exact mul_neg_of_pos_of_neg (hz m) hv

end

end Dyadic

end Confinement
