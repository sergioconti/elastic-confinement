/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Build
import Confinement.Regions.EdgeData
import Confinement.Regions.Symm
import Confinement.Regions.RulingsMesh

/-!
# Existence of the choices

[CM], Section 7.2. If `δ + a₀` and `K₀ (1 - r²)` are small and `K₀` is large, depending only on the
constants, then the choices in the structure `Build` can be made (`exists_build`). With `Build.glue`
this gives the pair in the domain without the sites (`mesh_glue`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

/-- The first point is the smallest one in the lexicographic order. -/
def Low (a b c : ℝ²) : Prop :=
  (a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 < b 1) ∧ (a 0 < c 0 ∨ a 0 = c 0 ∧ a 1 < c 1)

/-- One of three different points is the smallest one. -/
lemma low_cases {a b c : ℝ²} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    (Low a b c ∧ ¬Low b c a ∧ ¬Low c a b) ∨ (¬Low a b c ∧ Low b c a ∧ ¬Low c a b) ∨
    (¬Low a b c ∧ ¬Low b c a ∧ Low c a b) := by
  have k : ∀ {a b : ℝ²},
      a ≠ b → ((a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 < b 1) ∧ ¬(b 0 < a 0 ∨ b 0 = a 0 ∧ b 1 < a 1)) ∨
      (¬(a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 < b 1) ∧ (b 0 < a 0 ∨ b 0 = a 0 ∧ b 1 < a 1)) :=
    fun {a b} h ↦ by
    have e : ¬(a 0 = b 0 ∧ a 1 = b 1) := fun ⟨e0, e1⟩ ↦ h (by
      ext i
      revert i
      exact Fin.forall_fin_two.2 ⟨e0, e1⟩)
    rcases lt_trichotomy (a 0) (b 0) with h0 | h0 | h0
    · exact .inl ⟨.inl h0, by rintro (h' | ⟨h', -⟩) <;> linarith⟩
    · rcases lt_trichotomy (a 1) (b 1) with h1 | h1 | h1
      · exact .inl ⟨.inr ⟨h0, h1⟩, by rintro (h' | ⟨-, h'⟩) <;> linarith⟩
      · exact absurd ⟨h0, h1⟩ e
      · exact .inr ⟨by rintro (h' | ⟨-, h'⟩) <;> linarith, .inr ⟨h0.symm, h1⟩⟩
    · exact .inr ⟨by rintro (h' | ⟨h', -⟩) <;> linarith, .inl h0⟩
  have t : ∀ {a b c : ℝ²}, (a 0 < b 0 ∨ a 0 = b 0 ∧ a 1 < b 1) → (b 0 < c 0 ∨
      b 0 = c 0 ∧ b 1 < c 1) → (a 0 < c 0 ∨ a 0 = c 0 ∧ a 1 < c 1) := fun {a b c} h h' ↦ by
    rcases h with h | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h1'⟩
    · exact .inl (h.trans h')
    · exact .inl (by linarith)
    · exact .inl (by linarith)
    · exact .inr ⟨h.trans h', h1.trans h1'⟩
  rcases k h1 with ⟨p1, q1⟩ | ⟨q1, p1⟩ <;> rcases k h2 with ⟨p2, q2⟩ | ⟨q2, p2⟩ <;>
    rcases k h3 with ⟨p3, q3⟩ | ⟨q3, p3⟩
  · exact .inl ⟨⟨p1, p2⟩, fun h ↦ q1 h.2, fun h ↦ q2 h.1⟩
  · exact .inl ⟨⟨p1, p2⟩, fun h ↦ q1 h.2, fun h ↦ q2 h.1⟩
  · exact absurd (t p1 p3) q2
  · exact .inr (.inr ⟨fun h ↦ q2 h.2, fun h ↦ q3 h.1, ⟨p2, p3⟩⟩)
  · exact .inr (.inl ⟨fun h ↦ q1 h.1, ⟨p3, p1⟩, fun h ↦ q3 h.2⟩)
  · exact absurd (t p2 p3) q1
  · exact .inr (.inl ⟨fun h ↦ q1 h.1, ⟨p3, p1⟩, fun h ↦ q3 h.2⟩)
  · exact .inr (.inr ⟨fun h ↦ q2 h.2, fun h ↦ q3 h.1, ⟨p2, p3⟩⟩)

/-- **One dart for each triangle**: the one with the smallest first site. So the choice is invariant
under translations. -/
lemma exists_rep : ∃ rep : Dart N x Y → Dart N x Y, (∀ h, Tri (rep h) h) ∧
    (∀ h h', Tri h h' → rep h = rep h') ∧ ∀ (v : ℝ²) (σ : Dart N x Y → Dart N x Y),
    (∀ h, σ h.nxt = (σ h).nxt) → (∀ h, (σ h).s₁ = h.s₁ + v) → ∀ h, rep (σ h) = σ (rep h) := by
  classical
  let p : Dart N x Y → Prop := fun h ↦ Low h.s₁ h.s₂ h.s₃
  let rep : Dart N x Y → Dart N x Y :=
    fun h ↦ if p h then h else if p h.nxt then h.nxt else h.nxt.nxt
  have e : ∀ h, (p h ∧ rep h = h) ∨ (p h.nxt ∧ rep h = h.nxt) ∨ (p h.nxt.nxt ∧ rep h = h.nxt.nxt) :=
    fun h ↦ by
    rcases low_cases h.tr.v.n₁₂ h.tr.v.n₁₃ h.tr.v.n₂₃ with ⟨a1, -, -⟩ | ⟨a1, a2, -⟩ | ⟨a1, a2, a3⟩
    · exact .inl ⟨a1, ite_eq_left a1⟩
    · exact .inr (.inl ⟨a2, (ite_eq_right a1).trans (ite_eq_left a2)⟩)
    · exact .inr (.inr ⟨a3, (ite_eq_right a1).trans (ite_eq_right a2)⟩)
  have u : ∀ h, rep h.nxt = rep h := fun h ↦ by
    have := low_cases h.tr.v.n₁₂ h.tr.v.n₁₃ h.tr.v.n₂₃
    change (p h ∧ ¬p h.nxt ∧ ¬p h.nxt.nxt) ∨ (¬p h ∧ p h.nxt ∧ ¬p h.nxt.nxt) ∨
      (¬p h ∧ ¬p h.nxt ∧ p h.nxt.nxt) at this
    rcases this with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · exact ((ite_eq_right a2).trans (ite_eq_right a3)).trans (ite_eq_left a1).symm
    · exact (ite_eq_left a2).trans ((ite_eq_right a1).trans (ite_eq_left a2)).symm
    · exact ((ite_eq_right a2).trans (ite_eq_left a3)).trans
        ((ite_eq_right a1).trans (ite_eq_right a2)).symm
  refine ⟨rep, fun h ↦ ?_, fun h h' H ↦ ?_, fun v σ h1 h2 h ↦ ?_⟩
  · rcases e h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [.inl rfl, .inr (.inr rfl), .inr (.inl rfl)]
  · rcases H with rfl | rfl | rfl
    exacts [rfl, (u h).symm, ((u h.nxt).trans (u h)).symm]
  · have q : ∀ h, p (σ h) ↔ p h := fun h ↦ by
      have a2 : (σ h).s₂ = h.s₂ + v := by
        have := h2 h.nxt
        rw [h1] at this
        exact this
      have a3 : (σ h).s₃ = h.s₃ + v := by
        have := h2 h.nxt.nxt
        rw [h1, h1] at this
        exact this
      change Low (σ h).s₁ (σ h).s₂ (σ h).s₃ ↔ Low h.s₁ h.s₂ h.s₃
      rw [h2, a2, a3]
      simp only [Low, PiLp.add_apply, add_lt_add_iff_right, add_left_inj]
    change (if p (σ h) then σ h else if p (σ h).nxt then (σ h).nxt else (σ h).nxt.nxt) =
      σ (if p h then h else if p h.nxt then h.nxt else h.nxt.nxt)
    rw [← h1, ← h1]
    simp only [q]
    split_ifs <;> rfl

section

variable {M : MeshOK κ K N x Y} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {r : ℝ} {P : Dart N x Y → ℝ²}
  {m s : Dart N x Y → ℝ} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ} {k : Cst}
  {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}

/-- **The choices are invariant** under a translation. -/
structure Build.Inv (X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj)
    (v : ℝ²) (σ : Equiv.Perm (Dart N x Y)) : Prop where
  Q : ∀ h, X.Q (σ h) = X.Q h + v
  t : ∀ h, X.t (σ h) = X.t h
  n : ∀ h, X.n (σ h) = X.n h
  gs : ∀ h, X.gs (σ h) = X.gs h
  vs : ∀ h, X.vs (σ h) = X.vs h
  T : ∀ h, X.T (σ h) = X.T h
  Φ : ∀ h, X.Φ (σ h) = X.Φ h
  gt : ∀ h, X.gt (σ h) = X.gt h
  vt : ∀ h, X.vt (σ h) = X.vt h
  Rt : ∀ h, X.Rt (σ h) = X.Rt h
  rep : ∀ h, X.rep (σ h) = σ (X.rep h)
  Λ : ∀ h, X.Λ (σ h) = X.Λ h
  H : ∀ h, X.H (σ h) = X.H h
  U : ∀ h, X.U (σ h) = X.U h
  z : ∀ h, X.z (σ h) = X.z h
  Gf : ∀ h, X.Gf (σ h) = X.Gf h
  Vf : ∀ h, X.Vf (σ h) = X.Vf h

/-- The choices, from the statements for each edge and each junction. They are invariant under all
translations of the mesh and of the data. -/
theorem build_of {b : Dart N x Y → Bool} (hb : ∀ h, b (h.op M) = !b h)
    (HL : ∃ (ε : ℝ) (Q t : Dart N x Y → ℝ²) (L : Dart N x Y → ℝ), Lines M ε Q t
    (ra M F V g r m s b) (rb M F V g r m s b) L ∧ Small κ K ε ∧ (∀ h, la Q (ra M F V g r m s b) h =
    ga M F V g r m s K₀ b h) ∧ (∀ h, lb Q (rb M F V g r m s b) h = gb M F V g r m s K₀ b h) ∧
    ∀ v w σ, Sym M F V g A P m s b v w σ → ∀ h, Q (σ h) = Q h + v ∧ t (σ h) = t h)
    (Ht : ∀ e : Dart N x Y, ∃ n : ℕ, n ≤ N₀ ∧ Teeth d₀ d₁ e n)
    (HE : ∀ (e : Dart N x Y) (n : ℕ), n ≤ N₀ →
    ∃ (gs : ℝ → ℝ² → ℝ) (vs : ℝ → ℝ² → ℝ²) (T : Th k) (Φ : ℝ² ≃ₜ ℝ²) (gt : ℝ² → ℝ) (vt : ℝ² → ℝ²)
    (Rt : Region), EdgeData M F V g r m s K₀ ζ Yk θ δ' (Cs n) (C₁ n) (Cδ' n) e n gs vs T Φ gt vt Rt)
    (HJ : ∀ (h₀ : Dart N x Y) (n : Dart N x Y → ℕ) (gs : Dart N x Y → ℝ² → ℝ)
    (vs : Dart N x Y → ℝ² → ℝ²), (∀ h, n h ≤ N₀ ∧ Teeth d₀ d₁ (ed M b h) (n h)) →
    (∀ h, HasSided M F V g r m s K₀ ζ (n h) Yk (Cs (n h)) (ed M b h) (sg b h) (gs h) (vs h)) →
    ∃ (Λ H U : ℝ) (z : Fin 3 → Jn.ZS) (Gf : ℝ² → ℝ) (Vf : ℝ² → ℝ²),
    JunOK M F V g A r P m s K₀ d₀ Yk Rk Rc G' W' Tj b n gs vs h₀ Λ H U z Gf Vf) :
    ∃ X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj,
    X.b = b ∧ ∀ v w σ, Sym M F V g A P m s b v w σ → X.Inv v σ := by
  obtain ⟨ε, Q, t, L, l1, l2, l3, l4, l5⟩ := HL
  have hO := orb_equiv M F V g A P m s b
  obtain ⟨n, hn, in1⟩ := choose_inv hO Ht fun e e' ⟨_, _, σ, S, h⟩ n hn ↦ ⟨hn.1, h ▸ S.teeth e hn.2⟩
  obtain ⟨E, HE, in2⟩ := choose_inv (β :=
      (ℝ → ℝ² → ℝ) × (ℝ → ℝ² → ℝ²) × Th k × (ℝ² ≃ₜ ℝ²) × (ℝ² → ℝ) × (ℝ² → ℝ²) × Region) hO
      (Q := fun e y ↦ EdgeData M F V g r m s K₀ ζ Yk θ δ' (Cs (n e)) (C₁ (n e)) (Cδ' (n e)) e (n e)
      y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2) (fun e ↦ by
      obtain ⟨gs, vs, T, Φ, gt, vt, Rt, h⟩ := HE e (n e) (hn e).1
      exact ⟨(gs, vs, T, Φ, gt, vt, Rt), h⟩) (fun e e' he y hy ↦ by
      have h1 := in1 e e' he
      obtain ⟨_, _, σ, S, rfl⟩ := he
      rw [← h1]
      exact S.edgeData e r hy)
  obtain ⟨gs, hgs⟩ : ∃ gs : Dart N x Y → ℝ → ℝ² → ℝ, gs = fun e ↦ (E e).1 := ⟨_, rfl⟩
  obtain ⟨vs, hvs⟩ : ∃ vs : Dart N x Y → ℝ → ℝ² → ℝ², vs = fun e ↦ (E e).2.1 := ⟨_, rfl⟩
  let T := fun e ↦ (E e).2.2.1
  let Φ := fun e ↦ (E e).2.2.2.1
  let gt := fun e ↦ (E e).2.2.2.2.1
  let vt := fun e ↦ (E e).2.2.2.2.2.1
  let Rt := fun e ↦ (E e).2.2.2.2.2.2
  replace HE : ∀ e, EdgeData M F V g r m s K₀ ζ Yk θ δ' (Cs (n e)) (C₁ (n e)) (Cδ' (n e)) e (n e)
      (gs e) (vs e) (T e) (Φ e) (gt e) (vt e) (Rt e) := fun e ↦ by
    rw [hgs, hvs]
    exact HE e
  have ig : ∀ e e', Orb M F V g A P m s b e e' → gs e = gs e' ∧ vs e = vs e' := fun e e' he ↦ by
    rw [hgs, hvs]
    simp only [in2 e e' he, and_self]
  have hν : ∀ h : Dart N x Y, sg b h = 1 ∨ sg b h = -1 := fun h ↦ by
    rw [sg]
    cases b h
    exacts [.inr rfl, .inl rfl]
  have eo := fun h ↦ ed_op (M := M) hb h
  have H1 : ∀ h, HasSided M F V g r m s K₀ ζ (n (ed M b h)) Yk (Cs (n (ed M b h)))
      (ed M b h) (sg b h) (gs (ed M b h) (sg b h)) (vs (ed M b h) (sg b h)) :=
    fun h ↦ (HE (ed M b h)).strip _ (hν h)
  have oe : ∀ {v w σ}, Sym M F V g A P m s b v w σ → ∀ h, Orb M F V g A P m s b (ed M b h)
      (ed M b (σ h)) := fun {v w σ} S h ↦ ⟨v, w, σ, S, (S.ed h).symm⟩
  have j1 : ∀ {v w σ}, Sym M F V g A P m s b v w σ → ∀ h, n (ed M b (σ h)) = n (ed M b h) :=
    fun S h ↦ (in1 _ _ (oe S h)).symm
  have j2 : ∀ {v w σ}, Sym M F V g A P m s b v w σ → ∀ h, gs (ed M b (σ h)) (sg b (σ h)) =
      gs (ed M b h) (sg b h) := fun S h ↦ by rw [← (ig _ _ (oe S h)).1, S.sg]
  have j3 : ∀ {v w σ}, Sym M F V g A P m s b v w σ → ∀ h, vs (ed M b (σ h)) (sg b (σ h)) =
      vs (ed M b h) (sg b h) := fun S h ↦ by rw [← (ig _ _ (oe S h)).2, S.sg]
  obtain ⟨J, HJ, in3⟩ := choose_inv (β := ℝ × ℝ × ℝ × (Fin 3 → Jn.ZS) × (ℝ² → ℝ) × (ℝ² → ℝ²)) hO
      (Q := fun h₀ y ↦ JunOK M F V g A r P m s K₀ d₀ Yk Rk Rc G' W' Tj b (fun h ↦ n (ed M b h))
      (fun h ↦ gs (ed M b h) (sg b h)) (fun h ↦ vs (ed M b h) (sg b h)) h₀ y.1 y.2.1 y.2.2.1
      y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2) (fun h₀ ↦ by
      obtain ⟨Λ, H, U, z, Gf, Vf, h⟩ :=
        HJ h₀ (fun h ↦ n (ed M b h)) (fun h ↦ gs (ed M b h) (sg b h))
          (fun h ↦ vs (ed M b h) (sg b h)) (fun h ↦ hn (ed M b h)) H1
      exact ⟨(Λ, H, U, z, Gf, Vf), h⟩) (fun h₀ h₁ he y hy ↦ by
      obtain ⟨_, _, σ, S, rfl⟩ := he
      exact S.junOK h₀ r (j1 S) (j2 S) (j3 S) hy)
  obtain ⟨rep, p1, p2, p3⟩ := exists_rep (N := N) (x := x) (Y := Y)
  exact ⟨{ b := b, b_op := hb, ε := ε, Q := Q, t := t, L := L
           lines := l1, small := l2, la_eq := l3, lb_eq := l4
           n := fun h ↦ n (ed M b h)
           n_op := fun h ↦ by rw [eo]
           teeth := fun h ↦ hn (ed M b h)
           gs := fun h ↦ gs (ed M b h) (sg b h)
           vs := fun h ↦ vs (ed M b h) (sg b h)
           strip := H1
           strip_op := fun h hq ↦ by
             have h1 : ((ed M b h).op M).q = (ed M b h).q := by
               rw [ed]
               cases b h
               · change ((h.op M).op M).q = (h.op M).q
                 rw [op_op, hq]
               · exact hq
             obtain ⟨a1, a2⟩ := (HE (ed M b h)).art h1
             have a3 : ∀ h', gs (ed M b h) (sg b h') = gs (ed M b h) 1 ∧
                 vs (ed M b h) (sg b h') = vs (ed M b h) 1 := fun h' ↦ by
               rcases hν h' with e | e <;> rw [e]
               exacts [⟨rfl, rfl⟩, ⟨a1, a2⟩]
             rw [eo, (a3 _).1, (a3 _).2, (a3 h).1, (a3 h).2]
             exact ⟨rfl, rfl⟩
           T := T, Φ := Φ, gt := gt, vt := vt, Rt := Rt
           par := fun h hq ↦ (HE (ed M b h)).par (ed_gen h hq)
           ret := fun h hq ↦ (HE (ed M b h)).ret (ed_gen h hq)
           strand := fun h hq ↦ (HE (ed M b h)).strand (ed_gen h hq) _ (hν h)
           width := fun h hq ↦ (HE (ed M b h)).width (ed_gen h hq)
           rep := rep, rep_tri := p1, rep_eq := p2
           Λ := fun h ↦ (J h).1, H := fun h ↦ (J h).2.1, U := fun h ↦ (J h).2.2.1,
           z := fun h ↦ (J h).2.2.2.1, Gf := fun h ↦ (J h).2.2.2.2.1, Vf := fun h ↦ (J h).2.2.2.2.2
           jun := fun h ↦ HJ (rep h) }, rfl, fun v w σ S ↦ by
             have i2 : ∀ h, E (σ h) = E h := fun h ↦ (in2 _ _ ⟨v, w, σ, S, rfl⟩).symm
             have i3 : ∀ h, J (σ h) = J h := fun h ↦ (in3 _ _ ⟨v, w, σ, S, rfl⟩).symm
             exact
               { Q := fun h ↦ (l5 v w σ S h).1
                 t := fun h ↦ (l5 v w σ S h).2
                 n := j1 S
                 gs := j2 S
                 vs := j3 S
                 T := fun h ↦ congrArg (fun y ↦ y.2.2.1) (i2 h)
                 Φ := fun h ↦ congrArg (fun y ↦ y.2.2.2.1) (i2 h)
                 gt := fun h ↦ congrArg (fun y ↦ y.2.2.2.2.1) (i2 h)
                 vt := fun h ↦ congrArg (fun y ↦ y.2.2.2.2.2.1) (i2 h)
                 Rt := fun h ↦ congrArg (fun y ↦ y.2.2.2.2.2.2) (i2 h)
                 rep := p3 v σ S.nxt S.s₁
                 Λ := fun h ↦ congrArg (fun y ↦ y.1) (i3 h)
                 H := fun h ↦ congrArg (fun y ↦ y.2.1) (i3 h)
                 U := fun h ↦ congrArg (fun y ↦ y.2.2.1) (i3 h)
                 z := fun h ↦ congrArg (fun y ↦ y.2.2.2.1) (i3 h)
                 Gf := fun h ↦ congrArg (fun y ↦ y.2.2.2.2.1) (i3 h)
                 Vf := fun h ↦ congrArg (fun y ↦ y.2.2.2.2.2) (i3 h) }⟩

end

/-- The width of the strips is small. -/
lemma width_small {Tl : ℝ} (hTl : 0 < Tl) : ∃ Tw : ℝ, 1 ≤ Tw ∧ ∀ ε K₀ τ : ℝ,
    0 < τ → 1 ≤ K₀ → Tw * ε ≤ 1 → Tw * (6 * K₀ * τ) ≤ 1 → Tl * (ε + Unit.W K₀ τ) ≤ 1 := by
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (1 / (2 * Tl)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 := hη ▸ min_le_left _ _
  have η2 : Tl * η ≤ 1 / 2 := by
    have : η ≤ 1 / (2 * Tl) := hη ▸ min_le_right _ _
    calc Tl * η ≤ Tl * (1 / (2 * Tl)) := by gcongr
      _ = 1 / 2 := by field_simp
  have i0 : 0 < 1 / η ^ 6 := by positivity
  refine ⟨1 + 2 * Tl + 1 / η ^ 6, by linarith, fun ε K₀ τ hτ hK h1 h2 ↦ ?_⟩
  have hK0 : 0 < K₀ := by linarith
  have b0 : 0 ≤ 6 * K₀ * τ := by positivity
  have c1 : Unit.l K₀ τ ≤ η := by
    refine Unit.l_le hK0 hτ η0.le ?_
    have : 1 / η ^ 6 * (6 * K₀ * τ) ≤ 1 := le_trans (by gcongr; linarith) h2
    rwa [one_div_mul_eq_div, div_le_one (by positivity)] at this
  have l0 := Unit.l_pos hK0 hτ
  have c2 : Unit.W K₀ τ ≤ η := by
    rw [Unit.W, div_le_iff₀ hK0]
    calc Unit.l K₀ τ ^ 4 ≤ η ^ 4 := by gcongr
      _ ≤ η ^ 1 := pow_le_pow_of_le_one η0.le η1 (by norm_num)
      _ = η * 1 := by ring
      _ ≤ η * K₀ := by gcongr
  have c3 : Tl * Unit.W K₀ τ ≤ 1 / 2 := le_trans (by gcongr) η2
  have c4 : Tl * ε ≤ 1 / 2 := by
    rcases le_total 0 ε with h | h
    · have : 2 * Tl * ε ≤ 1 := le_trans (by gcongr; linarith) h1
      linarith
    · nlinarith
  linarith

/-- **[CM], Section 7.2: the choices exist.** The constants depend on `κ, K, B, C`; the smallness
also on `θ`, and the constants `Cδ'` of the tents also on `δ'`. -/
theorem exists_build {κ K B C : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 0 < C) :
    ∃ (k : Cst) (d₀ d₁ Yk : ℝ), 0 < d₀ ∧ 0 < d₁ ∧ d₁ ≤ 1 ∧ 2 * cQ κ K + 1 < Yk ∧
    ∃ (C₁ Cs : ℕ → ℝ) (Rk : ℝ) (ρ r' : ℕ → ℕ → ℝ) (G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ)
    (W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²) (Tj : ℝ≥0), (∀ n, 0 < C₁ n) ∧ (∀ n, 0 < Cs n) ∧
    Jt.Pieces ⌈K / d₀⌉₊ Rk ρ r' G' W' ∧ 1 ≤ Tj ∧ ∀ θ : ℝ, 0 < θ → ∃ T : ℝ, 1 ≤ T ∧ ∀ δ' : ℝ,
    0 < δ' → ∃ Cδ' : ℕ → ℝ, (∀ n, 0 < Cδ' n) ∧ ∀ (δ Cδ a₀ K₀ r : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (R : Region) (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (M : MeshOK κ K N x Y)
    (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ), Good δ Cδ a₀ F V R → ScalarOK B a₀ F R Y G g →
    (∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) → (∀ q d, ⟪A q d, d⟫ =
    ⟪g q, d⟫ ^ 2) → (∀ q q', Crease q q' → R.β (eA q.1) ≤ ‖g q - g q'‖) → 1 / 2 ≤ r → r < 1 →
    Junctions M F V G g r (C * (δ + a₀)) P m s → T * (δ + a₀) ≤ 1 → T ≤ K₀ → T * (6 * K₀ *
    (1 - r ^ 2)) ≤ 1 → Units M F V g r m s Yk ∧ ∀ b : Dart N x Y → Bool, (∀ h, b (h.op M) = !b h) →
    ∃ X : Build M F V g A r P m s K₀ (2 * (c₅ κ K B C * (δ + a₀))) d₀ d₁ Yk Rk (2 * K / d₀) θ δ'
    ⌈K / d₀⌉₊ C₁ Cδ' Cs k G' W' Tj, X.b = b ∧ ∀ v w σ, Sym M F V g A P m s b v w σ → X.Inv v σ := by
  obtain ⟨k, HE⟩ := mesh_edge hκ hK hB hC
  obtain ⟨d₀, d₁, Yk, h0, h1, h2, h3, hYk, hYm, HJ⟩ := mesh_junction hκ hK hB hC (2 * cQ κ K + 1)
  obtain ⟨C₁, Cs, hC₁, hCs, HE⟩ := HE Yk hYk
  obtain ⟨Rk, ρ, r', G', W', hPc, Tj, hTj, HJ⟩ := HJ Cs hCs
  obtain ⟨Tl, hTl, HL⟩ := mesh_lines κ K B C hκ hK hB hC
  refine ⟨k, d₀, d₁, Yk, h0, h1, h2, hYm, C₁, Cs, Rk, ρ, r', G', W', Tj, hC₁, hCs, hPc,
    hTj, fun θ hθ ↦ ?_⟩
  choose Te hTe HE using fun n ↦ HE n θ hθ
  obtain ⟨Tw, hTw, HW⟩ := width_small hTl
  have hTj' : (1 : ℝ) ≤ Tj := by exact_mod_cast hTj
  have p0 : ∀ n, 0 ≤ Te n := fun n ↦ by linarith [hTe n]
  have p1 : 0 ≤ ∑ n ∈ Finset.range (⌈K / d₀⌉₊ + 1), Te n := Finset.sum_nonneg fun n _ ↦ p0 n
  obtain ⟨T, hT⟩ : ∃ T, T = Tw + Tj + ∑ n ∈ Finset.range (⌈K / d₀⌉₊ + 1), Te n := ⟨_, rfl⟩
  have T1 : Tw ≤ T := by linarith
  have T2 : (Tj : ℝ) ≤ T := by linarith
  have T3 : ∀ n ≤ ⌈K / d₀⌉₊, Te n ≤ T := fun n hn ↦ by
    have :=
      Finset.single_le_sum (f := Te) (fun n _ ↦ p0 n) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    linarith
  clear hT
  refine ⟨T, by linarith, fun δ' hδ' ↦ ?_⟩
  choose Cδ' hCδ' HE using fun n ↦ HE n δ' hδ'
  refine ⟨Cδ', hCδ', ?_⟩
  intro δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hJ hr hr1 Ju hTε hTK hTτ
  obtain ⟨ε0, -⟩ := sum_pos hG S M
  have hr0 : 0 ≤ r := by linarith
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  have hK₁ : 1 ≤ K₀ := by linarith
  have b0 : 0 ≤ 6 * K₀ * (1 - r ^ 2) := by positivity
  have mon : ∀ t, t ≤ T → t * (δ + a₀) ≤ 1 ∧ t ≤ K₀ ∧ t * (6 * K₀ * (1 - r ^ 2)) ≤ 1 :=
    fun t ht ↦ ⟨(mul_le_mul_of_nonneg_right ht ε0.le).trans hTε, ht.trans hTK,
      (mul_le_mul_of_nonneg_right ht b0).trans hTτ⟩
  have hK₂ : 6 * K₀ * (1 - r ^ 2) ≤ 1 := by
    have := (mon 1 (by linarith)).2.2
    rwa [one_mul] at this
  have HE' := fun n (hn : n ≤ ⌈K / d₀⌉₊) ↦ HE n δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA
      hJ hr hr1 Ju (mon _ (T3 n hn)).1 (mon _ (T3 n hn)).2.1 (mon _ (T3 n hn)).2.2
  have hβ : ∀ e : Dart N x Y, 0 < R.β e.s₁ := fun e ↦ by
    have : e.s₁ ∈ ⋃ q, tri (Y.S q) := mem_iUnion.2 ⟨e.q, sites_subset (M.sited e.q) e.tr.v.c₁.1⟩
    rw [Y.iUnion_S M.hA M.ha M.ha' M.hβ] at this
    exact this
  refine ⟨⟨hβ, fun e ↦ ?_, fun e ↦ (HE' 0 (Nat.zero_le _) e).1.2.1,
    fun e ↦ (HE' 0 (Nat.zero_le _) e).1.2.2.1, fun e ↦ (HE' 0 (Nat.zero_le _) e).1.2.2.2.1,
    fun e ↦ (HE' 0 (Nat.zero_le _) e).1.2.2.2.2, hYm⟩, fun b hb ↦ ?_⟩
  · linarith [(HE' 0 (Nat.zero_le _) e).1.1]
  have HL := HL δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hr0 hr1 Ju hK₁ hK₂
      (HW _ _ _ hτ hK₁ (mon _ T1).1 (mon _ T1).2.2) b hb
  obtain ⟨ε, Q, t, L, l1, l2, l3, l4, l5, l6⟩ := HL
  refine build_of hb ⟨ε, Q, t, L, l1, l2, l3, l4, fun v w σ S h ↦ S.corner r l5 l6 h⟩
    (exists_teeth hG M S h0 h1 h2 h3) (fun e n hn ↦ (HE' n hn e).2) fun h₀ n gs vs hn hs ↦ ?_
  have hl := h₀.len_pos
  have hu : JUnits K₀ (1 - r ^ 2) (R.β h₀.s₁) (K * h₀.len) (Unit.W K₀ (1 - r ^ 2) * (K * h₀.len))
      (Unit.W K₀ (1 - r ^ 2) * Unit.l K₀ (1 - r ^ 2) * R.β h₀.s₁ * (K * h₀.len))
      (6 * (1 - r ^ 2) * R.β h₀.s₁ ^ 2 * (K * h₀.len)) :=
    ⟨hK₁, hτ, hK₂, hβ h₀, by positivity, rfl, rfl, rfl⟩
  obtain ⟨u1, u2, u3, -⟩ := hu.pos
  have hc0 : 0 < ch K d₀ h₀ := by
    have := (lu_spec hG M S h₀).1
    rw [ch]
    positivity
  obtain ⟨ϑ, -, j1, j2, j3, j4, j5, j6, Gf, Vf, j7⟩ :=
    HJ δ Cδ a₀ K₀ r _ _ _ F V R N x Y G Z g A M P m s hG S hZ hA hr0 hr1 Ju (mon _ T2).1
      (mon _ T2).2.2 h₀ hu (fun i ↦ b (tr3 h₀ i)) (fun i ↦ n (tr3 h₀ i)) (fun i ↦ hn (tr3 h₀ i))
      (fun i ↦ gs (tr3 h₀ i)) (fun i ↦ vs (tr3 h₀ i)) (fun i ↦ hs (tr3 h₀ i))
  exact ⟨_, _, _, _, Gf, Vf,
    { Λ_pos := mul_pos u1 hc0, H_pos := mul_pos u2 hc0, U_pos := mul_pos u3 hc0
      units := ⟨_, _, _, hu, rfl, rfl, rfl⟩
      strip := j1, pos := j2, num := j3, rad := j4, corners := j5
      shape := j6, filled := j7 }⟩

/-- The opening of the tents can be chosen depending on `κ` and `K`. -/
lemma exists_thin {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) : ∃ θ : ℝ, 0 < θ ∧ ThinOK κ K θ := by
  have hm : 0 < mG κ K := by rw [mG]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min (1 / 2) (min (mG κ K / (2 * K ^ 2)) (κ / (8 * K ^ 2))) := ⟨_, rfl⟩
  have t0 : 0 < θ := by rw [hθ]; positivity
  have t1 : θ ≤ 1 / 2 := hθ ▸ min_le_left _ _
  have t2 : θ ≤ mG κ K / (2 * K ^ 2) := hθ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have t3 : θ ≤ κ / (8 * K ^ 2) := hθ ▸ (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at t2 t3
  refine ⟨θ, t0, t0.le, t1, by linarith, ?_⟩
  calc 8 * K ^ 2 * θ ^ 2 = θ * (8 * K ^ 2) * θ := by ring
    _ ≤ κ * (1 / 2) := by gcongr
    _ < κ := by linarith

/-- **[CM], Section 7.2, "Coverage and traces", for the mesh.** If `δ + a₀` and `K₀ (1 - r²)` are
small and `K₀` is large, then the choices in the construction exist, and they define a pair
`(F₁, V₁)` in the domain without the sites: in each region it is the pair constructed there, `F₁` is
differentiable and `V₁` is continuous. -/
theorem mesh_glue {κ K B C : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 0 < C) :
    ∃ (k : Cst) (d₀ d₁ Yk Rk θ : ℝ) (C₁ Cs : ℕ → ℝ) (G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ)
    (W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²) (Tj : ℝ≥0) (T : ℝ), 0 < d₀ ∧ 1 ≤ T ∧
    ∀ δ' : ℝ, 0 < δ' → ∃ Cδ' : ℕ → ℝ, (∀ n, 0 < Cδ' n) ∧
    ∀ (δ Cδ a₀ K₀ r : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) (N : ℕ) (x : Key × ℕ → ℝ)
      (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ)
      (Z : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²) (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²)
      (M : MeshOK κ K N x Y) (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ),
      Good δ Cδ a₀ F V R → ScalarOK B a₀ F R Y G g →
      (∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) →
      (∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) →
      (∀ q q', Crease q q' → R.β (eA q.1) ≤ ‖g q - g q'‖) →
      1 / 2 ≤ r → r < 1 → Junctions M F V G g r (C * (δ + a₀)) P m s →
      T * (δ + a₀) ≤ 1 → T ≤ K₀ → T * (6 * K₀ * (1 - r ^ 2)) ≤ 1 →
      ∃ (X : Build M F V g A r P m s K₀ (2 * (c₅ κ K B C * (δ + a₀))) d₀ d₁ Yk Rk (2 * K / d₀) θ δ'
          ⌈K / d₀⌉₊ C₁ Cδ' Cs k G' W' Tj)
        (D₀ : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ) (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²),
        (∀ h, Build.JD Tj (X.Gf (X.rep h)) (X.dJ (X.rep h)) (D₀ (X.rep h))) ∧
        let St : PairFam (Dart N x Y) := ⟨sG K F V g r s, sV K F V g A r s⟩
        ∀ z ∈ Parts.dom N x Y,
        (∃ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i) ∧
        (∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i →
        F₁ z = Parts.fG St X.cF X.tF X.jF i z ∧ V₁ z = Parts.fV St X.cF X.tF X.jF i z ∧
        HasFDerivAt F₁ (Parts.fD St X.cF X.tF (X.jD D₀) i z) z) ∧ ContinuousAt V₁ z := by
  obtain ⟨θ, t0, hθ⟩ := exists_thin hκ hK
  obtain ⟨k, d₀, d₁, Yk, h0, -, -, -, C₁, Cs, Rk, ρ, r', G', W', Tj, -, -, -, hTj, H⟩ :=
    exists_build hκ hK hB hC
  obtain ⟨T, hT, H⟩ := H θ t0
  refine ⟨k, d₀, d₁, Yk, Rk, θ, C₁, Cs, G', W', Tj, T, h0, hT, fun δ' hδ' ↦ ?_⟩
  obtain ⟨Cδ', c0, H⟩ := H δ' hδ'
  refine ⟨Cδ', c0, ?_⟩
  intro δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hJ hr hr1 Ju h1 h2 h3
  obtain ⟨Un, H⟩ := H δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hJ hr hr1 Ju h1 h2 h3
  obtain ⟨b, hb, -⟩ := exists_orientation M
  obtain ⟨X, -⟩ := H b hb
  obtain ⟨D₀, d1, F₁, V₁, d2⟩ := X.glue S hZ hA Un Ju hTj hθ
  exact ⟨X, D₀, F₁, V₁, d1, d2⟩

end Dyadic.Dart

end Confinement
