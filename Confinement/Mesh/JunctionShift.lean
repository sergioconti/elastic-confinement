/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Junctions

/-!
# Translations of the darts

[CM], Section 4.5. If the data are periodic then a translation acts on the darts, and the equations
for the junctions are invariant.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

section

variable {N : ℕ} {P P' : Fin 3 → ℝ²} {t : Fin 3 → ℕ → ℝ} {v : ℝ²}

lemma sites_add (h : ∀ i, P' i = P i + v) (u : ℝ²) : u + v ∈ sites N P' t ↔ u ∈ sites N P t := by
  have e : ∀ j : SI N, st P' t j = st P t j + v := fun j ↦ by
    change sp P' t j.1 j.2 = sp P t j.1 j.2 + v
    rw [sp, sp, h, h, add_sub_add_right_eq_sub]
    abel
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, add_right_cancel ((e j).symm.trans hj)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, e j⟩

lemma closest_add (h : ∀ i, P' i = P i + v) {z s : ℝ²} (hs : Closest (sites N P t) z s) :
    Closest (sites N P' t) (z + v) (s + v) := by
  refine ⟨(sites_add h s).2 hs.1, fun u hu ↦ ?_⟩
  have e : u = (u - v) + v := (sub_add_cancel u v).symm
  rw [e] at hu ⊢
  rw [dist_add_right, dist_add_right]
  exact hs.2 _ ((sites_add h _).1 hu)

lemma Tr.add (hP : orient (P 0) (P 1) (P 2) ≠ 0)
    (hP' : orient (P' 0) (P' 1) (P' 2) ≠ 0) (h : ∀ i, P' i = P i + v)
    {z s₁ s₂ s₃ : ℝ²} (T : Tr N P t z s₁ s₂ s₃) : Tr N P' t (z + v) (s₁ + v) (s₂ + v) (s₃ + v) := by
  refine ⟨⟨?_, closest_add h T.v.c₁, closest_add h T.v.c₂,
    closest_add h T.v.c₃, fun e ↦ T.v.n₁₂ (add_right_cancel e),
    fun e ↦ T.v.n₁₃ (add_right_cancel e), fun e ↦ T.v.n₂₃ (add_right_cancel e)⟩, ?_⟩
  · rw [mem_tri_iff hP']
    intro l
    rw [lam_add h]
    exact (mem_tri_iff hP).1 T.v.mem l
  · rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    exact T.or

/-- A vector is determined by the products with two sides of a triangle. -/
lemma eq_of_sides (hP : orient (P 0) (P 1) (P 2) ≠ 0) {a b : ℝ²}
    (h1 : ⟪a, P 1 - P 0⟫ = ⟪b, P 1 - P 0⟫) (h2 : ⟪a, P 2 - P 0⟫ = ⟪b, P 2 - P 0⟫) : a = b := by
  rw [inner_two, inner_two] at h1 h2
  simp only [PiLp.sub_apply] at h1 h2
  rw [orient] at hP
  have e0 : a 0 = b 0 := by
    refine mul_right_cancel₀ hP ?_
    linear_combination (P 2 1 - P 0 1) * h1 - (P 1 1 - P 0 1) * h2
  have e1 : a 1 = b 1 := by
    refine mul_right_cancel₀ hP ?_
    linear_combination -(P 2 0 - P 0 0) * h1 + (P 1 0 - P 0 0) * h2
  ext i
  revert i
  exact Fin.forall_fin_two.2 ⟨e0, e1⟩

end

namespace Dyadic

/-- **A translation** of the triangulation and of the data. The functions `F`, `V`, `β`, `G` are
invariant, up to a constant for `V`, and `τ` is the action on the indices of the triangles. -/
structure Trans {R : Region} {a₀ : ℝ} (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ)
    (N : ℕ) (x : Key × ℕ → ℝ) (v b : ℝ²) (τ : Idx R.β R.A a₀ → Idx R.β R.A a₀) : Prop where
  F : ∀ z, F (z + v) = F z
  V : ∀ z, V (z + v) = V z + b
  β : ∀ z, R.β (z + v) = R.β z
  G : ∀ z, G (z + v) = G z
  shift : ∀ t, Shift v t (τ t)
  or : ∀ q, orient (Y.S q 0) (Y.S q 1) (Y.S q 2) ≠ 0
  S : ∀ t l s i, Y.S ((τ t, l), s) i = Y.S ((t, l), s) i + v
  rel : ∀ t l s, qt N x ((τ t, l), s) = qt N x ((t, l), s)

namespace Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {g : Fc R.β R.A a₀ → ℝ²} {v b : ℝ²}
  {τ τ' : Idx R.β R.A a₀ → Idx R.β R.A a₀}

/-- The translate of a dart. -/
def tl (T : Trans F V Y G N x v b τ) (h : Dart N x Y) : Dart N x Y :=
  ⟨((τ h.q.1.1, h.q.1.2), h.q.2), h.z + v, h.s₁ + v, h.s₂ + v, h.s₃ + v, by
    rw [T.rel]
    exact h.tr.add (T.or _) (T.or _) (T.S _ _ _)⟩

/-- The action on the darts. -/
def tlP (M : MeshOK κ K N x Y) (T : Trans F V Y G N x v b τ) (T' : Trans F V Y G N x (-v) (-b) τ') :
    Equiv.Perm (Dart N x Y) :=
  ⟨tl T, tl T', fun h ↦ unique M (add_neg_cancel_right h.s₁ v) (add_neg_cancel_right h.s₂ v),
    fun h ↦ unique M (neg_add_cancel_right h.s₁ v) (neg_add_cancel_right h.s₂ v)⟩

lemma len_tl (T : Trans F V Y G N x v b τ) (h : Dart N x Y) : (h.tl T).len = h.len := by
  obtain ⟨h1, h2, -⟩ := (T.shift h.q.1.1).ends h.q.1.2
  change edgeH (eA (τ h.q.1.1, h.q.1.2)) (eB (τ h.q.1.1, h.q.1.2)) = edgeH (eA h.q.1) (eB h.q.1)
  rw [h1, h2, edgeH_add]

lemma symm_tl (M : MeshOK κ K N x Y) (T : Trans F V Y G N x v b τ)
    (T' : Trans F V Y G N x (-v) (-b) τ') : (darts M).Symm (tlP M T T') where
  next _ := rfl
  opp h := by
    refine unique M ?_ ?_
    · change (h.op M).s₁ + v = ((h.tl T).op M).s₁
      rw [(h.op_spec M).1, ((h.tl T).op_spec M).1]
      rfl
    · change (h.op M).s₂ + v = ((h.tl T).op M).s₂
      rw [(h.op_spec M).2.1, ((h.tl T).op_spec M).2.1]
      rfl
  site h h' := add_left_inj v
  d h := add_sub_add_right_eq_sub _ _ _
  Y h := by
    change ⟪J (h.s₂ + v - (h.s₁ + v)), h.z + v - (h.s₁ + v)⟫ = ⟪J (h.s₂ - h.s₁), h.z - h.s₁⟫
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  L h := by
    change K * (h.tl T).len = K * h.len
    rw [len_tl]

/-- The gradient of `G` is invariant. -/
lemma g_tl (S : ScalarOK B a₀ F R Y G g) (T : Trans F V Y G N x v b τ)
    (h : Dart N x Y) : g (h.tl T).q = g h.q := by
  have hS := T.S h.q.1.1 h.q.1.2 h.q.2
  change ∀ i, Y.S (h.tl T).q i = Y.S h.q i + v at hS
  have key : ∀ i, ⟪g (h.tl T).q, Y.S h.q i - Y.S h.q 0⟫ = ⟪g h.q, Y.S h.q i - Y.S h.q 0⟫ :=
    fun i ↦ by
    have h1 := S.aff (h.tl T).q (Y.S (h.tl T).q i) (subset_convexHull ℝ _ (mem_range_self i))
    have h2 := S.aff h.q (Y.S h.q i) (subset_convexHull ℝ _ (mem_range_self i))
    rw [hS, hS, T.G, T.F, add_sub_add_right_eq_sub, h2] at h1
    exact (add_left_cancel h1).symm
  exact eq_of_sides (T.or h.q) (key 1) (key 2)

lemma sjet_add (T : Trans F V Y G N x v b τ) (t : ℝ) (z : ℝ²) :
    sjet F V R t (z + v) = ⟨z + v, (sjet F V R t z).p, (sjet F V R t z).f, (sjet F V R t z).v + b,
      (sjet F V R t z).w⟩ := by
  rw [sjet, sjet, grad_add T.F, T.F, T.V, T.β, crot_add T.F T.V]

/-- **The equations are invariant.** -/
lemma err_tl (S : ScalarOK B a₀ F R Y G g) (T : Trans F V Y G N x v b τ) (r : ℝ) (h : Dart N x Y) :
    (h.tl T).err K F V G g r = h.err K F V G g r := by
  have e1 : (h.tl T).vec = h.vec := add_sub_add_right_eq_sub _ _ _
  have e2 : (h.tl T).ht = h.ht := by
    rw [ht, ht, e1]
    change h.z + v - (h.s₁ + v) - _ = _
    rw [add_sub_add_right_eq_sub]
  have e3 : R.β (h.tl T).s₁ = R.β h.s₁ := T.β _
  have e4 : R.β (h.tl T).s₂ = R.β h.s₂ := T.β _
  have e5 : G (h.tl T).s₁ = G h.s₁ := T.G _
  have e6 := g_tl S T h
  have j1 := sjet_add T (cT K * a₀) h.s₁
  have j2 := sjet_add T (cT K * a₀) h.s₂
  change (h.tl T).jet K F V = _ at j1
  change (h.tl T).jet' K F V = _ at j2
  have x1 : (sjet F V R (cT K * a₀) h.s₂).x = h.s₂ := rfl
  have x2 : (sjet F V R (cT K * a₀) h.s₁).x = h.s₁ := rfl
  have dE' : SiteJet.dE ((h.tl T).jet K F V) ((h.tl T).jet' K F V) =
      SiteJet.dE (h.jet K F V) (h.jet' K F V) := by
    rw [j1, j2, jet, jet', SiteJet.dE, SiteJet.dE]
    dsimp only
    rw [add_sub_add_right_eq_sub, x1, x2]
  have dW' : SiteJet.dW ((h.tl T).jet K F V) ((h.tl T).jet' K F V) =
      SiteJet.dW (h.jet K F V) (h.jet' K F V) := by
    rw [j1, j2, jet, jet', SiteJet.dW, SiteJet.dW]
  have dU' : SiteJet.dU ((h.tl T).jet K F V) ((h.tl T).jet' K F V) =
      SiteJet.dU (h.jet K F V) (h.jet' K F V) := by
    rw [j1, j2, jet, jet', SiteJet.dU, SiteJet.dU]
    dsimp only
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, x1, x2]
  have dx :
      ((h.tl T).jet' K F V).x - ((h.tl T).jet K F V).x = (h.jet' K F V).x - (h.jet K F V).x := by
    rw [j1, j2]
    exact add_sub_add_right_eq_sub _ _ _
  have p1 : ((h.tl T).jet K F V).p = (h.jet K F V).p := by
    rw [j1]
    rfl
  have p2 : ((h.tl T).jet' K F V).p = (h.jet' K F V).p := by
    rw [j2]
    rfl
  have f1 : ((h.tl T).jet K F V).f = (h.jet K F V).f := by
    rw [j1]
    rfl
  rw [err, err, e1, e2, e3, e4, e5, e6, SiteJet.A₀, SiteJet.A₀, SiteJet.A₁, SiteJet.A₁, dE', dW',
    dU', dx, p1, p2, f1]

end Dart

end Dyadic

end Confinement
