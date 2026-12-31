/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Count
import Confinement.Mesh.Darts

/-!
# The darts of the second triangulation

[CM], Section 4.5. The triangles of the second triangulation, with a choice of the first vertex,
satisfy the conditions in `Darts`, with constants which do not depend on the triangulation. In
particular, the triangles at each site form one cycle.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

/-- A triangle of the second triangulation in the affine triangle `q`, with the vertices `s₁`, `s₂`,
`s₃` in positive order. As a dart it stands for the edge from `s₁` to `s₂`. -/
structure Dart (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord β A₀ a₀) where
  /-- the affine triangle -/
  q : Fc β A₀ a₀
  /-- the circumcenter -/
  z : ℝ²
  /-- the first site -/
  s₁ : ℝ²
  /-- the second site -/
  s₂ : ℝ²
  /-- the third site -/
  s₃ : ℝ²
  tr : Tr N (Y.S q) (qt N x q) z s₁ s₂ s₃

/-- The properties of the sites in `exists_second`, and the constants in the estimates. -/
structure MeshOK (κ K : ℝ) (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord β A₀ a₀) : Prop where
  hA : 0 < A₀
  ha : 0 < a₀
  ha' : a₀ < 1 / 2
  hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖
  κ_pos : 0 < κ
  one_le : 1 ≤ K
  sited : ∀ q, Sited (κ * edgeH (eA q.1) (eB q.1) ^ 2) N (Y.S q) (qt N x q)
  dual : ∀ q, ∀ s s', s ≠ s' → (Dual N (Y.S q) (qt N x q) s s').Nonempty → ∃ z₁ z₂,
    κ * edgeH (eA q.1) (eB q.1) ≤ dist z₁ z₂ ∧ Dual N (Y.S q) (qt N x q) s s' = segment ℝ z₁ z₂ ∧
    IsEnd N (Y.S q) (qt N x q) s s' z₁ ∧ IsEnd N (Y.S q) (qt N x q) s s' z₂
  common : ∀ q q' l m, SameEdge (Y.S q) (Y.S q') l m → ∀ i ≤ N, ∃ j ≤ N,
    (sp (Y.S q) (qt N x q) l i = sp (Y.S q') (qt N x q') m j ∧
      sp (Y.S q) (qt N x q) l (i + 1) = sp (Y.S q') (qt N x q') m (j + 1)) ∨
    (sp (Y.S q) (qt N x q) l i = sp (Y.S q') (qt N x q') m (j + 1) ∧
      sp (Y.S q) (qt N x q) l (i + 1) = sp (Y.S q') (qt N x q') m j)
  diam : ∀ q, ∀ z ∈ tri (Y.S q), ∀ w ∈ tri (Y.S q), dist z w ≤ K * edgeH (eA q.1) (eB q.1)
  compare : ∀ (p p' : Ed β A₀ a₀) (z : ℝ²), z ∈ tri (T β A₀ a₀ p.1) → z ∈ tri (T β A₀ a₀ p'.1) →
    edgeH (eA p') (eB p') ≤ K * edgeH (eA p) (eB p)

namespace Dart

variable {κ K : ℝ} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord β A₀ a₀}

lemma ext' {h h' : Dart N x Y} (h1 : h.q = h'.q) (h2 : h.z = h'.z) (h3 : h.s₁ = h'.s₁)
    (h4 : h.s₂ = h'.s₂) (h5 : h.s₃ = h'.s₃) : h = h' := by
  cases h
  cases h'
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

/-- The next dart in the triangle. -/
def nxt (h : Dart N x Y) : Dart N x Y := ⟨h.q, h.z, h.s₂, h.s₃, h.s₁, h.tr.rot⟩

lemma nxt_three (h : Dart N x Y) : h.nxt.nxt.nxt = h := rfl

section

variable (M : MeshOK κ K N x Y)

include M

lemma across (h : Dart N x Y) :
    ∃ h' : Dart N x Y, (h'.s₁ = h.s₂ ∧ h'.s₂ = h.s₁ ∧ ∃ e : ℝ, 0 < e ∧ h.z =
    h'.z + e • J (h.s₂ - h.s₁) ∧ κ * edgeH (eA h.q.1) (eB h.q.1) ≤ dist h.z h'.z) ∧ (h'.q = h.q ∨
    ∃ l m, (h.q ≠ h'.q ∧ SameEdge (Y.S h.q) (Y.S h'.q) l m) ∧
    ∃ i ≤ N, (h.s₁ = sp (Y.S h.q) (qt N x h.q) l i ∧ h.s₂ = sp (Y.S h.q) (qt N x h.q) l (i + 1)) ∨
    (h.s₁ = sp (Y.S h.q) (qt N x h.q) l (i + 1) ∧ h.s₂ = sp (Y.S h.q) (qt N x h.q) l i)) := by
  obtain ⟨q', z', s₄, h1, h2, h3⟩ :=
    exists_across M.hA M.ha M.ha' M.hβ Y M.sited M.κ_pos M.dual M.common h.tr
  exact ⟨⟨q', z', h.s₂, h.s₁, s₄, h1⟩, ⟨rfl, rfl, h2⟩, h3⟩

/-- Darts with overlapping sectors coincide. -/
lemma overlap {h h' : Dart N x Y} (hs : h.s₁ = h'.s₁)
    {ξ : ℝ²} (h1 : ξ ∈ ocone (h.s₂ - h.s₁) (h.s₃ - h.s₁))
    (h2 : ξ ∈ ocone (h'.s₂ - h'.s₁) (h'.s₃ - h'.s₁)) : h = h' := by
  have T' := h'.tr
  rw [← hs] at T' h2
  obtain ⟨a1, a2, a3, a4⟩ := Dyadic.overlap M.hA M.ha M.ha' M.hβ Y M.sited h.tr T' h1 h2
  exact ext' a1 a2 hs a3 a4

/-- **The edge determines the dart.** -/
lemma unique {h h' : Dart N x Y} (h1 : h.s₁ = h'.s₁) (h2 : h.s₂ = h'.s₂) : h = h' := by
  obtain ⟨a, ha⟩ : ∃ a, a = h.s₂ - h.s₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = h.s₃ - h.s₁ := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = h'.s₃ - h'.s₁ := ⟨_, rfl⟩
  have ha' : a = h'.s₂ - h'.s₁ := by rw [ha, h1, h2]
  have p1 : 0 < cr a b := by
    rw [ha, hb]
    exact h.tr.or
  have p2 : 0 < cr a b' := by
    rw [ha', hb']
    exact h'.tr.or
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + |cr b b'| / cr a b + |cr b b'| / cr a b' := ⟨_, rfl⟩
  have q1 : 0 ≤ |cr b b'| / cr a b := by positivity
  have q2 : 0 ≤ |cr b b'| / cr a b' := by positivity
  have r1 : |cr b b'| < m * cr a b := by
    rw [← div_lt_iff₀ p1]
    linarith
  have r2 : |cr b b'| < m * cr a b' := by
    rw [← div_lt_iff₀ p2]
    linarith
  have hx : 0 < cr a (m • a + b + b') := by
    rw [cr_add, cr_add, cr_smul, cr_self]
    linarith
  have s1 := abs_lt.1 r1
  have s2 := abs_lt.1 r2
  refine overlap M h1 (ξ := m • a + b + b') ?_ ?_
  · rw [← ha, ← hb]
    refine ⟨hx, ?_⟩
    rw [cr_add_left, cr_add_left, cr_smul_left, cr_self, cr_swap b' b]
    linarith [s1.2]
  · rw [← ha', ← hb']
    refine ⟨hx, ?_⟩
    rw [cr_add_left, cr_add_left, cr_smul_left, cr_self]
    linarith [s2.1]

end

/-- The other dart at the same edge. -/
noncomputable def op (M : MeshOK κ K N x Y) (h : Dart N x Y) : Dart N x Y := (across M h).choose

section

variable (M : MeshOK κ K N x Y)

lemma op_spec (h : Dart N x Y) : (h.op M).s₁ = h.s₂ ∧ (h.op M).s₂ = h.s₁ ∧ ∃ e : ℝ, 0 < e ∧ h.z =
    (h.op M).z + e • J (h.s₂ - h.s₁) ∧ κ * edgeH (eA h.q.1) (eB h.q.1) ≤ dist h.z (h.op M).z :=
  (across M h).choose_spec.1

/-- **An edge is in the interior of an affine triangle, or on a common side of two.** -/
lemma op_side (h : Dart N x Y) : (h.op M).q = h.q ∨
    ∃ l m, (h.q ≠ (h.op M).q ∧ SameEdge (Y.S h.q) (Y.S (h.op M).q) l m) ∧
    ∃ i ≤ N, (h.s₁ = sp (Y.S h.q) (qt N x h.q) l i ∧ h.s₂ = sp (Y.S h.q) (qt N x h.q) l (i + 1)) ∨
    (h.s₁ = sp (Y.S h.q) (qt N x h.q) l (i + 1) ∧ h.s₂ = sp (Y.S h.q) (qt N x h.q) l i) :=
  (across M h).choose_spec.2

lemma op_op (h : Dart N x Y) : (h.op M).op M = h :=
  unique M (((h.op M).op_spec M).1.trans (h.op_spec M).2.1)
    (((h.op M).op_spec M).2.1.trans (h.op_spec M).1)

/-- `nxt` as a permutation. -/
def nxtP : Equiv.Perm (Dart N x Y) := ⟨nxt, fun h ↦ h.nxt.nxt, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `op` as a permutation. -/
noncomputable def opP : Equiv.Perm (Dart N x Y) := ⟨op M, op M, op_op M, op_op M⟩

/-- The length of the edge of the triangulation. -/
noncomputable def len (h : Dart N x Y) : ℝ := edgeH (eA h.q.1) (eB h.q.1)

lemma len_pos (h : Dart N x Y) : 0 < h.len := edgeH_e_pos h.q.1

lemma mem_T₁ (h : Dart N x Y) (M : MeshOK κ K N x Y) : h.s₁ ∈ tri (Y.S h.q) :=
  sites_subset (M.sited _) h.tr.v.c₁.1

/-- The lengths of the edges in two affine triangles with a common point are comparable. -/
lemma _root_.Confinement.Dyadic.MeshOK.compare' (M : MeshOK κ K N x Y) {q q' : Fc β A₀ a₀} {z : ℝ²}
    (h1 : z ∈ tri (Y.S q)) (h2 : z ∈ tri (Y.S q')) :
    edgeH (eA q'.1) (eB q'.1) ≤ K * edgeH (eA q.1) (eB q.1) := by
  obtain ⟨σ, -, h3⟩ := Y.near_T M.hA M.ha M.ha' M.hβ h1
  obtain ⟨σ', -, h4⟩ := Y.near_T M.hA M.ha M.ha' M.hβ h2
  have h5 := M.compare _ _ z h3 h4
  have e := fun σ p ↦ sd_ends M.hA M.ha M.ha' M.hβ σ p
  rwa [(e _ _).1, (e _ _).2, (e _ _).1, (e _ _).2] at h5

lemma len_le (M : MeshOK κ K N x Y) {h h' : Dart N x Y} {z : ℝ²}
    (h1 : z ∈ tri (Y.S h.q)) (h2 : z ∈ tri (Y.S h'.q)) : h'.len ≤ K * h.len := M.compare' h1 h2

/-! ### The number of darts at a site -/

/-- The number of darts at a site. -/
noncomputable def nD (N : ℕ) : ℕ := 12000 * 18 * (Nat.card (SI N) * Nat.card (SI N))

include M in lemma card_dart (s : ℝ²) :
    Finite {h : Dart N x Y // h.s₁ = s} ∧ Nat.card {h : Dart N x Y // h.s₁ = s} ≤ nD N := by
  obtain ⟨hf, hc⟩ := card_at M.hA M.ha M.ha' M.hβ s
  have h2 : ∀ h : Dart N x Y, ∃ j, st (Y.S h.q) (qt N x h.q) j = h.s₂ := fun h ↦ h.tr.v.c₂.1
  have h3 : ∀ h : Dart N x Y, ∃ j, st (Y.S h.q) (qt N x h.q) j = h.s₃ := fun h ↦ h.tr.v.c₃.1
  choose j₂ hj₂ using h2
  choose j₃ hj₃ using h3
  -- the affine triangle is next to the triangle with the index `(sd σ q.1).1`
  have h4 : ∀ h : {h : Dart N x Y // h.s₁ = s}, ∃ σ, s ∈ tri (T β A₀ a₀ (sd σ h.1.q.1).1) := by
    rintro ⟨h, hs⟩
    obtain ⟨σ, -, h5⟩ := Y.near_T M.hA M.ha M.ha' M.hβ (mem_T₁ h M)
    exact ⟨σ, hs ▸ h5⟩
  choose σ hσ using h4
  let f : {h : Dart N x Y // h.s₁ = s} → ({t : Idx β A₀ a₀ // s ∈ tri (T β A₀ a₀ t)} ×
      (Fin 3 × Bool × Option Bool)) × (SI N × SI N) := fun h ↦
    ((⟨(sd (σ h) h.1.q.1).1, hσ h⟩, ((sd (σ h) h.1.q.1).2, side h.1.q.1, h.1.q.2)),
      (j₂ h.1, j₃ h.1))
  have hinj : Function.Injective f := by
    rintro ⟨h, hs⟩ ⟨h', hs'⟩ e
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨⟨e1, e2, e3, e4⟩, e5, e6⟩ := e
    have e7 := (eq_of_sd M.hA M.ha M.ha' M.hβ (Prod.ext e1 e2)).2.2 (side h.q.1)
    rw [sd_side, e3, sd_side] at e7
    have hq : h.q = h'.q := Prod.ext e7 e4
    refine Subtype.ext (unique M (hs.trans hs'.symm) ?_)
    rw [← hj₂, ← hj₂, e5, hq]
  refine ⟨Finite.of_injective f hinj, (Nat.card_le_card_of_injective f hinj).trans ?_⟩
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod (SI N), nD]
  have e6 : Nat.card (Fin 3 × Bool × Option Bool) = 18 := by simp
  rw [e6]
  gcongr

/-! ### The cycle around a site -/

include M in
theorem orbit (h h' : Dart N x Y) (hs : h.s₁ = h'.s₁) :
    ∃ k : ℕ, ((nxtP.trans (nxtP.trans (opP M))) ^ k) h = h' := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Dart N x Y),
      ρ = (nxtP : Equiv.Perm (Dart N x Y)).trans (nxtP.trans (opP M)) := ⟨_, rfl⟩
  have e : ∀ h, ρ h = h.nxt.nxt.op M := fun h ↦ by
    rw [hρ]
    rfl
  have e1 : ∀ h, (ρ h).s₁ = h.s₁ := fun h ↦ by
    rw [e]
    exact (h.nxt.nxt.op_spec M).1
  have e2 : ∀ h, (ρ h).s₂ = h.s₃ := fun h ↦ by
    rw [e]
    exact (h.nxt.nxt.op_spec M).2.1
  have := (card_dart M h.s₁).1
  obtain ⟨k, hk⟩ :=
    one_orbit (D := {g : Dart N x Y // g.s₁ = h.s₁}) (ρ := ρ.subtypePerm fun g ↦ by rw [e1])
      (a := fun g ↦ g.1.s₂ - g.1.s₁) (b := fun g ↦ g.1.s₃ - g.1.s₁) (fun g ↦ g.1.tr.or) (fun g ↦ by
      change (ρ g.1).s₂ - (ρ g.1).s₁ = _
      rw [e1, e2])
    (fun g g' ξ h1 h2 ↦ Subtype.ext (overlap M (g.2.trans g'.2.symm) h1 h2)) ⟨h, rfl⟩ ⟨h', hs.symm⟩
  refine ⟨k, ?_⟩
  rw [← hρ]
  have hp : ∀ (k : ℕ) (g : {g : Dart N x Y // g.s₁ = h.s₁}), (((ρ.subtypePerm fun g ↦ by rw [e1]) ^
      k : Equiv.Perm {g : Dart N x Y // g.s₁ = h.s₁}) g).1 = (ρ ^ k) g.1 := by
    intro k g
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
      rfl
  have h3 := hp k ⟨h, rfl⟩
  rw [hk] at h3
  exact h3.symm

/-! ### The estimates -/

include M in
/-- The length of the edges is bounded from below. -/
lemma edge_ge (h : Dart N x Y) : κ * h.len ≤ K * ‖h.s₂ - h.s₁‖ := by
  have hl := h.len_pos
  have h1 := sites_sep (M.sited h.q) (M.diam h.q) h.tr.v.c₂.1 h.tr.v.c₁.1 h.tr.v.n₁₂.symm
  rw [dist_eq_norm] at h1
  refine le_of_mul_le_mul_right ?_ hl
  calc _ = κ * edgeH (eA h.q.1) (eB h.q.1) ^ 2 := by rw [len]; ring
    _ ≤ _ := h1
    _ = _ := by rw [len]; ring

include M in
lemma edge_le (h : Dart N x Y) : ‖h.s₂ - h.s₁‖ ≤ K * h.len := by
  rw [← dist_eq_norm]
  exact M.diam h.q _ (sites_subset (M.sited _) h.tr.v.c₂.1) _ (mem_T₁ h M)

include M in
lemma radius_le (h : Dart N x Y) : ‖h.z - h.s₁‖ ≤ K * h.len := by
  rw [← dist_eq_norm]
  exact M.diam h.q _ h.tr.v.mem _ (mem_T₁ h M)

include M in
/-- The area of the triangles is bounded from below. -/
lemma area_ge (h : Dart N x Y) :
    κ ^ 3 * h.len ^ 2 ≤ 2 * K ^ 4 * cr (h.s₂ - h.s₁) (h.s₃ - h.s₁) := by
  have hK : 0 < K := zero_lt_one.trans_le M.one_le
  have hκ := M.κ_pos
  have hl := h.len_pos
  have hc := h.tr.or
  have h1 := area_radius h.tr.v.gap_eq.1 h.tr.v.gap_eq.2
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm] at h1
  have a1 := h.edge_ge M
  have a2 : κ * h.len ≤ K * ‖h.s₃ - h.s₁‖ := by
    have := h.nxt.nxt.edge_ge M
    change κ * h.len ≤ K * ‖h.s₁ - h.s₃‖ at this
    rwa [norm_sub_rev] at this
  have a3 : κ * h.len ≤ K * ‖h.s₂ - h.s₃‖ := by
    have := h.nxt.edge_ge M
    change κ * h.len ≤ K * ‖h.s₃ - h.s₂‖ at this
    rwa [norm_sub_rev] at this
  have a4 := h.radius_le M
  have h2 : (κ * h.len) ^ 3 ≤ K ^ 3 * (‖h.s₂ - h.s₁‖ * ‖h.s₃ - h.s₁‖ * ‖h.s₂ - h.s₃‖) := by
    calc (κ * h.len) ^ 3 = (κ * h.len) * (κ * h.len) * (κ * h.len) := by ring
      _ ≤ (K * ‖h.s₂ - h.s₁‖) * (K * ‖h.s₃ - h.s₁‖) * (K * ‖h.s₂ - h.s₃‖) := by gcongr
      _ = _ := by ring
  have h3 : ‖h.s₂ - h.s₁‖ * ‖h.s₃ - h.s₁‖ * ‖h.s₂ - h.s₃‖ =
      2 * ‖h.z - h.s₁‖ * cr (h.s₂ - h.s₁) (h.s₃ - h.s₁) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    linear_combination -h1
  rw [h3] at h2
  refine le_of_mul_le_mul_right ?_ hl
  calc κ ^ 3 * h.len ^ 2 * h.len = (κ * h.len) ^ 3 := by ring
    _ ≤ K ^ 3 * (2 * ‖h.z - h.s₁‖ * cr (h.s₂ - h.s₁) (h.s₃ - h.s₁)) := h2
    _ ≤ K ^ 3 * (2 * (K * h.len) * cr (h.s₂ - h.s₁) (h.s₃ - h.s₁)) := by gcongr
    _ = _ := by ring

/-- The product of the length of the edge and the height of the circumcenter. -/
noncomputable def hgt (h : Dart N x Y) : ℝ := ⟪J (h.s₂ - h.s₁), h.z - h.s₁⟫

include M in
lemma hgt_op (h : Dart N x Y) : κ ^ 2 * h.len ^ 2 ≤ K * (h.hgt + (h.op M).hgt) := by
  have hK : 0 < K := zero_lt_one.trans_le M.one_le
  have hκ := M.κ_pos
  have hl := h.len_pos
  obtain ⟨h1, h2, e, he, h3, h4⟩ := h.op_spec M
  obtain ⟨d, hd⟩ : ∃ d, d = h.s₂ - h.s₁ := ⟨_, rfl⟩
  have h5 : h.hgt + (h.op M).hgt = e * ‖d‖ ^ 2 := by
    rw [hgt, hgt, h1, h2, ← real_inner_self_eq_norm_sq, h3, hd]
    simp only [inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h6 : dist h.z (h.op M).z = e * ‖d‖ := by
    rw [dist_eq_norm]
    nth_rw 1 [h3]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg he.le, Darts.norm_J, hd]
  have h7 := h.edge_ge M
  rw [← hd] at h7
  rw [h6] at h4
  rw [h5]
  calc _ = (κ * h.len) * (κ * h.len) := by ring
    _ ≤ (e * ‖d‖) * (K * ‖d‖) := mul_le_mul h4 h7 (by positivity) (by positivity)
    _ = _ := by ring

/-- The constant in `Darts`. -/
noncomputable def cD (κ K : ℝ) : ℝ := K + K ^ 3 / κ ^ 2 + 2 * K ^ 6 / κ ^ 3

/-- **The darts of the second triangulation.** -/
noncomputable def darts : Darts (Dart N x Y) ℝ² (cD κ K) (nD N) where
  next := nxtP
  opp := opP M
  σ h := h.s₁
  next_three _ := rfl
  opp_two := op_op M
  site h := (h.nxt.nxt.op_spec M).1
  finite s := (card_dart M s).1
  card s := (card_dart M s).2
  orbit := orbit M
  d h := h.s₂ - h.s₁
  Y := hgt
  L h := K * h.len
  one_le := by
    have hK := M.one_le
    have := M.κ_pos
    have h1 : 0 ≤ K ^ 3 / κ ^ 2 + 2 * K ^ 6 / κ ^ 3 := by positivity
    rw [cD]
    linarith
  L_pos h := mul_pos (zero_lt_one.trans_le M.one_le) h.len_pos
  L_next _ := rfl
  L_opp h := by
    have hK := M.one_le
    have := M.κ_pos
    have h1 := h.len_pos
    have h2 : (h.op M).len ≤ K * h.len := by
      refine len_le M (z := h.s₁) (mem_T₁ h M) ?_
      have := (sites_subset (M.sited _) (h.op M).tr.v.c₂.1)
      rwa [(h.op_spec M).2.1] at this
    have h3 : K ≤ cD κ K := by
      have : 0 ≤ K ^ 3 / κ ^ 2 + 2 * K ^ 6 / κ ^ 3 := by positivity
      rw [cD]
      linarith
    change K * (h.op M).len ≤ cD κ K * (K * h.len)
    calc _ ≤ K * (K * h.len) := by gcongr
      _ ≤ _ := by gcongr
  d_sum h := by
    change h.s₂ - h.s₁ + (h.s₃ - h.s₂) + (h.s₁ - h.s₃) = 0
    abel
  d_opp h := by
    change (h.op M).s₂ - (h.op M).s₁ = -(h.s₂ - h.s₁)
    rw [(h.op_spec M).1, (h.op_spec M).2.1, neg_sub]
  d_le h := h.edge_le M
  area h := by
    have hK := M.one_le
    have hκ := M.κ_pos
    have h1 := h.area_ge M
    have h2 := h.tr.or
    change (K * h.len) ^ 2 ≤ cD κ K * ⟪J (h.s₂ - h.s₁), h.s₃ - h.s₂⟫
    have h3 : ⟪J (h.s₂ - h.s₁), h.s₃ - h.s₂⟫ = cr (h.s₂ - h.s₁) (h.s₃ - h.s₁) := by
      rw [← cr_eq]
      simp only [cr, PiLp.sub_apply]
      ring
    rw [h3]
    have h4 : 2 * K ^ 6 / κ ^ 3 ≤ cD κ K := by
      have : 0 ≤ K ^ 3 / κ ^ 2 := by positivity
      rw [cD]
      linarith
    calc (K * h.len) ^ 2 = K ^ 2 / κ ^ 3 * (κ ^ 3 * h.len ^ 2) := by field_simp
      _ ≤ K ^ 2 / κ ^ 3 * (2 * K ^ 4 * cr (h.s₂ - h.s₁) (h.s₃ - h.s₁)) := by gcongr
      _ = 2 * K ^ 6 / κ ^ 3 * cr (h.s₂ - h.s₁) (h.s₃ - h.s₁) := by ring
      _ ≤ _ := by gcongr
  Y_opp h := by
    have hK := M.one_le
    have hκ := M.κ_pos
    have hl := h.len_pos
    have h1 := h.hgt_op M
    have h0 : 0 < h.hgt + (h.op M).hgt := by
      have : 0 < K * (h.hgt + (h.op M).hgt) := lt_of_lt_of_le (by positivity) h1
      exact (mul_pos_iff_of_pos_left (by linarith)).1 this
    change (K * h.len) ^ 2 ≤ cD κ K * (h.hgt + (h.op M).hgt)
    have h4 : K ^ 3 / κ ^ 2 ≤ cD κ K := by
      have : 0 ≤ 2 * K ^ 6 / κ ^ 3 := by positivity
      rw [cD]
      linarith
    calc (K * h.len) ^ 2 = K ^ 2 / κ ^ 2 * (κ ^ 2 * h.len ^ 2) := by field_simp
      _ ≤ K ^ 2 / κ ^ 2 * (K * (h.hgt + (h.op M).hgt)) := by gcongr
      _ = K ^ 3 / κ ^ 2 * (h.hgt + (h.op M).hgt) := by ring
      _ ≤ _ := by gcongr
  Y_le h := by
    have hK := M.one_le
    have hl := h.len_pos
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [Darts.norm_J, pow_two]
    exact mul_le_mul (h.edge_le M) (h.radius_le M) (norm_nonneg _) (by positivity)

end

end Dart

end Dyadic

end Confinement
