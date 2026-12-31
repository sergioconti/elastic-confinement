/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Centers

/-!
# The nodes on the edges

[CM], Section 4.2. For each edge of the triangulation we choose two nodes, one on each side. They
are linked to the two endpoints, to the center of the triangle on the same side, and to each other.
An index `p = (t, l)` stands for the edge of the triangle `t` opposite to the vertex `l`; each edge
has two such indices, `p` and `opp p`. The coordinates at the edge are oriented by the lexicographic
order of the endpoints, so that everything commutes with translations.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- `A` is larger than `B` in the lexicographic order. -/
def Larger (A B : ℝ²) : Prop := B 0 < A 0 ∨ (B 0 = A 0 ∧ B 1 < A 1)

lemma larger_total {A B : ℝ²} (h : A ≠ B) (h' : ¬ Larger A B) : Larger B A := by
  rw [Larger, not_or, not_and, not_lt, not_lt] at h'
  rcases h'.1.lt_or_eq with h1 | h1
  · exact .inl h1
  · refine .inr ⟨h1, (h'.2 h1.symm).lt_of_ne fun h2 ↦ h ?_⟩
    ext i
    revert i
    exact Fin.forall_fin_two.2 ⟨h1, h2⟩

lemma larger_asymm {A B : ℝ²} (h : Larger A B) (h' : Larger B A) : False := by
  rcases h with h | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h1'⟩ <;> linarith

lemma larger_add {A B v : ℝ²} : Larger (A + v) (B + v) ↔ Larger A B := by
  simp only [Larger, PiLp.add_apply, add_lt_add_iff_right, add_left_inj]

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

/-- The edges, each one with one of the two triangles. -/
abbrev Ed (β : ℝ² → ℝ) (A₀ a₀ : ℝ) := Idx β A₀ a₀ × Fin 3

/-- The larger endpoint. -/
noncomputable def eA (p : Ed β A₀ a₀) : ℝ² := open Classical in if Larger (T β A₀ a₀ p.1 (p.2 + 1))
    (T β A₀ a₀ p.1 (p.2 + 2)) then T β A₀ a₀ p.1 (p.2 + 1) else T β A₀ a₀ p.1 (p.2 + 2)

/-- The smaller endpoint. -/
noncomputable def eB (p : Ed β A₀ a₀) : ℝ² := open Classical in if Larger (T β A₀ a₀ p.1 (p.2 + 1))
    (T β A₀ a₀ p.1 (p.2 + 2)) then T β A₀ a₀ p.1 (p.2 + 2) else T β A₀ a₀ p.1 (p.2 + 1)

/-- The vertex opposite to the edge. -/
noncomputable def eX (p : Ed β A₀ a₀) : ℝ² := T β A₀ a₀ p.1 p.2

lemma atEdge (p : Ed β A₀ a₀) : AtEdge p.1 p.2 (eA p) (eB p) := by
  rw [eA, eB]
  split_ifs
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]

lemma larger_e (p : Ed β A₀ a₀) : Larger (eA p) (eB p) := by
  have h := (injective_of_orient (orient_T p.1)).ne (add_one_ne_add_two p.2)
  rw [eA, eB]
  split_ifs with h1
  exacts [h1, larger_total h h1]

/-- The endpoints are determined by the edge and by the order. -/
lemma eq_e {p : Ed β A₀ a₀} {A B : ℝ²} (h : AtEdge p.1 p.2 A B) (hl : Larger A B) :
    A = eA p ∧ B = eB p := by
  have h1 := atEdge p
  have h2 := larger_e p
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h1 with ⟨c, d⟩ | ⟨c, d⟩
  · exact ⟨a.trans c.symm, b.trans d.symm⟩
  · rw [a, b] at hl
    rw [c, d] at h2
    exact (larger_asymm hl h2).elim
  · rw [a, b] at hl
    rw [c, d] at h2
    exact (larger_asymm hl h2).elim
  · exact ⟨a.trans c.symm, b.trans d.symm⟩

/-- `p` and `q` are the two sides of one edge. -/
def Opp (p q : Ed β A₀ a₀) : Prop := p.1 ≠ q.1 ∧ SameEdge (T β A₀ a₀ p.1) (T β A₀ a₀ q.1) p.2 q.2

lemma Opp.symm {p q : Ed β A₀ a₀} (h : Opp p q) : Opp q p := ⟨h.1.symm, h.2.symm⟩

lemma Opp.ends {p q : Ed β A₀ a₀} (h : Opp p q) : eA q = eA p ∧ eB q = eB p := by
  have h1 : AtEdge q.1 q.2 (eA p) (eB p) := by
    rcases h.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases atEdge p with ⟨c, d⟩ | ⟨c, d⟩
    exacts [.inl ⟨c.trans a, d.trans b⟩, .inr ⟨c.trans b, d.trans a⟩, .inr ⟨c.trans a, d.trans b⟩,
      .inl ⟨c.trans b, d.trans a⟩]
  exact ⟨(eq_e h1 (larger_e p)).1.symm, (eq_e h1 (larger_e p)).2.symm⟩

open Classical in
/-- The other side of the edge. -/
noncomputable def opp (p : Ed β A₀ a₀) : Ed β A₀ a₀ := if h : ∃ q, Opp p q then h.choose else p

/-- The side of the edge on which the triangle is. -/
noncomputable def side (p : Ed β A₀ a₀) : Bool :=
  open Classical in decide (orient (eA p) (eB p) (eX p) < 0)

lemma onSideOf_side (p : Ed β A₀ a₀) : OnSideOf (side p) (eA p) (eB p) (eX p) := by
  have h := (atEdge p).facts.2.1
  by_cases h1 : orient (eA p) (eB p) (eX p) < 0
  · have e : side p = true := decide_eq_true h1
    rw [e]
    exact h1
  · have e : side p = false := decide_eq_false h1
    rw [e]
    exact lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h)

section

variable (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)

include hA ha ha' hβ

lemma opp_spec (p : Ed β A₀ a₀) : Opp p (opp p) := by
  obtain ⟨u, m, h1, h2⟩ := exists_opposite hA ha ha' hβ p.1 p.2
  have h : ∃ q, Opp p q := ⟨(u, m), h1, h2⟩
  rw [opp, dite_eq_left h]
  exact h.choose_spec

lemma Opp.eq {p q : Ed β A₀ a₀} (h : Opp p q) : q = opp p := by
  have h1 := opp_spec hA ha ha' hβ p
  obtain ⟨h2, h3⟩ := opposite_unique hA ha.le ha' hβ h.1 h1.1 h.2 h1.2
  exact Prod.ext h2 h3

lemma opp_opp (p : Ed β A₀ a₀) : opp (opp p) = p :=
  (Opp.eq hA ha ha' hβ (opp_spec hA ha ha' hβ p).symm).symm

lemma side_opp (p : Ed β A₀ a₀) : side (opp p) = !side p := by
  have h := opp_spec hA ha ha' hβ p
  have h1 := opposite hA ha.le ha' hβ h.1 h.2
  have h2 : orient (eA p) (eB p) (eX p) * orient (eA p) (eB p) (eX (opp p)) < 0 := by
    rcases atEdge p with ⟨c, d⟩ | ⟨c, d⟩
    · rw [c, d]
      exact h1
    · rw [c, d]
      refine lt_of_eq_of_lt ?_ h1
      simp only [eX, orient]
      ring
  rw [side, side, h.ends.1, h.ends.2]
  rcases mul_neg_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · simp [h4, not_lt.2 h3.le]
  · simp [h3, not_lt.2 h4.le]

end

/-- The endpoints of the edge, `true` is the larger one. -/
noncomputable def ep (s : Bool) (p : Ed β A₀ a₀) : ℝ² := if s then eA p else eB p

/-- The index of the edge with the triangle on the side `σ`. -/
noncomputable def sd (σ : Bool) (p : Ed β A₀ a₀) : Ed β A₀ a₀ := if side p = σ then p else opp p

lemma sd_side (p : Ed β A₀ a₀) : sd (side p) p = p := ite_eq_left rfl

/-- The cotangent of the angle opposite to the edge. -/
noncomputable def eC (p : Ed β A₀ a₀) : ℝ := cotAt (T β A₀ a₀ p.1) p.2

lemma eC_mem (p : Ed β A₀ a₀) : eC p ∈ cots := ⟨β, A₀, a₀, p.1, p.2, rfl⟩

lemma eC_pos (p : Ed β A₀ a₀) : 0 < eC p := cots_pos _ (eC_mem p)

/-- The two cotangents for one edge. -/
noncomputable def rh (p : Ed β A₀ a₀) (σ : Bool) : ℝ := eC (sd σ p)

lemma rh_side (p : Ed β A₀ a₀) : rh p (side p) = eC p := by rw [rh, sd_side]

section

variable (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)

include hA ha ha' hβ

lemma sd_opp (σ : Bool) (p : Ed β A₀ a₀) : sd σ (opp p) = sd σ p := by
  rw [sd, sd, side_opp hA ha ha' hβ, opp_opp hA ha ha' hβ]
  cases side p <;> cases σ <;> rfl

lemma sd_ends (σ : Bool) (p : Ed β A₀ a₀) : eA (sd σ p) = eA p ∧ eB (sd σ p) = eB p := by
  rw [sd]
  split_ifs
  exacts [⟨rfl, rfl⟩, (opp_spec hA ha ha' hβ p).ends]

lemma side_sd (σ : Bool) (p : Ed β A₀ a₀) : side (sd σ p) = σ := by
  rw [sd]
  split_ifs with h
  · exact h
  · rw [side_opp hA ha ha' hβ]
    revert h
    cases side p <;> cases σ <;> simp

lemma sd_sd (σ τ : Bool) (p : Ed β A₀ a₀) : sd σ (sd τ p) = sd σ p := by
  nth_rewrite 2 [sd]
  split_ifs
  exacts [rfl, sd_opp hA ha ha' hβ σ p]

lemma ep_sd (s σ : Bool) (p : Ed β A₀ a₀) : ep s (sd σ p) = ep s p := by
  rw [ep, ep, (sd_ends hA ha ha' hβ σ p).1, (sd_ends hA ha ha' hβ σ p).2]

end

/-- The endpoints in the coordinates of the edge. -/
lemma ep_coord (s : Bool) (p : Ed β A₀ a₀) : ep s p = epos (eA p) (eB p) (uE s) := by
  obtain ⟨h1, h2, -, -⟩ := edgeFrame_spec (atEdge p).facts.1
  cases s
  exacts [h2, h1]

/-- The circumcenters in the coordinates of the edge. -/
lemma cc_coord_e {A B : ℝ²} {p : Ed β A₀ a₀} (h1 : eA p = A) (h2 : eB p = B) :
    cc (T β A₀ a₀ p.1) = epos A B !₂[0, bs (side p) * eC p] := by
  have h := cc_eq (atEdge p) (onSideOf_side p)
  rw [h, spos, sideL_apply, h1, h2]
  congr 1
  cases side p
  · ext i
    fin_cases i <;> simp [refl, eC, bs]
  · simp [eC, bs]

/-! ### The nodes -/

/-- The assumptions on the pair and on the parameter `a₀` of the triangulation. -/
structure Good (δ Cδ a₀ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) : Prop where
  adm : Admissible δ Cδ F V R
  δ_nonneg : 0 ≤ δ
  δ_le : δ ≤ 1
  a_pos : 0 < a₀
  a_le : a₀ * (4 * starK) ≤ 1

section Pair

variable {δ Cδ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region}

lemma Good.a_le' (h : Good δ Cδ a₀ F V R) : a₀ * (2 * starK) ≤ 1 := by
  have h1 : 0 ≤ a₀ * starK := mul_nonneg h.a_pos.le (zero_le_one.trans one_le_starK)
  linarith [h.a_le]

lemma Good.a_lt (h : Good δ Cδ a₀ F V R) : a₀ < 1 / 2 := by
  have h1 : a₀ * 1 ≤ a₀ * starK := mul_le_mul_of_nonneg_left one_le_starK h.a_pos.le
  linarith [h.a_le]

/-- The values at the centers. -/
structure Cens (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (β : ℝ² → ℝ) (A₀ a₀ : ℝ) where
  /-- the scalar -/
  G : Idx β A₀ a₀ → ℝ
  /-- the vector -/
  Z : Idx β A₀ a₀ → ℝ²
  spec : ∀ t, IsCen F V t (G t) (Z t)

/-- The four neighbors of the nodes: the endpoints and the centers. -/
noncomputable def nei (p : Ed β A₀ a₀) : Bool ⊕ Bool → ℝ² :=
  Sum.elim (fun s ↦ ep s p) fun σ ↦ cc (T β A₀ a₀ (sd σ p).1)

/-- The values of the scalar at the four neighbors. -/
noncomputable def nbF (K : Cens F V β A₀ a₀) (p : Ed β A₀ a₀) : Bool ⊕ Bool → ℝ :=
  Sum.elim (fun s ↦ F (ep s p)) fun σ ↦ K.G (sd σ p).1

/-- The values of the vector field at the four neighbors. -/
noncomputable def nbV (K : Cens F V β A₀ a₀) (p : Ed β A₀ a₀) : Bool ⊕ Bool → ℝ² :=
  Sum.elim (fun s ↦ V (ep s p)) fun σ ↦ K.Z (sd σ p).1

/-- The normalized heights of the four neighbors of the nodes. -/
noncomputable def fourF (K : Cens F V β A₀ a₀) (p : Ed β A₀ a₀) (i : Bool ⊕ Bool) : ℝ :=
  (eframe F V β (eA p) (eB p)).S (nei p i) (nbF K p i)

/-- The normalized vectors at the four neighbors of the nodes. -/
noncomputable def fourV (K : Cens F V β A₀ a₀) (p : Ed β A₀ a₀) (i : Bool ⊕ Bool) : ℝ² :=
  (eframe F V β (eA p) (eB p)).T (nei p i) (nbF K p i) (nbV K p i)

/-- The points at the distances `w` from the edge, with the values `G`, `Z`, are the nodes of the
edge, up to `ε`. The normalized heights at the two nodes are the same. -/
def IsNd (K : Cens F V β A₀ a₀) (p : Ed β A₀ a₀) (ε : ℝ) (w G : Bool → ℝ) (Z : Bool → ℝ²) : Prop :=
  ∃ g, (∀ σ, (eframe F V β (eA p) (eB p)).S (epos (eA p) (eB p) (uM w σ)) (G σ) = g) ∧
    IsNode (rh p) (edgeM (eA p) (eB p)) (edgeL (eA p) (eB p)) (fourF K p) (fourV K p) ε w g
      fun σ ↦ (eframe F V β (eA p) (eB p)).T (epos (eA p) (eB p) (uM w σ)) (G σ) (Z σ)

lemma IsNd.mono {K : Cens F V β A₀ a₀} {p : Ed β A₀ a₀} {ε ε' : ℝ} {w G : Bool → ℝ}
    {Z : Bool → ℝ²} (h : IsNd K p ε w G Z) (hε : ε ≤ ε') : IsNd K p ε' w G Z :=
  h.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.mono hε⟩

/-- The neighbors in the coordinates of the edge. -/
lemma nei_coord (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖) (p : Ed β A₀ a₀) (i : Bool ⊕ Bool) :
    nei p i = epos (eA p) (eB p) (nb (rh p) i) := by
  rcases i with s | σ
  · exact ep_coord s p
  · have h := cc_coord_e (sd_ends hA ha ha' hβ σ p).1 (sd_ends hA ha ha' hβ σ p).2
    rwa [side_sd hA ha ha' hβ] at h

/-- **The nodes.** At each edge there are two nodes, between the midpoint and the centers, close to
the reference, and they are unique in a neighborhood of fixed size. The centers are close to the
reference as well. -/
theorem exists_nodes : ∃ K η : ℝ,
    1 ≤ K ∧ 0 < η ∧ ∀ (δ Cδ a₀ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region), Good δ Cδ a₀ F V R →
    err δ a₀ < η → Nonempty (Cens F V R.β R.A a₀) ∧ ∀ (C : Cens F V R.β R.A a₀) (p : Ed R.β R.A a₀),
    (∀ i, |fourF C p i - nbG (rh p) i| ≤ K * err δ a₀) ∧
    (∀ i, ‖fourV C p i - (edgeM (eA p) (eB p) + edgeL (eA p) (eB p) (nb (rh p) i))‖ ≤
      K * err δ a₀) ∧ ∃ (w G : Bool → ℝ) (Z : Bool → ℝ²), (∀ σ, 0 < w σ ∧ w σ < rh p σ) ∧
      IsNd C p (K * err δ a₀) w G Z ∧ ∀ (w' G' : Bool → ℝ) (Z' : Bool → ℝ²), IsNd C p η w' G' Z' →
        w' = w ∧ G' = G ∧ Z' = Z := by
  obtain ⟨K₁, η₁, hK₁, hη₁, H₁⟩ := exists_centers
  obtain ⟨K₂, η₂, hK₂, hη₂, H₂⟩ := unit_node cots_finite cots_pos
  refine ⟨(1 + K₁) * (1 + K₂), min η₁ (η₂ / (1 + K₁)), by nlinarith, by positivity,
    fun δ Cδ a₀ F V R h herr ↦ ?_⟩
  obtain ⟨he1, he2⟩ := lt_min_iff.1 herr
  rw [lt_div_iff₀ (by positivity)] at he2
  have H := H₁ δ Cδ a₀ F V R h.adm h.δ_nonneg h.a_pos h.a_le' he1
  refine ⟨⟨⟨fun t ↦ (H t).choose, fun t ↦ (H t).choose_spec.choose,
    fun t ↦ (H t).choose_spec.choose_spec.1⟩⟩, fun C p ↦ ?_⟩
  have hA := h.adm.A_pos
  have ha := h.a_pos
  have ha' := h.a_lt
  have hβ := h.adm.β_lip
  set e := err δ a₀ with he
  have he0 : 0 ≤ e := by
    have := h.δ_nonneg
    rw [he, err]
    positivity
  have hAB := (atEdge p).facts.1
  have hl := edgeH_pos hAB
  set a := eframe F V R.β (eA p) (eB p) with haf
  have hD : 0 < R.β (eA p) :=
    (vertex_near h.adm h.δ_nonneg ha h.a_le' (atEdge p) 0).1
  have al0 : a.l ≠ 0 := hl.ne'
  have aD0 : a.D ≠ 0 := hD.ne'
  have hle : e ≤ (1 + K₁) * e := le_mul_of_one_le_left he0 (by linarith)
  have hle' : K₁ * e ≤ (1 + K₁) * e := by gcongr; linarith
  have inv : ∀ y, a.l⁻¹ • epos (eA p) (eB p) y = edgeM (eA p) (eB p) + edgeL (eA p) (eB p) y :=
    fun y ↦ inv_smul_pos hl.ne' _ _ _
  have four : ∀ i, |fourF C p i - nbG (rh p) i| ≤ (1 + K₁) * e ∧
      ‖fourV C p i - (edgeM (eA p) (eB p) + edgeL (eA p) (eB p) (nb (rh p) i))‖ ≤
        (1 + K₁) * e := by
    rintro (s | σ)
    · obtain ⟨i, hi⟩ : ∃ i, ep s p = T R.β R.A a₀ p.1 i := by
        rw [ep]
        rcases atEdge p with ⟨c, d⟩ | ⟨c, d⟩ <;> split_ifs
        exacts [⟨_, c⟩, ⟨_, d⟩, ⟨_, c⟩, ⟨_, d⟩]
      obtain ⟨h1, h2⟩ := (vertex_near h.adm h.δ_nonneg ha h.a_le' (atEdge p) i).2
      rw [← hi] at h1 h2
      rw [← inv, ← nei_coord hA ha ha' hβ]
      refine ⟨?_, h2.trans hle⟩
      change |a.S (ep s p) (F (ep s p)) - 0| ≤ _
      rw [sub_zero]
      exact h1.trans hle
    · obtain ⟨q1, q2⟩ := sd_ends hA ha ha' hβ σ p
      obtain ⟨G, Z, h1, h2⟩ := H (sd σ p).1
      obtain ⟨h3, h4⟩ := h1.unique (C.spec (sd σ p).1)
      subst h3
      obtain ⟨h5, h6⟩ := h2 (sd σ p).2 (eA (sd σ p)) (eB (sd σ p)) (side (sd σ p))
        (atEdge (sd σ p)) (onSideOf_side (sd σ p))
      rw [h4, q1, q2] at h6
      rw [q1, q2] at h5
      refine ⟨h5.trans hle', ?_⟩
      have e1 : sideL (side (sd σ p)) !₂[0, cotAt (T R.β R.A a₀ (sd σ p).1) (sd σ p).2] =
          nb (rh p) (.inr σ) := by
        rw [sideL_apply, side_sd hA ha ha' hβ]
        cases σ
        · ext i
          fin_cases i <;> simp [refl, eC, nb, uC, bs, rh]
        · simp [eC, nb, uC, bs, rh]
      rw [e1] at h6
      exact h6.trans hle'
  have hle2 : (1 + K₁) * e ≤ (1 + K₁) * (1 + K₂) * e := by
    have : 0 ≤ (1 + K₁) * K₂ * e := by positivity
    linarith
  have hle3 : K₂ * ((1 + K₁) * e) ≤ (1 + K₁) * (1 + K₂) * e := by
    have : 0 ≤ (1 + K₁) * e := by positivity
    linarith
  obtain ⟨w, G, Z, w0, h1, h2⟩ := H₂ (rh p) (fun σ ↦ eC_mem _) (edgeM (eA p) (eB p))
    (edgeL (eA p) (eB p)) (fourF C p) (fourV C p) ((1 + K₁) * e) (by linarith)
    (fun i ↦ (four i).1) fun i ↦ (four i).2
  refine ⟨fun i ↦ (four i).1.trans hle2, fun i ↦ (four i).2.trans hle2, w,
    fun σ ↦ a.S' (epos (eA p) (eB p) (uM w σ)) G,
    fun σ ↦ a.T' (epos (eA p) (eB p) (uM w σ)) G (Z σ),
    w0, ⟨G, fun σ ↦ a.S_S' al0 aD0 _ _, ?_⟩, ?_⟩
  · simp only [← haf, a.T_T' al0 aD0]
    exact ⟨h1.1, h1.2.mono hle3⟩
  · rintro w' G' Z' ⟨g, h3, h4⟩
    have hη : min η₁ (η₂ / (1 + K₁)) ≤ η₂ :=
      (min_le_right _ _).trans (div_le_self hη₂.le (by linarith))
    obtain ⟨h5, h6, h7⟩ := h2 _ _ _ ⟨h4.1, h4.2.mono hη⟩
    subst h5 h6
    have h8 : G' = fun σ ↦ a.S' (epos (eA p) (eB p) (uM w' σ)) g :=
      funext fun σ ↦ a.S_inj al0 aD0 ((h3 σ).trans (a.S_S' al0 aD0 _ _).symm)
    subst h8
    exact ⟨rfl, rfl, funext fun σ ↦
      a.T_inj al0 aD0 ((congrFun h7 σ).trans (a.T_T' al0 aD0 _ _ _).symm)⟩

/-- **The links of the nodes.** -/
theorem IsNd.links (h : Good δ Cδ a₀ F V R) {C : Cens F V R.β R.A a₀} {p : Ed R.β R.A a₀}
    {ε : ℝ} {w G : Bool → ℝ} {Z : Bool → ℝ²} (hN : IsNd C p ε w G Z) :
    NodeLinks (nei p) (nbF C p) (nbV C p) (fun σ ↦ epos (eA p) (eB p) (uM w σ)) G Z := by
  obtain ⟨g, h1, h2, -⟩ := hN
  have hl := edgeH_pos (atEdge p).facts.1
  have hD : 0 < R.β (eA p) :=
    (vertex_near h.adm h.δ_nonneg h.a_pos h.a_le' (atEdge p) 0).1
  have hb := nei_coord h.adm.A_pos h.a_pos h.a_lt h.adm.β_lip p
  have inv : ∀ y, edgeM (eA p) (eB p) + edgeL (eA p) (eB p) y =
      (eframe F V R.β (eA p) (eB p)).l⁻¹ • epos (eA p) (eB p) y :=
    fun y ↦ (inv_smul_pos hl.ne' _ _ _).symm
  simp only [inv, ← hb] at h2
  have key := fun {q v q' v' : ℝ²} {f f' : ℝ} ↦
    (GFrame.linked_iff (eframe F V R.β (eA p) (eB p)) hl.ne' hD.ne' (q := q) (v := v) (q' := q')
      (v' := v') (f := f) (f' := f')).1
  refine ⟨fun σ s ↦ key ?_, fun σ ↦ key ?_, key ?_⟩
  · rw [h1]
    exact h2.1 σ s
  · rw [h1]
    exact h2.2 σ
  · rw [h1, h1]
    exact h2.3

end Pair

end Dyadic

end Confinement
