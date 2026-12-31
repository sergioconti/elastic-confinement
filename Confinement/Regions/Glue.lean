/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Contact
import Confinement.Regions.Patch
import Confinement.Regions.TwoTri

/-!
# The pair is well defined

[CM], Section 7.2, "Coverage and traces". `Parts` contains what is needed from the constructions:
the pairs of the sites, of the strips, of the tents and of the junctions, and their contact. The
cells and the corridors are used outside of the cores of the tents. If two regions meet at a point
which is not a site, then the two pairs agree there to first order (`Parts.same`). In one triangle
this is the list of the possible intersections. In two triangles only the tents have to be
considered, by `two_tri`. So there is a pair in `Ω` without the sites, which is given by the
construction in each region, with a differentiable scalar (`Parts.glue`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- Pairs which are indexed by the darts. -/
structure PairFam (D : Type*) where
  G : D → ℝ² → ℝ
  V : D → ℝ² → ℝ²

/-- A family of closed sets, which is finite near each point and covers the open set `U`, has the
property `near` of `Pieces`. -/
lemma near_of_finite {ι : Type*} {U : Set ℝ²} {S : ι → Set ℝ²} (hU : IsOpen U)
    (hS : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {i | (S i ∩ V).Nonempty}.Finite) (hc : ∀ i, IsClosed (S i))
    (hcov : ∀ x ∈ U, ∃ i, x ∈ S i) :
    ∀ x ∈ U, ∃ I : Finset ι, (∀ i ∈ I, x ∈ S i) ∧ ∀ᶠ y in 𝓝 x, ∃ i ∈ I, y ∈ S i := by
  classical
  intro x hx
  obtain ⟨V, hV, hf⟩ := hS x hx
  refine ⟨hf.toFinset.filter fun i ↦ x ∈ S i, fun i hi ↦ (Finset.mem_filter.1 hi).2, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i ∈ hf.toFinset.filter fun i ↦ x ∉ S i, y ∉ S i :=
    (Finset.eventually_all _).2 fun i hi ↦ (hc i).isOpen_compl.mem_nhds (Finset.mem_filter.1 hi).2
  filter_upwards [h1, hV, hU.mem_nhds hx] with y y1 y2 y3
  obtain ⟨i, hi⟩ := hcov y y3
  have h2 : i ∈ hf.toFinset := hf.mem_toFinset.2 ⟨y, hi, y2⟩
  refine ⟨i, Finset.mem_filter.2 ⟨h2, ?_⟩, hi⟩
  by_contra h3
  exact y1 i (Finset.mem_filter.2 ⟨h2, h3⟩) hi

/-- The common function is continuous. -/
lemma Pieces.continuousAt {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set ℝ²}
    {S : ι → Set ℝ²} {g : ι → ℝ² → E} (P : Pieces U S g) (hU : IsOpen U) {x : ℝ²} (hx : x ∈ U)
    (hg : ∀ i, x ∈ S i → ContinuousWithinAt (g i) (S i) x) : ContinuousAt (patch S g) x := by
  obtain ⟨I, hI, hev⟩ := P.near x hx
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, y ∈ S i → dist (g i y) (g i x) < ε :=
    (Finset.eventually_all I).2 fun i hi ↦
      eventually_nhdsWithin_iff.1 (Metric.continuousWithinAt_iff'.1 (hg i (hI i hi)) ε hε)
  filter_upwards [h1, hev, hU.mem_nhds hx] with y y1 ⟨i, hi, y2⟩ y3
  rw [P.eq y3 y2, P.eq hx (hI i hi)]
  exact y1 i hi y2

/-- The four types of regions. -/
inductive Pc4 (D : Type*) where
  | cell (h : D)
  | cor (h : D)
  | ten (h : D)
  | jun (h : D)

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

/-- The conditions for the opening of the tents. -/
structure ThinOK (κ K θ : ℝ) : Prop where
  nonneg : 0 ≤ θ
  half : θ ≤ 1 / 2
  gap : 2 * K ^ 2 * θ ≤ mG κ K
  far : 8 * K ^ 2 * θ ^ 2 < κ

/-- **The pairs in the regions**: `S` for the sites, `C` for the strips, `T` for the tents `TT` with
the cores `CC`, and `W`, with the derivative `D`, for the junctions. -/
structure Parts (M : MeshOK κ K N x Y) (Q t na nb : Dart N x Y → ℝ²) (θ : ℝ)
    (S C T W : PairFam (Dart N x Y)) (D : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ)
    (TT CC : Dart N x Y → Set ℝ²) : Prop where
  site_eq : ∀ h h', h.q = h'.q → h.s₁ = h'.s₁ → S.G h = S.G h' ∧ S.V h = S.V h'
  site_dif : ∀ h z, Jt.Dif (S.G h) (S.V h) z
  strip_dif : ∀ h, ∀ z ∈ tri (Y.S h.q), Jt.Dif (C.G h) (C.V h) z
  /-- an artificial edge has one strip -/
  strip_op : ∀ h, (h.op M).q = h.q → C.G (h.op M) = C.G h ∧ C.V (h.op M) = C.V h
  strip_a : ∀ h, ∀ z ∈ tri (Y.S h.q), la Q na h z ≤ 0 → Jt.Agr (C.G h) (C.V h) (S.G h) (S.V h) z
  strip_b :
    ∀ h, ∀ z ∈ tri (Y.S h.q), 0 ≤ lb Q nb h z → Jt.Agr (C.G h) (C.V h) (S.G h.nxt) (S.V h.nxt) z
  /-- a genuine edge has one tent -/
  tent_op : ∀ h, (h.op M).q ≠ h.q →
    TT (h.op M) = TT h ∧ CC (h.op M) = CC h ∧ T.G (h.op M) = T.G h ∧ T.V (h.op M) = T.V h
  tent_closed : ∀ h, (h.op M).q ≠ h.q → IsClosed (TT h) ∧ IsOpen (CC h) ∧ CC h ⊆ TT h
  tent_thin : ∀ h, (h.op M).q ≠ h.q → ∀ z ∈ TT h, Thin θ h.s₁ h.s₂ z
  seg_core : ∀ h, (h.op M).q ≠ h.q → ∀ u : ℝ, 0 < u → u < 1 → h.s₁ + u • h.vec ∈ CC h
  tent_dif : ∀ h, (h.op M).q ≠ h.q → ∀ z ∈ TT h, z ≠ h.s₁ → z ≠ h.s₂ → Jt.Dif (T.G h) (T.V h) z
  tent_strip : ∀ h, (h.op M).q ≠ h.q → ∀ z ∈ tri (Y.S h.q),
    z ∈ TT h → z ∉ CC h → z ≠ h.s₁ → z ≠ h.s₂ → Jt.Agr (T.G h) (T.V h) (C.G h) (C.V h) z
  jun_eq : ∀ h h', Tri h h' → W.G h = W.G h' ∧ W.V h = W.V h' ∧ D h = D h'
  jun_deriv : ∀ h, ∀ z ∈ junction Q t h, HasFDerivWithinAt (W.G h) (D h z) (junction Q t h) z ∧
    ContinuousWithinAt (W.V h) (junction Q t h) z
  jun_strip : ∀ h, ∀ z ∈ junction Q t h,
    lh Q t h z = 0 → W.G h z = C.G h z ∧ W.V h z = C.V h z ∧ D h z = fderiv ℝ (C.G h) z

namespace Parts

section

variable (M : MeshOK κ K N x Y) (Q t na nb : Dart N x Y → ℝ²) (S C T W : PairFam (Dart N x Y))
  (D : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ) (TT CC : Dart N x Y → Set ℝ²)

/-- The regions. -/
def set : Pc4 (Dart N x Y) → Set ℝ²
  | .cell h =>
    {z | z ∈ cell Q na nb h.q h.s₁ ∧ ∀ e : Dart N x Y, (e.op M).q ≠ e.q → e.q = h.q → z ∉ CC e}
  | .cor h =>
    {z | z ∈ corridor M Q t na nb h ∧ ∀ e : Dart N x Y, (e.op M).q ≠ e.q → e.q = h.q → z ∉ CC e}
  | .ten h => {z | (h.op M).q ≠ h.q ∧ z ∈ TT h ∧ (z ∈ tri (Y.S h.q) ∨ z ∈ tri (Y.S (h.op M).q))}
  | .jun h => junction Q t h

/-- The scalar, the vector, and the derivative of the scalar. -/
def fG : Pc4 (Dart N x Y) → ℝ² → ℝ
  | .cell h => S.G h
  | .cor h => C.G h
  | .ten h => T.G h
  | .jun h => W.G h
def fV : Pc4 (Dart N x Y) → ℝ² → ℝ²
  | .cell h => S.V h
  | .cor h => C.V h
  | .ten h => T.V h
  | .jun h => W.V h
noncomputable def fD : Pc4 (Dart N x Y) → ℝ² → ℝ² →L[ℝ] ℝ
  | .cell h => fderiv ℝ (S.G h)
  | .cor h => fderiv ℝ (C.G h)
  | .ten h => fderiv ℝ (T.G h)
  | .jun h => D h

/-- The region `i` at the point `z`, in the triangle `q`. -/
def At (q : Fc R.β R.A a₀) (z : ℝ²) : Pc4 (Dart N x Y) → Prop
  | .cell h =>
    h.q = q ∧ z ∈ cell Q na nb q h.s₁ ∧ ∀ e : Dart N x Y, (e.op M).q ≠ e.q → e.q = q → z ∉ CC e
  | .cor h =>
    h.q = q ∧ z ∈ corridor M Q t na nb h ∧ ∀ e : Dart N x Y, (e.op M).q ≠ e.q → e.q = q → z ∉ CC e
  | .ten h => h.q = q ∧ (h.op M).q ≠ h.q ∧ z ∈ TT h
  | .jun h => h.q = q ∧ z ∈ junction Q t h

/-- The pairs in the regions `i` and `j` agree to first order. -/
def Same (z : ℝ²) (i j : Pc4 (Dart N x Y)) : Prop := fG S C T W i z = fG S C T W j z ∧
    fV S C T W i z = fV S C T W j z ∧ fD S C T D i z = fD S C T D j z

end

variable {M : MeshOK κ K N x Y} {Q t na nb : Dart N x Y → ℝ²} {S C T W : PairFam (Dart N x Y)}
  {D : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ} {TT CC : Dart N x Y → Set ℝ²}

lemma Same.symm {z : ℝ²} {i j : Pc4 (Dart N x Y)}
    (h : Same S C T W D z i j) : Same S C T W D z j i := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
lemma Same.trans {z : ℝ²} {i j k : Pc4 (Dart N x Y)} (h : Same S C T W D z i j)
    (h' : Same S C T W D z j k) : Same S C T W D z i k :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

variable {ε θ : ℝ} {L : Dart N x Y → ℝ} (H : Lines M ε Q t na nb L) (hε : Small κ K ε)
  (hθ : ThinOK κ K θ) (P : Parts M Q t na nb θ S C T W D TT CC)

include P in
/-- Two cells with the same site. -/
lemma cell_eq {h h' : Dart N x Y} (hq : h.q = h'.q) (hs : h.s₁ = h'.s₁)
    (z : ℝ²) : Same S C T W D z (.cell h) (.cell h') := by
  obtain ⟨e1, e2⟩ := P.site_eq h h' hq hs
  exact ⟨congrFun e1 z, congrFun e2 z, congrFun (congrArg (fderiv ℝ) e1) z⟩

include P in lemma jun_tri {h h' : Dart N x Y} (hT : Tri h h')
    (z : ℝ²) : Same S C T W D z (.jun h) (.jun h') := by
  obtain ⟨e1, e2, e3⟩ := P.jun_eq h h' hT
  exact ⟨congrFun e1 z, congrFun e2 z, congrFun e3 z⟩

include P in lemma cor_op {h : Dart N x Y} (hq : (h.op M).q = h.q)
    (z : ℝ²) : Same S C T W D z (.cor (h.op M)) (.cor h) := by
  obtain ⟨e1, e2⟩ := P.strip_op h hq
  exact ⟨congrFun e1 z, congrFun e2 z, congrFun (congrArg (fderiv ℝ) e1) z⟩

include P in lemma ten_op {h : Dart N x Y} (hq : (h.op M).q ≠ h.q)
    (z : ℝ²) : Same S C T W D z (.ten (h.op M)) (.ten h) := by
  obtain ⟨-, -, e1, e2⟩ := P.tent_op h hq
  exact ⟨congrFun e1 z, congrFun e2 z, congrFun (congrArg (fderiv ℝ) e1) z⟩

lemma corner_lines (h : Dart N x Y) :
    la Q na h (Q h) = 0 ∧ lb Q nb h (Q h.nxt) = 0 ∧ lh Q t h (Q h) = 0 := by simp [la, lb, lh]

variable {q : Fc R.β R.A a₀} {z : ℝ²} (hz : z ∈ tri (Y.S q))
  (hs : z ∉ sites N (Y.S q) (qt N x q))

include H hε P hz

lemma cell_cor {h h' : Dart N x Y} (h1 : At M Q t na nb TT CC q z (.cell h))
    (h2 : At M Q t na nb TT CC q z (.cor h')) : Same S C T W D z (.cell h) (.cor h') := by
  obtain ⟨q1, a1, -⟩ := h1
  obtain ⟨rfl, a2, -⟩ := h2
  rcases H.cell_corridor hε (by rw [← q1]; exact h.tr.v.c₁.1) a1 a2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact (P.cell_eq q1 b1 z).trans (Jt.Agr.symm (P.strip_a h' z hz b2.le))
  · exact (P.cell_eq (h' := h'.nxt) q1 b1 z).trans (Jt.Agr.symm (P.strip_b h' z hz b2.ge))

include hs hθ

omit H hε hθ P hz in
lemma not_ends {h : Dart N x Y} (hq : h.q = q) : z ≠ h.s₁ ∧ z ≠ h.s₂ :=
  ⟨fun e ↦ hs (by rw [e, ← hq]; exact h.tr.v.c₁.1), fun e ↦ hs (by rw [e, ← hq]; exact h.tr.v.c₂.1)⟩

lemma cell_ten {h h' : Dart N x Y} (h1 : At M Q t na nb TT CC q z (.cell h))
    (h2 : At M Q t na nb TT CC q z (.ten h')) : Same S C T W D z (.cell h) (.ten h') := by
  obtain ⟨n1, n2⟩ := not_ends hs h2.1
  obtain ⟨q1, a1, a3⟩ := h1
  obtain ⟨rfl, g2, a2⟩ := h2
  have b := (H.tent_regions hε (h := h') (ν := 1) g2 (.inl ⟨rfl, rfl⟩) hθ.nonneg hθ.gap hz
      (P.tent_thin h' g2 z a2)).1 _ (by rw [← q1]; exact h.tr.v.c₁.1) a1
  have c : Same S C T W D z (.ten h') (.cor h') := P.tent_strip h' g2 z hz a2 (a3 h' g2 rfl) n1 n2
  refine Same.trans ?_ c.symm
  rcases b with b | b
  · exact (P.cell_eq q1 b z).trans (Jt.Agr.symm (P.strip_a h' z hz ((a1.2 h' rfl).1 b.symm)))
  · exact (P.cell_eq (h' := h'.nxt) q1 b z).trans
        (Jt.Agr.symm (P.strip_b h' z hz ((a1.2 h' rfl).2 b.symm)))

omit hθ in lemma cell_jun {h h' : Dart N x Y} (h1 : At M Q t na nb TT CC q z (.cell h))
    (h2 : At M Q t na nb TT CC q z (.jun h')) : Same S C T W D z (.cell h) (.jun h') := by
  obtain ⟨q1, a1, a3⟩ := h1
  obtain ⟨rfl, a2⟩ := h2
  obtain ⟨e, b1, b2, b3⟩ := H.cell_junction hε (by rw [← q1]; exact h.tr.v.c₁.1) a1 a2
  have q2 := (tri_q b1).1
  obtain ⟨l1, -, l3⟩ := corner_lines (Q := Q) (t := t) (na := na) (nb := nb) e
  have hz' : z ∈ tri (Y.S e.q) := by rwa [q2]
  have c1 : Same S C T W D z (.jun e) (.cor e) :=
    P.jun_strip e z ((junction_tri b1 z).1 a2) (by rw [b3]; exact l3)
  have c2 : Same S C T W D z (.cor e) (.cell e) := P.strip_a e z hz' (by rw [b3]; exact l1.le)
  exact ((P.jun_tri b1 z).trans (c1.trans (c2.trans (P.cell_eq (q2.trans q1.symm) b2 z)))).symm

omit hθ in lemma cor_cor {h h' : Dart N x Y} (h1 : At M Q t na nb TT CC q z (.cor h))
    (h2 : At M Q t na nb TT CC q z (.cor h')) : Same S C T W D z (.cor h) (.cor h') := by
  obtain ⟨rfl, a1, -⟩ := h1
  obtain ⟨q2, a2, -⟩ := h2
  by_cases n1 : h' = h
  · rw [n1]; exact ⟨rfl, rfl, rfl⟩
  by_cases n2 : h' = h.op M
  · rw [n2] at q2 ⊢
    exact (P.cor_op q2 z).symm
  obtain ⟨e, e', q1, b1, b2, c1, c2, b3⟩ := H.corridor_corridor hε q2 n1 n2 a1 a2
  have step : ∀ {f f' : Dart N x Y}, f'.q = f.q → (f' = f ∨ f' = f.op M) →
      Same S C T W D z (.cor f') (.cor f) := fun {f f'} hq hf ↦ by
    rcases hf with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact P.cor_op hq z
  have key : ∀ {f f' : Dart N x Y}, z ∈ tri (Y.S f.q) → f' = f.nxt → z = Q f' →
      Same S C T W D z (.cor f) (.cor f') := fun {f f'} hf h3 h4 ↦ by
    subst h3
    obtain ⟨l1, -, -⟩ := corner_lines (Q := Q) (t := t) (na := na) (nb := nb) f.nxt
    obtain ⟨-, l2, -⟩ := corner_lines (Q := Q) (t := t) (na := na) (nb := nb) f
    have d1 : Same S C T W D z (.cor f) (.cell f.nxt) := P.strip_b f z hf (by rw [h4]; exact l2.ge)
    have d2 : Same S C T W D z (.cor f.nxt) (.cell f.nxt) :=
      P.strip_a f.nxt z hf (by rw [h4]; exact l1.le)
    exact d1.trans d2.symm
  have q3 : e'.q = e.q := by rcases b3 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  refine (step q1.symm b1).trans (Same.trans ?_ (step (q2.trans (q3.trans q1).symm) b2).symm)
  rcases b3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact key c1.1 h3 h4
  · exact (key c2.1 h3 h4).symm

lemma cor_ten {h h' : Dart N x Y} (h1 : At M Q t na nb TT CC q z (.cor h))
    (h2 : At M Q t na nb TT CC q z (.ten h')) : Same S C T W D z (.cor h) (.ten h') := by
  obtain ⟨n1, n2⟩ := not_ends hs h2.1
  obtain ⟨q1, a1, a3⟩ := h1
  obtain ⟨rfl, g2, a2⟩ := h2
  rcases (H.tent_regions hε (h := h') (ν := 1) g2 (.inl ⟨rfl, rfl⟩) hθ.nonneg hθ.gap hz
      (P.tent_thin h' g2 z a2)).2.1 h q1 a1 with rfl | rfl
  · exact Jt.Agr.symm (P.tent_strip h g2 z hz a2 (a3 h g2 rfl) n1 n2)
  · exact absurd q1 g2

omit hθ in lemma cor_jun {h h' : Dart N x Y} (h1 : At M Q t na nb TT CC q z (.cor h))
    (h2 : At M Q t na nb TT CC q z (.jun h')) : Same S C T W D z (.cor h) (.jun h') := by
  obtain ⟨rfl, a1, a3⟩ := h1
  obtain ⟨q2, a2⟩ := h2
  obtain ⟨e, b1, b2, -, b4⟩ := H.corridor_junction hε q2 a1 a2
  have q3 := (tri_q b1).1
  have c1 : Same S C T W D z (.jun e) (.cor e) := P.jun_strip e z ((junction_tri b1 z).1 a2) b4
  refine (Same.trans ((P.jun_tri b1 z).trans c1) ?_).symm
  rcases b2 with rfl | rfl
  · exact ⟨rfl, rfl, rfl⟩
  · exact (P.cor_op (q2.symm.trans q3.symm) z).symm

omit H hε in lemma ten_ten {h h' : Dart N x Y} (h1 : At M Q t na nb TT CC q z (.ten h))
    (h2 : At M Q t na nb TT CC q z (.ten h')) : Same S C T W D z (.ten h) (.ten h') := by
  obtain ⟨n1, n2⟩ := not_ends hs h1.1
  obtain ⟨rfl, g1, a1⟩ := h1
  obtain ⟨q2, g2, a2⟩ := h2
  by_cases e1 : h' = h
  · rw [e1]; exact ⟨rfl, rfl, rfl⟩
  by_cases e2 : h' = h.op M
  · exact absurd (e2 ▸ q2) g1
  rcases (tents_meet M (h := h) (h' := h') (ν := 1) (ν' := 1) g1 g2 (.inl ⟨rfl, rfl⟩)
      (.inl ⟨rfl, rfl⟩) q2 e1 e2 hθ.nonneg hθ.half hθ.gap hθ.far hz (P.tent_thin h g1 z a1)
      (P.tent_thin h' g2 z a2)).1 with e | e
  exacts [absurd e n1, absurd e n2]

lemma ten_jun {h h' : Dart N x Y} (h1 : At M Q t na nb TT CC q z (.ten h))
    (h2 : At M Q t na nb TT CC q z (.jun h')) : False := by
  obtain ⟨rfl, g1, a1⟩ := h1
  exact (H.tent_regions hε (h := h) (ν := 1) g1 (.inl ⟨rfl, rfl⟩) hθ.nonneg hθ.gap hz
      (P.tent_thin h g1 z a1)).2.2 h' h2.1 h2.2

/-- **The contact in one triangle.** -/
theorem same_q {i j : Pc4 (Dart N x Y)} (h1 : At M Q t na nb TT CC q z i)
    (h2 : At M Q t na nb TT CC q z j) : Same S C T W D z i j := by
  rcases i with h | h | h | h <;> rcases j with h' | h' | h' | h'
  · refine P.cell_eq (h1.1.trans h2.1.symm) (H.cell_cell hε ?_ ?_ h1.2.1 h2.2.1) z
    · rw [← h1.1]; exact h.tr.v.c₁.1
    · rw [← h2.1]; exact h'.tr.v.c₁.1
  · exact cell_cor H hε P hz h1 h2
  · exact cell_ten H hε hθ P hz hs h1 h2
  · exact cell_jun H hε P hz hs h1 h2
  · exact (cell_cor H hε P hz h2 h1).symm
  · exact cor_cor H hε P hz hs h1 h2
  · exact cor_ten H hε hθ P hz hs h1 h2
  · exact cor_jun H hε P hz hs h1 h2
  · exact (cell_ten H hε hθ P hz hs h2 h1).symm
  · exact (cor_ten H hε hθ P hz hs h2 h1).symm
  · exact ten_ten hθ P hz hs h1 h2
  · exact (ten_jun H hε hθ P hz hs h1 h2).elim
  · exact (cell_jun H hε P hz hs h2 h1).symm
  · exact (cor_jun H hε P hz hs h2 h1).symm
  · exact (ten_jun H hε hθ P hz hs h2 h1).elim
  · exact P.jun_tri (H.junction_junction hε (h2.1.trans h1.1.symm) h1.2 h2.2) z

omit hz hs in
/-- **The contact of two regions.** -/
theorem same {z : ℝ²} (hs : ∀ q, z ∉ sites N (Y.S q) (qt N x q))
    {i j : Pc4 (Dart N x Y)} (h1 : z ∈ set M Q t na nb TT CC i)
    (h2 : z ∈ set M Q t na nb TT CC j) : Same S C T W D z i j := by
  -- the region in one of its triangles
  have loc : ∀ i, z ∈ set M Q t na nb TT CC i →
      ∃ q i', z ∈ tri (Y.S q) ∧ At M Q t na nb TT CC q z i' ∧ Same S C T W D z i i' := fun i hi ↦ by
    rcases i with h | h | h | h
    · exact ⟨h.q, .cell h, hi.1.1, ⟨rfl, hi.1, hi.2⟩, rfl, rfl, rfl⟩
    · exact ⟨h.q, .cor h, hi.1.1, ⟨rfl, hi.1, hi.2⟩, rfl, rfl, rfl⟩
    · obtain ⟨g1, a1, a2 | a2⟩ := hi
      · exact ⟨h.q, .ten h, a2, ⟨rfl, g1, a1⟩, rfl, rfl, rfl⟩
      · exact ⟨(h.op M).q, .ten (h.op M), a2, ⟨rfl, by rw [op_op]; exact g1.symm, by
            rw [(P.tent_op h g1).1]; exact a1⟩, (P.ten_op g1 z).symm⟩
    · exact ⟨h.q, .jun h, interior_subset (H.junction_interior hε h hi), ⟨rfl, hi⟩, rfl, rfl, rfl⟩
  obtain ⟨q, i', hz, a1, a2⟩ := loc i h1
  obtain ⟨q', j', hz', b1, b2⟩ := loc j h2
  refine a2.trans (Same.trans ?_ b2.symm)
  by_cases hq : q = q'
  · subst hq
    exact same_q H hε hθ P hz (hs q) a1 b1
  · -- both regions are tents
    obtain ⟨e, e1, e2, u, u0, u1, hu⟩ := two_tri M hq hz hz' (hs q)
    have g1 : (e.op M).q ≠ e.q := by rw [e1, e2]; exact Ne.symm hq
    have hT : z ∈ TT e := (P.tent_closed e g1).2.2 (by rw [hu]; exact P.seg_core e g1 u u0 u1)
    have c1 : At M Q t na nb TT CC q z (.ten e) := ⟨e1, g1, hT⟩
    have c2 : At M Q t na nb TT CC q' z (.ten (e.op M)) :=
      ⟨e2, by rw [op_op]; exact g1.symm, by rw [(P.tent_op e g1).1]; exact hT⟩
    exact (same_q H hε hθ P hz (hs q) a1 c1).trans
      ((P.ten_op g1 z).symm.trans (same_q H hε hθ P hz' (hs q') c2 b1))

omit hz hs hθ in
/-- **The regions cover** the domain. -/
theorem cover {z : ℝ²} (hz : 0 < R.β z) : ∃ i, z ∈ set M Q t na nb TT CC i := by
  obtain ⟨q, hq⟩ : ∃ q, z ∈ tri (Y.S q) := by
    have : z ∈ ⋃ q, tri (Y.S q) := by rw [Y.iUnion_S M.hA M.ha M.ha' M.hβ]; exact hz
    exact mem_iUnion.1 this
  by_cases hc : ∃ e : Dart N x Y, (e.op M).q ≠ e.q ∧ e.q = q ∧ z ∈ CC e
  · obtain ⟨e, g1, rfl, h1⟩ := hc
    exact ⟨.ten e, g1, (P.tent_closed e g1).2.2 h1, .inl hq⟩
  push Not at hc
  rcases H.cover hε hq with ⟨h, -, h1⟩ | ⟨h, rfl, h1⟩ | ⟨s, hs, h1⟩
  · exact ⟨.jun h, h1⟩
  · exact ⟨.cor h, h1, hc⟩
  · obtain ⟨h, rfl, rfl⟩ := site_dart M hs
    exact ⟨.cell h, h1, hc⟩

omit H hε hθ P hz hs in
/-- **Finiteness** of the regions close to a point of the domain. -/
theorem finite_near (M : MeshOK κ K N x Y) (Q t na nb : Dart N x Y → ℝ²)
    (TT CC : Dart N x Y → Set ℝ²) (hJ : ∀ h, junction Q t h ⊆ tri (Y.S h.q))
    {z : ℝ²} (hz : 0 < R.β z) : ∃ U ∈ 𝓝 z, {q | (tri (Y.S q) ∩ U).Nonempty}.Finite ∧
    {i | (set M Q t na nb TT CC i ∩ U).Nonempty}.Finite := by
  obtain ⟨U, hU, hf⟩ := Y.locallyFinite_S M.hA M.ha M.ha' M.hβ hz
  have fq : ∀ q : Fc R.β R.A a₀, {h : Dart N x Y | h.q = q}.Finite := fun q ↦ by
    refine ((sites_finite (N := N) (P := Y.S q) (t := qt N x q)).biUnion (t :=
      fun s ↦ {h : Dart N x Y | h.s₁ = s}) fun s _ ↦ Set.finite_coe_iff.1 (card_dart M s).1).subset
        fun h hh ↦ ?_
    have hh : h.q = q := hh
    exact mem_iUnion₂.2 ⟨h.s₁, by rw [← hh]; exact h.tr.v.c₁.1, rfl⟩
  have f1 : {h : Dart N x Y | (tri (Y.S h.q) ∩ U).Nonempty}.Finite := by
    refine (hf.biUnion fun q _ ↦ fq q).subset fun h hh ↦ mem_iUnion₂.2 ⟨h.q, hh, rfl⟩
  have f2 : {h : Dart N x Y | (tri (Y.S (h.op M).q) ∩ U).Nonempty}.Finite :=
    f1.preimage (f := op M) (opP M).injective.injOn
  refine ⟨U, hU, hf, (((f1.image Pc4.cell).union (f1.image Pc4.cor)).union
    (((f1.union f2).image Pc4.ten).union (f1.image Pc4.jun))).subset ?_⟩
  rintro (h | h | h | h) ⟨w, w1, w2⟩
  · exact .inl (.inl ⟨h, ⟨w, w1.1.1, w2⟩, rfl⟩)
  · exact .inl (.inr ⟨h, ⟨w, w1.1.1, w2⟩, rfl⟩)
  · refine .inr (.inl ⟨h, ?_, rfl⟩)
    rcases w1.2.2 with a | a
    · exact .inl ⟨w, a, w2⟩
    · exact .inr ⟨w, a, w2⟩
  · exact .inr (.inr ⟨h, ⟨w, hJ h w1, w2⟩, rfl⟩)

omit H hε hθ P hz hs in
/-- The domain without the sites. -/
def dom (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord R.β R.A a₀) : Set ℝ² :=
  {z | 0 < R.β z ∧ ∀ q, z ∉ sites N (Y.S q) (qt N x q)}

omit H hε hθ P hz hs in
lemma isOpen_dom (M : MeshOK κ K N x Y) : IsOpen (dom N x Y) := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  obtain ⟨U, hU, hf⟩ := Y.locallyFinite_S M.hA M.ha M.ha' M.hβ hz.1
  have hc : Continuous R.β := by
    refine (LipschitzWith.of_dist_le_mul (K := R.A.toNNReal) fun z w ↦ ?_).continuous
    rw [Real.coe_toNNReal _ M.hA.le, Real.dist_eq, dist_eq_norm]
    exact M.hβ z w
  have h1 : ∀ᶠ y in 𝓝 z, ∀ q ∈ hf.toFinset, y ∉ sites N (Y.S q) (qt N x q) :=
    (Finset.eventually_all _).2 fun q _ ↦ sites_finite.isClosed.isOpen_compl.mem_nhds (hz.2 q)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hz.1), h1, hU] with y y1 y2 y3
  refine ⟨y1, fun q hq ↦ ?_⟩
  exact y2 q (hf.mem_toFinset.2 ⟨y, sites_subset (M.sited q) hq, y3⟩) hq

omit H hε hz hs hθ in
/-- The regions are closed. -/
lemma closed (i : Pc4 (Dart N x Y)) : IsClosed (set M Q t na nb TT CC i) := by
  have hC : ∀ h : Dart N x Y,
      IsClosed {z | ∀ e : Dart N x Y, (e.op M).q ≠ e.q → e.q = h.q → z ∉ CC e} := fun h ↦ by
    simp only [ofPred_forall]
    exact isClosed_iInter fun e ↦
      isClosed_iInter fun g1 ↦ isClosed_iInter fun _ ↦ (P.tent_closed e g1).2.1.isClosed_compl
  rcases i with h | h | h | h
  · exact (show IsClosed (cell Q na nb h.q h.s₁) from isClosed_cell ..).inter (hC h)
  · exact (show IsClosed (corridor M Q t na nb h) from isClosed_corridor ..).inter (hC h)
  · by_cases g1 : (h.op M).q = h.q
    · have : set M Q t na nb TT CC (.ten h) = ∅ := eq_empty_of_forall_notMem fun z hz ↦ hz.1 g1
      rw [this]
      exact isClosed_empty
    · have : set M Q t na nb TT CC (.ten h) = TT h ∩ (tri (Y.S h.q) ∪ tri (Y.S (h.op M).q)) := by
        ext z
        exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨g1, hz⟩⟩
      rw [this]
      exact (P.tent_closed h g1).1.inter ((isClosed_tri _).union (isClosed_tri _))
  · exact isClosed_junction ..

omit hz hs in
/-- **[CM], Section 7.2, "Coverage and traces". The pair is well defined.** In the domain without
the sites there is a pair, which in each region is the one constructed there. The scalar is
differentiable, with the derivative of the region, and the vector is continuous. -/
theorem glue : ∃ (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²), ∀ z ∈ dom N x Y,
    (∃ i, z ∈ set M Q t na nb TT CC i) ∧ (∀ i, z ∈ set M Q t na nb TT CC i → F₁ z = fG S C T W i z ∧
    V₁ z = fV S C T W i z ∧ HasFDerivAt F₁ (fD S C T D i z) z) ∧ ContinuousAt V₁ z := by
  have hU := isOpen_dom M
  have hnear := near_of_finite (S := set M Q t na nb TT CC) hU (fun z hz ↦ by
    obtain ⟨V, hV, -, h1⟩ :=
      finite_near M Q t na nb TT CC (fun h ↦ (H.junction_interior hε h).trans interior_subset) hz.1
    exact ⟨V, hV, h1⟩) (closed P) fun z hz ↦ cover H hε P hz.1
  have hsame : ∀ i j, ∀ z ∈ dom N x Y, z ∈ set M Q t na nb TT CC i → z ∈ set M Q t na nb TT CC j →
      Same S C T W D z i j := fun i j z hz h1 h2 ↦ same H hε hθ P hz.2 h1 h2
  -- the regularity in the regions
  have reg : ∀ i, ∀ z ∈ dom N x Y, z ∈ set M Q t na nb TT CC i →
      HasFDerivWithinAt (fG S C T W i) (fD S C T D i z) (set M Q t na nb TT CC i) z ∧
      ContinuousWithinAt (fV S C T W i) (set M Q t na nb TT CC i) z := fun i z hz h1 ↦ by
    have key : ∀ {f : ℝ² → ℝ} {w : ℝ² → ℝ²} {A : Set ℝ²},
        Jt.Dif f w z → HasFDerivWithinAt f (fderiv ℝ f z) A z ∧ ContinuousWithinAt w A z :=
      fun h ↦ ⟨h.1.hasFDerivAt.hasFDerivWithinAt, h.2.continuousWithinAt⟩
    rcases i with h | h | h | h
    · exact key (P.site_dif h z)
    · exact key (P.strip_dif h z h1.1.1)
    · exact key (P.tent_dif h h1.1 z h1.2.1 (fun e ↦ hz.2 h.q (by rw [e]; exact h.tr.v.c₁.1))
        fun e ↦ hz.2 h.q (by rw [e]; exact h.tr.v.c₂.1))
    · exact P.jun_deriv h z h1
  have PG : Patch (dom N x Y) (set M Q t na nb TT CC) (fG S C T W) (fD S C T D) :=
    { near := hnear
      agree := fun i j z hz h1 h2 ↦ (hsame i j z hz h1 h2).1
      diff := fun i z hz h1 ↦ (reg i z hz h1).1
      agree_D := fun i j z hz h1 h2 ↦ (hsame i j z hz h1 h2).2.2 }
  have PV : Pieces (dom N x Y) (set M Q t na nb TT CC) (fV S C T W) :=
    ⟨hnear, fun i j z hz h1 h2 ↦ (hsame i j z hz h1 h2).2.1⟩
  refine ⟨patch (set M Q t na nb TT CC) (fG S C T W), patch (set M Q t na nb TT CC) (fV S C T W),
    fun z hz ↦ ⟨cover H hε P hz.1, fun i h1 ↦ ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact PG.toPieces.eq hz h1
  · exact PV.eq hz h1
  · exact PG.hasFDerivAt hU hz h1
  · exact PV.continuousAt hU hz fun i h1 ↦ (reg i z hz h1).2

end Parts

end Dyadic.Dart

end Confinement
