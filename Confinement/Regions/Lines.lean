/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.MeshTri
import Confinement.Regions.Axis
import Confinement.Regions.Fan

/-!
# The regions in one affine triangle

[CM], Section 7.2. In an affine triangle `q` we have the junctions, the corridors of the edges, and
for each site `s` the remaining part, which we call the cell of `s`. We define the cell explicitly,
by the position relative to the strips of the edges at `s`, and not as a component of the complement
of the other regions. `Lines` contains the assumptions: the outermost rulings of the strips are
close to the axes of the edges, and those of adjacent edges meet at the corners of the junctions,
which are close to the circumcenters. In each region the corresponding sites are almost the closest
ones (`Tied`).
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

/-- The outermost ruling on the side of the first site. It is `0` at the corner `Q h`, and negative
on the side of the site. -/
noncomputable def la (Q na : Dart N x Y → ℝ²) (h : Dart N x Y) (z : ℝ²) : ℝ := ⟪na h, z - Q h⟫

/-- The outermost ruling on the side of the second site, positive on the side of the site. -/
noncomputable def lb (Q nb : Dart N x Y → ℝ²) (h : Dart N x Y) (z : ℝ²) : ℝ := ⟪nb h, z - Q h.nxt⟫

/-- The distance to the side of the junction, positive in the junction. -/
noncomputable def lh (Q t : Dart N x Y → ℝ²) (h : Dart N x Y) (z : ℝ²) : ℝ := ⟪J (t h), z - Q h⟫

/-- **The geometry of strips and junctions**, up to an error `ε`. -/
structure Lines (M : MeshOK κ K N x Y) (ε : ℝ) (Q t na nb : Dart N x Y → ℝ²)
    (L : Dart N x Y → ℝ) : Prop where
  ε_nonneg : 0 ≤ ε
  L_pos : ∀ h, 0 < L h
  /-- the sides of the junctions -/
  corner : ∀ h, Q h.nxt = Q h + L h • t h
  unit : ∀ h, ‖t h‖ = 1
  near_t : ∀ h, ‖t h - h.dir‖ ≤ ε
  near_a : ∀ h, ‖na h - h.dir‖ ≤ ε
  near_b : ∀ h, ‖nb h - h.dir‖ ≤ ε
  near : ∀ h, ‖Q h - h.z‖ ≤ ε * h.len
  /-- the two outermost rulings of a strip do not meet in the triangle -/
  sep : ∀ h, ∀ z ∈ tri (Y.S h.q), 0 ≤ lb Q nb h z → 0 < la Q na h z
  /-- an artificial edge has one strip -/
  op : ∀ h, (h.op M).q = h.q → ∀ z, la Q na (h.op M) z = -lb Q nb h z

/-- The junction. -/
def junction (Q t : Dart N x Y → ℝ²) (h : Dart N x Y) : Set ℝ² :=
  {z | 0 ≤ lh Q t h z ∧ 0 ≤ lh Q t h.nxt z ∧ 0 ≤ lh Q t h.nxt.nxt z}

/-- The corridor of an edge in the triangle of `h`: the strip, up to the sides of the junctions. -/
def corridor (M : MeshOK κ K N x Y) (Q t na nb : Dart N x Y → ℝ²) (h : Dart N x Y) : Set ℝ² :=
  {z | z ∈ tri (Y.S h.q) ∧ 0 ≤ la Q na h z ∧ lb Q nb h z ≤ 0 ∧ lh Q t h z ≤ 0 ∧
    ((h.op M).q = h.q → lh Q t (h.op M) z ≤ 0)}

/-- The cell of the site `s` in the triangle `q`. -/
def cell (Q na nb : Dart N x Y → ℝ²) (q : Fc R.β R.A a₀) (s : ℝ²) : Set ℝ² :=
  {z | z ∈ tri (Y.S q) ∧
    ∀ h : Dart N x Y, h.q = q → (h.s₁ = s → la Q na h z ≤ 0) ∧ (h.s₂ = s → 0 ≤ lb Q nb h z)}

/-- The site `s` is almost the closest one. -/
def Tied (N : ℕ) (x : Key × ℕ → ℝ) (Y : Coord R.β R.A a₀) (q : Fc R.β R.A a₀)
    (η : ℝ) (z s : ℝ²) : Prop := s ∈ sites N (Y.S q) (qt N x q) ∧
    ∀ v ∈ sites N (Y.S q) (qt N x q), -(η * edgeH (eA q.1) (eB q.1) ^ 2) ≤ gap s v z

/-! ### Darts of a triangle -/

/-- Two sites with a common dual edge in `q` are the sites of a dart. -/
lemma exists_dart (M : MeshOK κ K N x Y) {q : Fc R.β R.A a₀} {s u : ℝ²}
    (hsu : s ≠ u) (hne : (Dual N (Y.S q) (qt N x q) s u).Nonempty) :
    ∃ h : Dart N x Y, h.q = q ∧ ((h.s₁ = s ∧ h.s₂ = u) ∨ (h.s₁ = u ∧ h.s₂ = s)) := by
  have key : ∀ {z w}, Vtx N (Y.S q) (qt N x q) z s u w → ∃ h : Dart N x Y,
      h.q = q ∧ ((h.s₁ = s ∧ h.s₂ = u) ∨ (h.s₁ = u ∧ h.s₂ = s)) := fun {z w} hv ↦ by
    rcases lt_or_gt_of_ne hv.cr_ne with h | h
    · refine ⟨⟨q, z, u, s, w, hv.swap, ?_⟩, rfl, .inr ⟨rfl, rfl⟩⟩
      rw [cr_flip]
      linarith
    · exact ⟨⟨q, z, s, u, w, hv, h⟩, rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨z₁, z₂, hz, -, E₁, E₂⟩ := dual_segment (M.sited q) hsu hne
  rcases E₁ with ⟨w, hw⟩ | ⟨h1, -⟩
  · exact key hw
  rcases E₂ with ⟨w, hw⟩ | ⟨h2, -⟩
  · exact key hw
  · exact absurd (h1.trans h2.symm) hz

/-- A circumcenter in `q` belongs to a dart. -/
lemma exists_dart_vtx {q : Fc R.β R.A a₀} {z s u w : ℝ²}
    (hv : Vtx N (Y.S q) (qt N x q) z s u w) : ∃ h : Dart N x Y, h.q = q ∧ h.z = z := by
  rcases lt_or_gt_of_ne hv.cr_ne with h | h
  · refine ⟨⟨q, z, u, s, w, hv.swap, ?_⟩, rfl, rfl⟩
    rw [cr_flip]
    linarith
  · exact ⟨⟨q, z, s, u, w, hv, h⟩, rfl, rfl⟩

lemma op_q (M : MeshOK κ K N x Y) {h : Dart N x Y}
    (hq : (h.op M).q = h.q) : ((h.op M).op M).q = (h.op M).q := by rw [op_op, hq]

/-! ### Estimates -/

section

variable {M : MeshOK κ K N x Y} {ε : ℝ} {Q t na nb : Dart N x Y → ℝ²} {L : Dart N x Y → ℝ}
  (H : Lines M ε Q t na nb L) (hε : ε ≤ 1)

/-- The coordinates relative to the axis of the edge. -/
noncomputable def co₁ (h : Dart N x Y) (z : ℝ²) : ℝ := ⟪h.dir, z - h.z⟫
noncomputable def co₂ (h : Dart N x Y) (z : ℝ²) : ℝ := ⟪J h.dir, z - h.z⟫

lemma dist_center (M : MeshOK κ K N x Y) (h : Dart N x Y) {z : ℝ²}
    (hz : z ∈ tri (Y.S h.q)) : ‖z - h.z‖ ≤ K * h.len := by
  rw [← dist_eq_norm]
  exact M.diam h.q _ hz _ h.tr.v.mem

lemma perturb {m d v w : ℝ²} {ε A : ℝ} (h1 : ‖m - d‖ ≤ ε) (h2 : ‖v - w‖ ≤ ε * A) (hd : ‖d‖ = 1)
    {B : ℝ} (h3 : ‖v‖ ≤ B) (hε : 0 ≤ ε) : |⟪m, v⟫ - ⟪d, w⟫| ≤ ε * (B + A) := by
  have e : ⟪m, v⟫ - ⟪d, w⟫ = ⟪m - d, v⟫ + ⟪d, v - w⟫ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [e]
  calc _ ≤ |⟪m - d, v⟫| + |⟪d, v - w⟫| := abs_add_le _ _
    _ ≤ ‖m - d‖ * ‖v‖ + ‖d‖ * ‖v - w‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ε * B + 1 * (ε * A) := by
      rw [hd]
      gcongr
    _ = _ := by ring

lemma J_sub (a b : ℝ²) : J a - J b = J (a - b) := by
  ext i
  fin_cases i <;> simp [J]
  ring

include H hε

/-- The three lines are close to the axes. -/
lemma Lines.close (h : Dart N x Y) {z : ℝ²}
    (hz : z ∈ tri (Y.S h.q)) : |la Q na h z - h.co₁ z| ≤ 3 * K * ε * h.len ∧
    |lb Q nb h z - h.co₁ z| ≤ 3 * K * ε * h.len ∧ |lh Q t h z - h.co₂ z| ≤ 3 * K * ε * h.len := by
  have hK := M.one_le
  have hl := h.len_pos
  have h0 := dist_center M h hz
  have hd := (h.dir_spec M).2.1
  have hε0 := H.ε_nonneg
  have key : ∀ (Q' m d : ℝ²), ‖Q' - h.z‖ ≤ ε * h.len → ‖m - d‖ ≤ ε → ‖d‖ = 1 →
      |⟪m, z - Q'⟫ - ⟪d, z - h.z⟫| ≤ 3 * K * ε * h.len := by
    intro Q' m d a1 a2 a3
    have b1 : ‖z - Q'‖ ≤ K * h.len + ε * h.len := by
      rw [show z - Q' = (z - h.z) - (Q' - h.z) by abel]
      exact (norm_sub_le _ _).trans (add_le_add h0 a1)
    have b2 : ‖(z - Q') - (z - h.z)‖ ≤ ε * h.len := by
      rwa [show (z - Q') - (z - h.z) = -(Q' - h.z) by abel, norm_neg]
    refine (perturb a2 b2 a3 b1 hε0).trans ?_
    have b3 : ε * h.len ≤ K * h.len := by gcongr; linarith
    have b4 : h.len ≤ K * h.len := le_mul_of_one_le_left hl.le hK
    calc ε * (K * h.len + ε * h.len + h.len) ≤ ε * (K * h.len + K * h.len + K * h.len) := by gcongr
      _ = _ := by ring
  refine ⟨key _ _ _ (H.near h) (H.near_a h) hd, key _ _ _ (H.near h.nxt) (H.near_b h) hd,
    key _ _ _ (H.near h) ?_ ?_⟩
  · rw [J_sub, Confinement.norm_J]
    exact H.near_t h
  · rw [Confinement.norm_J, hd]

omit H hε in
/-- The functions `gap` in these coordinates. -/
lemma gap_co (M : MeshOK κ K N x Y) (h : Dart N x Y)
    (z : ℝ²) : gap h.s₁ h.s₂ z = -(2 * ‖h.vec‖ * h.co₁ z) ∧ gap h.s₁ h.s₃ z =
    -(2 * (h.co₁ z * ⟪h.dir, h.s₃ - h.s₁⟫ + h.co₂ z * ⟪J h.dir, h.s₃ - h.s₁⟫)) := by
  obtain ⟨-, hd, hv⟩ := h.dir_spec M
  obtain ⟨g2, g3⟩ := h.tr.v.gap_eq
  have h1 := gap_add h.s₁ h.s₂ h.z (z - h.z)
  have h2 := gap_add h.s₁ h.s₃ h.z (z - h.z)
  rw [add_sub_cancel, g2] at h1
  rw [add_sub_cancel, g3] at h2
  have hu : h.dir 0 ^ 2 + h.dir 1 ^ 2 = 1 := Fan.sq_of_norm hd
  constructor
  · rw [h1, co₁]
    change 0 - 2 * ⟪z - h.z, h.vec⟫ = _
    nth_rw 1 [← hv]
    rw [real_inner_smul_right, real_inner_comm]
    ring
  · rw [h2, co₁, co₂]
    simp only [inner_two, J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination 2 * ((z - h.z) 0 * (h.s₃ - h.s₁) 0 + (z - h.z) 1 * (h.s₃ - h.s₁) 1) * hu

omit H hε in lemma vec_le (M : MeshOK κ K N x Y)
    (h : Dart N x Y) : ‖h.vec‖ ≤ K * h.len ∧ |⟪h.dir, h.s₃ - h.s₁⟫| ≤ K * h.len ∧
    0 < ⟪J h.dir, h.s₃ - h.s₁⟫ ∧ ⟪J h.dir, h.s₃ - h.s₁⟫ ≤ K * h.len := by
  obtain ⟨hv, hd, -⟩ := h.dir_spec M
  have h3 : ‖h.s₃ - h.s₁‖ ≤ K * h.len := by
    rw [← dist_eq_norm]
    exact M.diam h.q _ (sites_subset (M.sited _) h.tr.v.c₃.1) _ (mem_T₁ h M)
  refine ⟨h.edge_le M, ?_, ?_, ?_⟩
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hd, one_mul]
  · have h4 := h.tr.or
    rw [cr_eq] at h4
    have h5 : J h.dir = ‖h.vec‖⁻¹ • J (h.s₂ - h.s₁) := by
      rw [dir, vec]
      ext i
      fin_cases i <;> simp [J]
      ring
    rw [h5, real_inner_smul_left]
    positivity
  · refine (real_inner_le_norm _ _).trans ?_
    rwa [Confinement.norm_J, hd, one_mul]

/-- The error in the functions `gap`. -/
lemma Lines.gap_near (h : Dart N x Y) {z : ℝ²} (hz : z ∈ tri (Y.S h.q)) :
    (0 ≤ la Q na h z → gap h.s₁ h.s₂ z ≤ 6 * K ^ 2 * ε * h.len ^ 2) ∧
    (la Q na h z ≤ 0 → -(6 * K ^ 2 * ε * h.len ^ 2) ≤ gap h.s₁ h.s₂ z) ∧
    (0 ≤ lb Q nb h z → gap h.s₁ h.s₂ z ≤ 6 * K ^ 2 * ε * h.len ^ 2) ∧
    (lb Q nb h z ≤ 0 → -(6 * K ^ 2 * ε * h.len ^ 2) ≤ gap h.s₁ h.s₂ z) := by
  have hK := M.one_le
  have hl := h.len_pos
  have hε0 := H.ε_nonneg
  obtain ⟨c1, c2, -⟩ := H.close hε h hz
  have hv := (vec_le M h).1
  have hv0 := norm_nonneg h.vec
  rw [(gap_co M h z).1]
  obtain ⟨E, hE⟩ : ∃ E, E = 3 * K * ε * h.len := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have e1 : 6 * K ^ 2 * ε * h.len ^ 2 = 2 * (K * h.len) * E := by rw [hE]; ring
  rw [← hE] at c1 c2
  rw [e1]
  have c1 := abs_le.1 c1
  have c2 := abs_le.1 c2
  have up : -E ≤ h.co₁ z → -(2 * ‖h.vec‖ * h.co₁ z) ≤ 2 * (K * h.len) * E := fun a ↦ by
    have := mul_le_mul_of_nonneg_left a hv0
    have := mul_le_mul_of_nonneg_right hv hE0
    linarith
  have dn : h.co₁ z ≤ E → -(2 * (K * h.len) * E) ≤ -(2 * ‖h.vec‖ * h.co₁ z) := fun a ↦ by
    have := mul_le_mul_of_nonneg_left a hv0
    have := mul_le_mul_of_nonneg_right hv hE0
    linarith
  exact ⟨fun a ↦ up (by linarith), fun a ↦ dn (by linarith), fun a ↦ up (by linarith),
    fun a ↦ dn (by linarith)⟩

/-- Between the two rulings the sign of the distance to the side of the junction is related to the
third site. -/
lemma Lines.gap_third (h : Dart N x Y) {z : ℝ²} (hz : z ∈ tri (Y.S h.q)) (h1 : 0 ≤ la Q na h z)
    (h2 : lb Q nb h z ≤ 0) : (lh Q t h z ≤ 0 → -(12 * K ^ 2 * ε * h.len ^ 2) ≤ gap h.s₁ h.s₃ z) ∧
    (0 ≤ lh Q t h z → gap h.s₁ h.s₃ z ≤ 12 * K ^ 2 * ε * h.len ^ 2) := by
  have hK := M.one_le
  have hl := h.len_pos
  have hε0 := H.ε_nonneg
  obtain ⟨c1, c2, c3⟩ := H.close hε h hz
  obtain ⟨-, v1, v2, v3⟩ := vec_le M h
  rw [(gap_co M h z).2]
  obtain ⟨E, hE⟩ : ∃ E, E = 3 * K * ε * h.len := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have e1 : 12 * K ^ 2 * ε * h.len ^ 2 = 2 * (E * (K * h.len) + E * (K * h.len)) := by rw [hE]; ring
  rw [← hE] at c1 c2 c3
  rw [e1]
  have c1 := abs_le.1 c1
  have c2 := abs_le.1 c2
  have c3 := abs_le.1 c3
  have p1 : |h.co₁ z * ⟪h.dir, h.s₃ - h.s₁⟫| ≤ E * (K * h.len) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) v1 (abs_nonneg _) hE0
  have p1 := abs_le.1 p1
  have p2 := mul_le_mul_of_nonneg_left v3 hE0
  constructor
  · intro h3
    have := mul_le_mul_of_nonneg_right (by linarith : h.co₂ z ≤ E) v2.le
    linarith
  · intro h3
    have := mul_le_mul_of_nonneg_right (by linarith : -E ≤ h.co₂ z) v2.le
    linarith

end

/-! ### The sites of a region are almost the closest ones -/

section

variable {M : MeshOK κ K N x Y} {ε : ℝ} {Q t na nb : Dart N x Y → ℝ²} {L : Dart N x Y → ℝ}
  (H : Lines M ε Q t na nb L) (hε : ε ≤ 1)

/-- The constant in the estimates. -/
noncomputable def tC (κ K : ℝ) : ℝ := 60 * K ^ 6 / κ ^ 2

include H hε

omit hε in
/-- The corridor of an artificial edge does not depend on the orientation. -/
lemma Lines.corridor_op {h : Dart N x Y} (hq : (h.op M).q = h.q) {z : ℝ²}
    (hz : z ∈ corridor M Q t na nb h) : z ∈ corridor M Q t na nb (h.op M) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hz
  have b1 := H.op h hq z
  have b2 := H.op (h.op M) (op_q M hq) z
  rw [op_op] at b2
  refine ⟨by rwa [hq], by rw [b1]; linarith, by linarith, a5 hq, fun _ ↦ by rwa [op_op]⟩

omit hε H in
lemma kap_le (M : MeshOK κ K N x Y) (h : Dart N x Y) : κ ≤ K ^ 2 := by
  have hl := h.len_pos
  have h1 := (mul_le_mul_of_nonneg_left (h.edge_le M) (by linarith [M.one_le] : 0 ≤ K))
  have h2 := h.edge_ge M
  have h3 : κ * h.len ≤ K ^ 2 * h.len := by
    calc _ ≤ _ := h2
      _ ≤ _ := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 hl

/-- In a corridor. -/
lemma Lines.tied_corridor {h : Dart N x Y} {z : ℝ²} (hz : z ∈ corridor M Q t na nb h) :
    Tied N x Y h.q (tC κ K * ε) z h.s₁ ∧ Tied N x Y h.q (tC κ K * ε) z h.s₂ := by
  have hK := M.one_le
  have hκ := M.κ_pos
  have hl := h.len_pos
  have hε0 := H.ε_nonneg
  obtain ⟨a1, a2, a3, a4, a5⟩ := hz
  obtain ⟨g1, -, -, g4⟩ := H.gap_near hε h a1
  have g1 := g1 a2
  have g4 := g4 a3
  have g3 := (H.gap_third hε h a1 a2 a3).1 a4
  obtain ⟨η, hη⟩ : ∃ η, η = 18 * K ^ 2 * ε * h.len ^ 2 := ⟨_, rfl⟩
  have hu : 0 ≤ K ^ 2 * ε * h.len ^ 2 := by positivity
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hs := M.sited h.q
  have key := fun v hv ↦ gap_of_strip hs (M.diam h.q) (mul_pos (by linarith) hl) h.tr a1 hη0
      (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (fun z' s₄ T' ↦ by
    have e1 : h.op M = ⟨h.q, z', h.s₂, h.s₁, s₄, T'⟩ := unique M (h.op_spec M).1 (h.op_spec M).2.1
    have hq : (h.op M).q = h.q := by rw [e1]
    have b0 := H.corridor_op hq ⟨a1, a2, a3, a4, a5⟩
    have b1 := (H.gap_third hε (h.op M) b0.1 b0.2.1 b0.2.2.1).1 b0.2.2.2.1
    rw [e1] at b1
    change -(12 * K ^ 2 * ε * h.len ^ 2) ≤ gap h.s₂ s₄ z at b1
    have b2 : gap h.s₁ s₄ z = gap h.s₁ h.s₂ z + gap h.s₂ s₄ z := by
      simp only [gap]
      ring
    linarith) (v := v) hv
  have e2 : η * (3 * (K * edgeH (eA h.q.1) (eB h.q.1)) ^ 4 /
      (κ * edgeH (eA h.q.1) (eB h.q.1) ^ 2) ^ 2) = 54 * K ^ 6 / κ ^ 2 * ε * h.len ^ 2 := by
    have : 0 < edgeH (eA h.q.1) (eB h.q.1) := hl
    rw [hη, len]
    field_simp
    ring
  have hk := kap_le M h
  have h6 : 6 * K ^ 2 ≤ 6 * K ^ 6 / κ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc 6 * K ^ 2 * κ ^ 2 ≤ 6 * K ^ 2 * (K ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have e3 : tC κ K = 54 * K ^ 6 / κ ^ 2 + 6 * K ^ 6 / κ ^ 2 := by rw [tC]; ring
  have h7 :
      54 * K ^ 6 / κ ^ 2 * ε * h.len ^ 2 + 6 * K ^ 2 * ε * h.len ^ 2 ≤ tC κ K * ε * h.len ^ 2 := by
    rw [e3, ← add_mul, ← add_mul]
    gcongr
  refine ⟨⟨h.tr.v.c₁.1, fun v hv ↦ ?_⟩, ⟨h.tr.v.c₂.1, fun v hv ↦ ?_⟩⟩
  · have := key v hv
    rw [e2] at this
    change -(tC κ K * ε * h.len ^ 2) ≤ _
    linarith
  · have := key v hv
    rw [e2] at this
    change -(tC κ K * ε * h.len ^ 2) ≤ _
    have b2 : gap h.s₂ v z = gap h.s₁ v z - gap h.s₁ h.s₂ z := by
      simp only [gap]
      ring
    linarith

/-- In a cell. -/
lemma Lines.tied_cell {q : Fc R.β R.A a₀} {s z : ℝ²} (hs : s ∈ sites N (Y.S q) (qt N x q))
    (hz : z ∈ cell Q na nb q s) : Tied N x Y q (tC κ K * ε) z s := by
  have hK := M.one_le
  have hκ := M.κ_pos
  have hε0 := H.ε_nonneg
  have hl : 0 < edgeH (eA q.1) (eB q.1) := edgeH_e_pos q.1
  obtain ⟨hz1, hz2⟩ := hz
  refine ⟨hs, fun v hv ↦ ?_⟩
  have key := gap_of_neighbors (M.sited q) (M.diam q) (by positivity) hs hz1 (η :=
      6 * K ^ 2 * ε * edgeH (eA q.1) (eB q.1) ^ 2) (by positivity) (fun u hu hne ↦ by
      obtain ⟨h, hq, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := exists_dart M hu.symm hne
      · have h1 := (H.gap_near hε h (by rwa [hq])).2.1 ((hz2 h hq).1 e1)
        rwa [e1, e2, len, hq] at h1
      · have h1 := (H.gap_near hε h (by rwa [hq])).2.2.1 ((hz2 h hq).2 e2)
        rw [e1, e2, len, hq] at h1
        have h2 : gap s u z = -gap u s z := by
          simp only [gap]
          ring
        linarith) hv
  have e2 : 6 * K ^ 2 * ε * edgeH (eA q.1) (eB q.1) ^ 2 * ((K * edgeH (eA q.1) (eB q.1)) ^ 4 / (κ *
      edgeH (eA q.1) (eB q.1) ^ 2) ^ 2) = 6 * K ^ 6 / κ ^ 2 * ε * edgeH (eA q.1) (eB q.1) ^ 2 := by
    field_simp
  rw [e2] at key
  have h3 : 6 * K ^ 6 / κ ^ 2 ≤ tC κ K := by
    rw [tC]
    gcongr
    norm_num
  have h4 : 6 * K ^ 6 / κ ^ 2 * ε * edgeH (eA q.1) (eB q.1) ^ 2 ≤
      tC κ K * ε * edgeH (eA q.1) (eB q.1) ^ 2 := by gcongr
  linarith

end

end Dyadic.Dart

end Confinement
