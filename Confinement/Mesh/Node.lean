/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# Exact pairs from links

[CM], Section 4.2. Two points with values `(G, Z)` are *linked* if `ΔZ · Δq = (ΔG)²`. An affine
pair on a triangle is exact if the three pairs of vertices are linked. For the reference pair
`F = 0`, `V(q) = q` at the vertices of an acute triangulation we give the values at the
circumcenters, and two nodes for each edge, one on each side.

The edge has the endpoints `uE s = (±1, 0)`, the adjacent circumcenters are `uC ρ σ = (0, ±ρ σ)`,
and the nodes are `uM w σ = (0, ±w σ)`. Here `s` and `σ` are signs, `true` stands for `+`.
-/

open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The points `q`, `q'` with the values `(G, Z)`, `(G', Z')` are linked. -/
def Linked (q : ℝ²) (G : ℝ) (Z : ℝ²) (q' : ℝ²) (G' : ℝ) (Z' : ℝ²) : Prop :=
  ⟪Z' - Z, q' - q⟫ = (G' - G) ^ 2

lemma Linked.symm {q q' Z Z' : ℝ²} {G G' : ℝ}
    (h : Linked q G Z q' G' Z') : Linked q' G' Z' q G Z := by
  rw [Linked] at h ⊢
  rw [← neg_sub Z' Z, ← neg_sub q' q, inner_neg_neg, h]
  ring

lemma Linked.refl (q : ℝ²) (G : ℝ) (Z : ℝ²) : Linked q G Z q G Z := by simp [Linked]

/-- An affine pair with linear parts `g`, `A` is exact if it is exact along two independent sides
`a`, `b` of a triangle and along the third side. -/
theorem exact_of_linked (g : ℝ² →L[ℝ] ℝ) (A : ℝ² →L[ℝ] ℝ²) {a b : ℝ²}
    (hab : LinearIndependent ℝ ![a, b]) (ha : ⟪A a, a⟫ = g a ^ 2) (hb : ⟪A b, b⟫ = g b ^ 2)
    (hc : ⟪A (b - a), b - a⟫ = g (b - a) ^ 2) (d : ℝ²) : ⟪A d, d⟫ = g d ^ 2 := by
  have hd : d ∈ Submodule.span ℝ (Set.range ![a, b]) := by
    rw [hab.span_eq_top_of_card_eq_finrank (by simp)]
    trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hd
  obtain ⟨s, t, rfl⟩ := hd
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul] at hc ⊢
  linear_combination (s ^ 2 + s * t) * ha + (t ^ 2 + s * t) * hb - s * t * hc

/-- The reference values at a circumcenter `c`: the height is the circumradius. -/
theorem linked_center {q c : ℝ²} {R : ℝ} (h : ‖c - q‖ = R) : Linked q 0 q c R c := by
  rw [Linked, real_inner_self_eq_norm_sq, h, sub_zero]

/-- The center is a nondegenerate solution: the homogeneous linearized problem has only the trivial
solution. Here `q₁, q₂, q₃` are the vertices of the triangle relative to the center. -/
theorem center_nondegenerate {R : ℝ} (hR : R ≠ 0) {q₁ q₂ q₃ : ℝ²}
    (hq : LinearIndependent ℝ ![q₂ - q₁, q₃ - q₁]) {G' : ℝ} {Z' : ℝ²}
    (E₁ : ⟪Z', q₁⟫ = -(2 * R * G')) (E₂ : ⟪Z', q₂⟫ = -(2 * R * G'))
    (E₃ : ⟪Z', q₃⟫ = -(2 * R * G')) : G' = 0 ∧ Z' = 0 := by
  have hZ : Z' = 0 := by
    have hd : Z' ∈ Submodule.span ℝ (Set.range ![q₂ - q₁, q₃ - q₁]) := by
      rw [hq.span_eq_top_of_card_eq_finrank (by simp)]
      trivial
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Submodule.mem_span_pair] at hd
    obtain ⟨s, t, h⟩ := hd
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rewrite 2 [← h]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right,
      inner_sub_right, E₁, E₂, E₃]
    ring
  rw [hZ, inner_zero_left] at E₁
  refine ⟨?_, hZ⟩
  have h : R * G' = 0 := by linarith
  exact (mul_eq_zero.1 h).resolve_left hR

/-! ### The nodes of the reference pair -/

/-- The sign. -/
def bs (b : Bool) : ℝ := if b then 1 else -1

lemma bs_sq (b : Bool) : bs b * bs b = 1 := by cases b <;> norm_num [bs]

lemma bs_not (b : Bool) : bs (!b) = -bs b := by cases b <;> norm_num [bs]

lemma bs_abs (b : Bool) : |bs b| = 1 := by cases b <;> norm_num [bs]

/-- The endpoints of the edge. -/
noncomputable def uE (s : Bool) : ℝ² := !₂[bs s, 0]

/-- The centers on the two sides. -/
noncomputable def uC (ρ : Bool → ℝ) (σ : Bool) : ℝ² := !₂[0, bs σ * ρ σ]

/-- The nodes on the two sides. -/
noncomputable def uM (w : Bool → ℝ) (σ : Bool) : ℝ² := !₂[0, bs σ * w σ]

/-- The heights at the two centers, for the reference pair. -/
noncomputable def uR (ρ : Bool → ℝ) (σ : Bool) : ℝ := √(1 + ρ σ ^ 2)

/-- The distances of the nodes from the edge, for the reference pair. -/
noncomputable def uW (ρ : Bool → ℝ) (σ : Bool) : ℝ := 2 * ρ σ / (uR ρ σ + 1)

section Node

variable {ρ : Bool → ℝ}

lemma uR_sq (ρ : Bool → ℝ) (σ : Bool) : uR ρ σ ^ 2 = 1 + ρ σ ^ 2 := Real.sq_sqrt (by positivity)

lemma one_lt_uR (hρ : ∀ σ, 0 < ρ σ) (σ : Bool) : 1 < uR ρ σ := by
  have := hρ σ
  exact Real.lt_sqrt_of_sq_lt (by nlinarith)

lemma uW_pos (hρ : ∀ σ, 0 < ρ σ) (σ : Bool) : 0 < uW ρ σ := by
  have := hρ σ
  have := one_lt_uR hρ σ
  rw [uW]
  positivity

lemma uW_lt (hρ : ∀ σ, 0 < ρ σ) (σ : Bool) : uW ρ σ < ρ σ := by
  have h1 := hρ σ
  have h2 := one_lt_uR hρ σ
  rw [uW, div_lt_iff₀ (by linarith)]
  nlinarith

/-- The link between the node and the center. -/
lemma uW_eq (hρ : ∀ σ, 0 < ρ σ) (σ : Bool) : ρ σ * (ρ σ - uW ρ σ) = (uR ρ σ - 1) ^ 2 := by
  have h2 := one_lt_uR hρ σ
  have h3 : uW ρ σ * (uR ρ σ + 1) = 2 * ρ σ := div_mul_cancel₀ _ (by linarith)
  refine mul_right_cancel₀ (by linarith : uR ρ σ + 1 ≠ 0) ?_
  linear_combination -ρ σ * h3 - (uR ρ σ - 1) * uR_sq ρ σ

/-- **The links of two nodes** `M σ`: to the endpoints `q (.inl s)`, to the centers `q (.inr σ)`,
and to each other. -/
structure NodeLinks (q : Bool ⊕ Bool → ℝ²) (F : Bool ⊕ Bool → ℝ) (V : Bool ⊕ Bool → ℝ²)
    (M : Bool → ℝ²) (G : Bool → ℝ) (Z : Bool → ℝ²) : Prop where
  ends : ∀ σ s, Linked (q (.inl s)) (F (.inl s)) (V (.inl s)) (M σ) (G σ) (Z σ)
  center : ∀ σ, Linked (q (.inr σ)) (F (.inr σ)) (V (.inr σ)) (M σ) (G σ) (Z σ)
  mid : Linked (M false) (G false) (Z false) (M true) (G true) (Z true)

/-- The four neighbors of the nodes, in the coordinates of the edge: the endpoints and the centers.
-/
noncomputable def nb (ρ : Bool → ℝ) : Bool ⊕ Bool → ℝ² := Sum.elim uE (uC ρ)

/-- The heights of the four neighbors for the reference pair. -/
noncomputable def nbG (ρ : Bool → ℝ) : Bool ⊕ Bool → ℝ := Sum.elim (fun _ ↦ 0) (uR ρ)

lemma linked_two {q Z q' Z' : ℝ²} {G G' : ℝ} : Linked q G Z q' G' Z' ↔
    (Z' 0 - Z 0) * (q' 0 - q 0) + (Z' 1 - Z 1) * (q' 1 - q 1) = (G' - G) ^ 2 := by
  simp only [Linked, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply,
    conj_trivial]
  rw [mul_comm (q' 0 - q 0), mul_comm (q' 1 - q 1)]

/-- For the reference pair the nodes have the height `1` and the vector `0`. -/
theorem node_linked (hρ : ∀ σ, 0 < ρ σ) :
    NodeLinks (nb ρ) (nbG ρ) (nb ρ) (uM (uW ρ)) (fun _ ↦ 1) fun _ ↦ 0 := by
  refine ⟨fun σ s ↦ linked_two.2 ?_, fun σ ↦ linked_two.2 ?_, linked_two.2 ?_⟩
  · simp [nb, nbG, uE, uM, bs_sq]
  · simp only [nb, nbG, uC, uM, Sum.elim_inr, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination uW_eq hρ σ + ρ σ * (ρ σ - uW ρ σ) * bs_sq σ
  · simp

/-- The nodes are a nondegenerate solution: the homogeneous linearized problem has only the trivial
solution. The two nodes have the same height. -/
theorem node_nondegenerate {w : Bool → ℝ} (hρ : ∀ σ, 0 < ρ σ) (hw : ∀ σ, 0 < w σ) {w' : Bool → ℝ}
    {G' : ℝ} {Z' : Bool → ℝ²}
    (E₁ : ∀ σ s, Z' σ 0 * -bs s + Z' σ 1 * (bs σ * w σ) = 2 * G')
    (E₂ : ∀ σ, Z' σ 1 * (bs σ * w σ - bs σ * ρ σ) - ρ σ * w' σ = 2 * (1 - uR ρ σ) * G')
    (E₃ : (Z' true 1 - Z' false 1) * (w true + w false) = 0) : w' = 0 ∧ G' = 0 ∧ Z' = 0 := by
  have a1 := E₁ true true
  have a2 := E₁ true false
  have a3 := E₁ false true
  have a4 := E₁ false false
  have b1 := E₂ true
  have b2 := E₂ false
  simp only [bs, ite_true, Bool.false_eq_true, ite_false] at a1 a2 a3 a4 b1 b2
  have p1 := hw true
  have p2 := hw false
  have c1 : Z' true 0 = 0 := by linarith
  have c2 : Z' false 0 = 0 := by linarith
  have c3 : Z' true 1 = Z' false 1 := by
    have := (mul_eq_zero.1 E₃).resolve_right (by positivity)
    linarith
  have c4 : Z' false 1 = 0 := by
    have : Z' false 1 * (w true + w false) = 0 := by
      rw [c3] at a1
      linarith
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  rw [c4] at c3
  have c5 : G' = 0 := by
    rw [c1, c3] at a1
    linarith
  rw [c3, c5] at b1
  rw [c4, c5] at b2
  have c6 : w' true = 0 := (mul_eq_zero.1 (by linarith : ρ true * w' true = 0)).resolve_left
    (hρ true).ne'
  have c7 : w' false = 0 := (mul_eq_zero.1 (by linarith : ρ false * w' false = 0)).resolve_left
    (hρ false).ne'
  refine ⟨funext fun σ ↦ by cases σ; exacts [c7, c6], c5, funext fun σ ↦ ?_⟩
  ext i
  cases σ <;> fin_cases i
  exacts [c2, c4, c1, c3]

end Node

/-! ### The six triangles at an edge

The triangles are indexed by the side `σ` of the edge and by an element of `Option Bool`. The
triangle `some s` has as vertices the endpoint `s`, and the node and the center on the side `σ`. The
triangle `none` has as vertices an endpoint and the two nodes; we take the endpoint `σ`, so that
there are two of these triangles as well. -/

/-- The vertices of the six triangles, or the values at the vertices, from the data `e` at the
endpoints, `m` at the nodes, `c` at the centers. -/
def face {E : Type*} (e m c : Bool → E) (σ : Bool) : Option Bool → Fin 3 → E
  | some s => ![e s, m σ, c σ]
  | none => ![e σ, m true, m false]

lemma face_map {E E' : Type*} (f : E → E') (e m c : Bool → E) (σ : Bool) (o : Option Bool)
    (k : Fin 3) :
    f (face e m c σ o k) = face (fun s ↦ f (e s)) (fun s ↦ f (m s)) (fun s ↦ f (c s)) σ o k := by
  cases o <;> fin_cases k <;> rfl

/-- A relation at all vertices. -/
lemma face_rel {E E' : Type*} {r : E → E' → Prop} {e m c : Bool → E} {e' m' c' : Bool → E'}
    (he : ∀ s, r (e s) (e' s)) (hm : ∀ s, r (m s) (m' s)) (hc : ∀ s, r (c s) (c' s)) (σ : Bool)
    (o : Option Bool) (k : Fin 3) : r (face e m c σ o k) (face e' m' c' σ o k) := by
  cases o <;> fin_cases k
  exacts [he _, hm _, hm _, he _, hm _, hc _]

/-- If all links are present, then the vertices of each triangle are linked. -/
lemma NodeLinks.face {q : Bool ⊕ Bool → ℝ²} {F : Bool ⊕ Bool → ℝ} {V : Bool ⊕ Bool → ℝ²}
    {M : Bool → ℝ²} {G : Bool → ℝ} {Z : Bool → ℝ²} (h : NodeLinks q F V M G Z)
    (hc : ∀ s σ, Linked (q (.inl s)) (F (.inl s)) (V (.inl s)) (q (.inr σ)) (F (.inr σ))
      (V (.inr σ))) (σ : Bool) (o : Option Bool) (i j : Fin 3) :
    Linked (face (fun s ↦ q (.inl s)) M (fun s ↦ q (.inr s)) σ o i)
      (face (fun s ↦ F (.inl s)) G (fun s ↦ F (.inr s)) σ o i)
      (face (fun s ↦ V (.inl s)) Z (fun s ↦ V (.inr s)) σ o i)
      (face (fun s ↦ q (.inl s)) M (fun s ↦ q (.inr s)) σ o j)
      (face (fun s ↦ F (.inl s)) G (fun s ↦ F (.inr s)) σ o j)
      (face (fun s ↦ V (.inl s)) Z (fun s ↦ V (.inr s)) σ o j) := by
  rcases o with _ | s <;> fin_cases i <;> fin_cases j
  exacts [.refl _ _ _, h.ends _ _, h.ends _ _, (h.ends _ _).symm, .refl _ _ _, h.mid.symm,
    (h.ends _ _).symm, h.mid, .refl _ _ _, .refl _ _ _, h.ends _ _, hc _ _, (h.ends _ _).symm,
    .refl _ _ _, (h.center _).symm, (hc _ _).symm, h.center _, .refl _ _ _]

end Confinement
