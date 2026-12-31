/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Subdivision

/-!
# The affine triangles

[CM], Section 4.2. Each diamond is divided into the six affine triangles of `face`. The index
`(p, some s)` stands for the triangle whose vertices are the endpoint `s`, the node and the center
on the side of `p`, and `(p, none)` for the triangle with both nodes and with the endpoint `side p`.
So the two triangles with both nodes correspond to the two indices of the edge.
-/

open Set Metric Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### In the coordinates of an edge -/

lemma epos_injective {A B : ℝ²} (hAB : A ≠ B) : Function.Injective (epos A B) :=
  pos_injective (edgeH_pos hAB).ne' _ _

lemma epos_sum (A B : ℝ²) {w : Fin 3 → ℝ} (hw : ∑ k, w k = 1) (P : Fin 3 → ℝ²) :
    ∑ k, w k • epos A B (P k) = epos A B (∑ k, w k • P k) := pos_sum _ _ _ hw P

/-- Separation by an affine function, in the coordinates of an edge. -/
lemma sep_epos {A B : ℝ²} (hAB : A ≠ B) {P Q : Fin 3 → ℝ²} (a b c : ℝ)
    (h1 : ∀ k, 0 ≤ a * P k 0 + b * P k 1 + c) (h2 : ∀ k, a * Q k 0 + b * Q k 1 + c ≤ 0)
    (h3 : ∀ k, a * P k 0 + b * P k 1 + c = 0 → P k ∈ range Q) :
    tri (fun k ↦ epos A B (P k)) ∩ tri (fun k ↦ epos A B (Q k)) ⊆
      convexHull ℝ (range (fun k ↦ epos A B (P k)) ∩ range fun k ↦ epos A B (Q k)) := by
  rintro z ⟨hP, hQ⟩
  obtain ⟨w, w0, w1, rfl⟩ := mem_tri.1 hP
  obtain ⟨v, v0, v1, hv⟩ := mem_tri.1 hQ
  have hv' : ∑ k, v k • Q k = ∑ k, w k • P k := by
    rw [epos_sum A B v1, epos_sum A B w1] at hv
    exact epos_injective hAB hv
  have lin : ∀ (S : Fin 3 → ℝ²) (w : Fin 3 → ℝ), ∑ k, w k = 1 →
      a * (∑ k, w k • S k) 0 + b * (∑ k, w k • S k) 1 + c =
        ∑ k, w k * (a * S k 0 + b * S k 1 + c) := fun S w hw ↦ by
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hw ⊢
    linear_combination -c * hw
  have h0 : ∑ k, w k * (a * P k 0 + b * P k 1 + c) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (w0 k) (h1 k))
    rw [← lin P w w1, ← hv', lin Q v v1]
    exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (v0 k) (h2 k)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (w0 k) (h1 k)] at h0
  rw [← Finset.sum_filter_of_ne (p := fun k ↦ w k ≠ 0) fun k _ hk hw ↦ hk (by rw [hw, zero_smul])]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ ↦ w0 k) ?_ fun k hk ↦ subset_convexHull ℝ _ ?_
  · rw [Finset.sum_filter_ne_zero, w1]
  · obtain ⟨j, hj⟩ := h3 k ((mul_eq_zero.1 (h0 k (Finset.mem_univ k))).resolve_left
      (Finset.mem_filter.1 hk).2)
    exact ⟨mem_range_self k, ⟨j, congrArg (epos A B) hj⟩⟩

/-- A triangle with the endpoint `s` and with one side orthogonal to the edge. -/
lemma mem_fan {A B : ℝ²} {s : Bool} {c d : ℝ} {z : ℝ²} :
    z ∈ tri (fun k ↦ epos A B ((![uE s, !₂[0, c], !₂[0, d]] : Fin 3 → ℝ²) k)) ↔
      ∃ a t : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        z = epos A B !₂[bs s * a, (1 - a) * ((1 - t) * c + t * d)] := by
  have key : ∀ w : Fin 3 → ℝ, ∑ k, w k = 1 →
      ∑ k, w k • epos A B ((![uE s, !₂[0, c], !₂[0, d]] : Fin 3 → ℝ²) k) =
        epos A B !₂[bs s * w 0, w 1 * c + w 2 * d] := fun w hw ↦ by
    simp only [epos]
    rw [pos_sum _ _ _ hw, Fin.sum_univ_three]
    congr 1
    ext i
    fin_cases i
    · simp [uE, mul_comm]
    · simp [uE]
  rw [mem_tri]
  constructor
  · rintro ⟨w, w0, w1, rfl⟩
    rw [key w w1]
    rw [Fin.sum_univ_three] at w1
    have h0 := w0 0
    have h1 := w0 1
    have h2 := w0 2
    by_cases h : w 0 = 1
    · refine ⟨1, 0, by norm_num, le_rfl, le_rfl, by norm_num, ?_⟩
      have e1 : w 1 = 0 := by linarith
      have e2 : w 2 = 0 := by linarith
      rw [h, e1, e2]
      simp
    · have h3 : 0 < 1 - w 0 := by
        have : w 0 ≤ 1 := by linarith
        exact sub_pos.2 (lt_of_le_of_ne this h)
      refine ⟨w 0, w 2 / (1 - w 0), h0, by linarith, by positivity,
        (div_le_one h3).2 (by linarith), ?_⟩
      congr 3
      have e1 : w 1 = 1 - w 0 - w 2 := by linarith
      rw [e1]
      field_simp
  · rintro ⟨a, t, a0, a1, t0, t1, rfl⟩
    refine ⟨![a, (1 - a) * (1 - t), (1 - a) * t], fun i ↦ ?_, ?_, ?_⟩
    · have h1 := sub_nonneg.2 a1
      fin_cases i
      exacts [a0, mul_nonneg h1 (sub_nonneg.2 t1), mul_nonneg h1 t0]
    · rw [Fin.sum_univ_three]
      change a + (1 - a) * (1 - t) + (1 - a) * t = 1
      ring
    · rw [key _ (by
        rw [Fin.sum_univ_three]
        change a + (1 - a) * (1 - t) + (1 - a) * t = 1
        ring)]
      have e : (1 - a) * ((1 - t) * c + t * d) = (1 - a) * (1 - t) * c + (1 - a) * t * d := by ring
      rw [e]
      rfl

lemma forall_three {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ k, p k := by
  intro k
  fin_cases k
  exacts [h0, h1, h2]

lemma orient_ne_of_indep {x y z : ℝ²} (h : LinearIndependent ℝ ![y - x, z - x]) :
    orient x y z ≠ 0 := fun h0 ↦ by
  rw [LinearIndependent.pair_iff] at h
  have key : ∀ s t : ℝ, s * (y 0 - x 0) + t * (z 0 - x 0) = 0 →
      s * (y 1 - x 1) + t * (z 1 - x 1) = 0 → s = 0 ∧ t = 0 := fun s t h1 h2 ↦ by
    refine h s t ?_
    ext i
    fin_cases i
    exacts [h1, h2]
  rw [orient] at h0
  have h1 := key (z 0 - x 0) (-(y 0 - x 0)) (by ring) (by linear_combination -h0)
  have h2 := key (z 1 - x 1) (-(y 1 - x 1)) (by linear_combination h0) (by ring)
  have h3 := key 1 0 (by linear_combination -h1.2) (by linear_combination -h2.2)
  exact one_ne_zero h3.1

/-- The type of a vertex: an endpoint, a node or a center. -/
abbrev VT := Bool ⊕ Bool ⊕ Bool

/-- The types of the vertices of the six triangles. -/
def ftag : Bool → Option Bool → Fin 3 → VT :=
  face .inl (fun σ ↦ .inr (.inl σ)) fun σ ↦ .inr (.inr σ)

/-- Data for the three types of vertices. -/
def vtOf {E : Type*} (e m c : Bool → E) : VT → E := Sum.elim e (Sum.elim m c)

lemma face_tag {E : Type*} (e m c : Bool → E) (σ : Bool) (o : Option Bool) (k : Fin 3) :
    face e m c σ o k = vtOf e m c (ftag σ o k) := by cases o <;> fin_cases k <;> rfl

/-- The six triangles at one edge meet in common faces. -/
lemma conform_face {A B : ℝ²} (hAB : A ≠ B) {ρ w : Bool → ℝ} (h : ∀ σ, 0 < w σ ∧ w σ < ρ σ)
    (σ σ' : Bool) (o o' : Option Bool) :
    tri (fun k ↦ epos A B (face uE (uM w) (uC ρ) σ o k)) ∩
      tri (fun k ↦ epos A B (face uE (uM w) (uC ρ) σ' o' k)) ⊆
      convexHull ℝ (range (fun k ↦ epos A B (face uE (uM w) (uC ρ) σ o k)) ∩
        range fun k ↦ epos A B (face uE (uM w) (uC ρ) σ' o' k)) := by
  -- the values of an affine function at the vertices
  have sep : ∀ (σ σ' : Bool) (o o' : Option Bool) (a b c : ℝ), (∀ k, 0 ≤ face (fun s ↦ a * bs s + c)
      (fun τ ↦ b * (bs τ * w τ) + c) (fun τ ↦ b * (bs τ * ρ τ) + c) σ o k) →
      (∀ k, face (fun s ↦ a * bs s + c) (fun τ ↦ b * (bs τ * w τ) + c)
        (fun τ ↦ b * (bs τ * ρ τ) + c) σ' o' k ≤ 0) →
      (∀ k, face (fun s ↦ a * bs s + c) (fun τ ↦ b * (bs τ * w τ) + c)
        (fun τ ↦ b * (bs τ * ρ τ) + c) σ o k = 0 → ftag σ o k ∈ range (ftag σ' o')) →
      tri (fun k ↦ epos A B (face uE (uM w) (uC ρ) σ o k)) ∩
      tri (fun k ↦ epos A B (face uE (uM w) (uC ρ) σ' o' k)) ⊆
      convexHull ℝ (range (fun k ↦ epos A B (face uE (uM w) (uC ρ) σ o k)) ∩
        range fun k ↦ epos A B (face uE (uM w) (uC ρ) σ' o' k)) := by
    intro σ σ' o o' a b c h1 h2 h3
    have e : ∀ σ o k, a * face uE (uM w) (uC ρ) σ o k 0 + b * face uE (uM w) (uC ρ) σ o k 1 + c =
        face (fun s ↦ a * bs s + c) (fun τ ↦ b * (bs τ * w τ) + c) (fun τ ↦ b * (bs τ * ρ τ) + c)
          σ o k := fun σ o k ↦ by
      rw [face_map (fun z : ℝ² ↦ a * z 0 + b * z 1 + c)]
      simp [uE, uM, uC]
    refine sep_epos hAB a b c (fun k ↦ (h1 k).trans_eq (e _ _ _).symm)
      (fun k ↦ (e _ _ _).trans_le (h2 k)) fun k h0 ↦ ?_
    obtain ⟨j, hj⟩ := h3 k ((e _ _ _).symm.trans h0)
    exact ⟨j, by rw [face_tag, face_tag _ _ _ σ, hj]⟩
  have ne : ∀ s s' : Bool, s ≠ s' → bs s' = -bs s := fun s s' h ↦ by
    rw [← bs_not]
    congr 1
    revert h
    cases s <;> cases s' <;> simp
  -- a triangle with a center and one with both nodes
  have key : ∀ s σ σ', tri (fun k ↦ epos A B (face uE (uM w) (uC ρ) σ (some s) k)) ∩
      tri (fun k ↦ epos A B (face uE (uM w) (uC ρ) σ' none k)) ⊆
      convexHull ℝ (range (fun k ↦ epos A B (face uE (uM w) (uC ρ) σ (some s) k)) ∩
        range fun k ↦ epos A B (face uE (uM w) (uC ρ) σ' none k)) := by
    intro s σ σ'
    have hσ := bs_sq σ
    have hs := bs_sq s
    obtain ⟨hw, hr⟩ := h σ
    have hM : bs σ * (bs true * w true) + -w σ ≤ 0 ∧ bs σ * (bs false * w false) + -w σ ≤ 0 := by
      have := (h true).1
      have := (h false).1
      cases σ <;> simp only [bs, ite_true, Bool.false_eq_true, ite_false] <;>
        constructor <;> linarith
    have hMr : (.inr (.inl σ) : VT) ∈ range (ftag σ' none) := by
      cases σ
      exacts [⟨2, rfl⟩, ⟨1, rfl⟩]
    by_cases hs' : s = σ'
    · subst hs'
      refine sep _ _ _ _ (w σ * bs s) (bs σ) (-w σ) (forall_three ?_ ?_ ?_)
        (forall_three ?_ hM.1 hM.2) (forall_three (fun _ ↦ ⟨0, rfl⟩) (fun _ ↦ hMr) fun h0 ↦ ?_)
      · change 0 ≤ w σ * bs s * bs s + -w σ
        exact le_of_eq (by linear_combination -w σ * hs)
      · change 0 ≤ bs σ * (bs σ * w σ) + -w σ
        exact le_of_eq (by linear_combination -w σ * hσ)
      · change 0 ≤ bs σ * (bs σ * ρ σ) + -w σ
        rw [← mul_assoc, hσ]
        linarith
      · change w σ * bs s * bs s + -w σ ≤ 0
        exact le_of_eq (by linear_combination w σ * hs)
      · change bs σ * (bs σ * ρ σ) + -w σ = 0 at h0
        rw [← mul_assoc, hσ] at h0
        linarith
    · refine sep _ _ _ _ (2 * w σ * bs s) (bs σ) (-w σ) (forall_three ?_ ?_ ?_)
        (forall_three ?_ hM.1 hM.2) (forall_three (fun h0 ↦ ?_) (fun _ ↦ hMr) fun h0 ↦ ?_)
      · change 0 ≤ 2 * w σ * bs s * bs s + -w σ
        rw [mul_assoc, hs]
        linarith
      · change 0 ≤ bs σ * (bs σ * w σ) + -w σ
        exact le_of_eq (by linear_combination -w σ * hσ)
      · change 0 ≤ bs σ * (bs σ * ρ σ) + -w σ
        rw [← mul_assoc, hσ]
        linarith
      · change 2 * w σ * bs s * bs σ' + -w σ ≤ 0
        rw [ne s σ' hs', mul_neg, mul_assoc, hs]
        linarith
      · change 2 * w σ * bs s * bs s + -w σ = 0 at h0
        rw [mul_assoc, hs] at h0
        linarith
      · change bs σ * (bs σ * ρ σ) + -w σ = 0 at h0
        rw [← mul_assoc, hσ] at h0
        linarith
  rcases o with _ | s <;> rcases o' with _ | s'
  · by_cases hs : σ = σ'
    · subst hs
      rw [inter_self, inter_self]
      rfl
    · refine sep _ _ _ _ (bs σ) 0 0 (forall_three ?_ ?_ ?_) (forall_three ?_ ?_ ?_)
        (forall_three (fun h0 ↦ ?_) (fun _ ↦ ⟨1, rfl⟩) fun _ ↦ ⟨2, rfl⟩)
      · change 0 ≤ bs σ * bs σ + 0
        rw [bs_sq]
        norm_num
      · exact le_of_eq (by change 0 = 0 * (bs true * w true) + 0; ring)
      · exact le_of_eq (by change 0 = 0 * (bs false * w false) + 0; ring)
      · change bs σ * bs σ' + 0 ≤ 0
        rw [ne σ σ' hs, mul_neg, bs_sq]
        norm_num
      · exact le_of_eq (by change 0 * (bs true * w true) + 0 = 0; ring)
      · exact le_of_eq (by change 0 * (bs false * w false) + 0 = 0; ring)
      · change bs σ * bs σ + 0 = 0 at h0
        rw [bs_sq] at h0
        norm_num at h0
  · rw [inter_comm, inter_comm (range _)]
    exact key s' σ' σ
  · exact key s σ σ'
  · have p1 := h σ
    have p2 := h σ'
    by_cases hs : s = s' <;> by_cases hσ : σ = σ'
    · subst hs hσ
      rw [inter_self, inter_self]
      rfl
    · subst hs
      refine sep _ _ _ _ 0 (bs σ) 0 (forall_three ?_ ?_ ?_) (forall_three ?_ ?_ ?_)
        (forall_three (fun _ ↦ ⟨0, rfl⟩) (fun h0 ↦ ?_) fun h0 ↦ ?_)
      · exact le_of_eq (by change 0 = 0 * bs s + 0; ring)
      · change 0 ≤ bs σ * (bs σ * w σ) + 0
        rw [← mul_assoc, bs_sq]
        linarith
      · change 0 ≤ bs σ * (bs σ * ρ σ) + 0
        rw [← mul_assoc, bs_sq]
        linarith
      · exact le_of_eq (by change 0 * bs s + 0 = 0; ring)
      · change bs σ * (bs σ' * w σ') + 0 ≤ 0
        rw [ne σ σ' hσ, ← mul_assoc, mul_neg, bs_sq]
        linarith
      · change bs σ * (bs σ' * ρ σ') + 0 ≤ 0
        rw [ne σ σ' hσ, ← mul_assoc, mul_neg, bs_sq]
        linarith
      · change bs σ * (bs σ * w σ) + 0 = 0 at h0
        rw [← mul_assoc, bs_sq] at h0
        linarith
      · change bs σ * (bs σ * ρ σ) + 0 = 0 at h0
        rw [← mul_assoc, bs_sq] at h0
        linarith
    · subst hσ
      refine sep _ _ _ _ (bs s) 0 0 (forall_three ?_ ?_ ?_) (forall_three ?_ ?_ ?_)
        (forall_three (fun h0 ↦ ?_) (fun _ ↦ ⟨1, rfl⟩) fun _ ↦ ⟨2, rfl⟩)
      · change 0 ≤ bs s * bs s + 0
        rw [bs_sq]
        norm_num
      · exact le_of_eq (by change 0 = 0 * (bs σ * w σ) + 0; ring)
      · exact le_of_eq (by change 0 = 0 * (bs σ * ρ σ) + 0; ring)
      · change bs s * bs s' + 0 ≤ 0
        rw [ne s s' hs, mul_neg, bs_sq]
        norm_num
      · exact le_of_eq (by change 0 * (bs σ * w σ) + 0 = 0; ring)
      · exact le_of_eq (by change 0 * (bs σ * ρ σ) + 0 = 0; ring)
      · change bs s * bs s + 0 = 0 at h0
        rw [bs_sq] at h0
        norm_num at h0
    · refine sep _ _ _ _ (bs s) (bs σ) 0 (forall_three ?_ ?_ ?_) (forall_three ?_ ?_ ?_)
        (forall_three (fun h0 ↦ ?_) (fun h0 ↦ ?_) fun h0 ↦ ?_)
      · change 0 ≤ bs s * bs s + 0
        rw [bs_sq]
        norm_num
      · change 0 ≤ bs σ * (bs σ * w σ) + 0
        rw [← mul_assoc, bs_sq]
        linarith
      · change 0 ≤ bs σ * (bs σ * ρ σ) + 0
        rw [← mul_assoc, bs_sq]
        linarith
      · change bs s * bs s' + 0 ≤ 0
        rw [ne s s' hs, mul_neg, bs_sq]
        norm_num
      · change bs σ * (bs σ' * w σ') + 0 ≤ 0
        rw [ne σ σ' hσ, ← mul_assoc, mul_neg, bs_sq]
        linarith
      · change bs σ * (bs σ' * ρ σ') + 0 ≤ 0
        rw [ne σ σ' hσ, ← mul_assoc, mul_neg, bs_sq]
        linarith
      · change bs s * bs s + 0 = 0 at h0
        rw [bs_sq] at h0
        norm_num at h0
      · change bs σ * (bs σ * w σ) + 0 = 0 at h0
        rw [← mul_assoc, bs_sq] at h0
        linarith
      · change bs σ * (bs σ * ρ σ) + 0 = 0 at h0
        rw [← mul_assoc, bs_sq] at h0
        linarith

namespace Dyadic

variable {β : ℝ² → ℝ} {A₀ a₀ : ℝ}

/-- The indices of the affine triangles. -/
abbrev Fc (β : ℝ² → ℝ) (A₀ a₀ : ℝ) := Ed β A₀ a₀ × Option Bool

/-- The endpoint of the edge which is a vertex of the affine triangle. -/
noncomputable def en (q : Fc β A₀ a₀) : Bool := q.2.getD (side q.1)

/-- The values at the vertices of an affine triangle, from data at the points of the plane, at the
nodes and at the centers. -/
noncomputable def vals {E : Type*} (f : ℝ² → E) (n : Ed β A₀ a₀ → E) (c : Idx β A₀ a₀ → E)
    (q : Fc β A₀ a₀) : Fin 3 → E :=
  face (fun s ↦ f (ep s q.1)) (fun σ ↦ n (sd σ q.1)) (fun σ ↦ c (sd σ q.1).1) (side q.1) q.2

lemma vals_some {E : Type*} (f : ℝ² → E) (n : Ed β A₀ a₀ → E) (c : Idx β A₀ a₀ → E)
    (p : Ed β A₀ a₀) (s : Bool) : vals f n c (p, some s) = ![f (ep s p), n p, c p.1] := by
  simp only [vals, face, sd_side]

/-- The coordinates of the nodes: the distance to the edge, in units of half its length. -/
structure Coord (β : ℝ² → ℝ) (A₀ a₀ : ℝ) where
  /-- the coordinate -/
  w : Ed β A₀ a₀ → ℝ
  pos : ∀ p, 0 < w p
  lt : ∀ p, w p < eC p

variable (Y : Coord β A₀ a₀)

/-- The node at the edge `p`, on the side of the triangle. -/
noncomputable def Coord.nd (p : Ed β A₀ a₀) : ℝ² := epos (eA p) (eB p) !₂[0, bs (side p) * Y.w p]

/-- The affine triangles. -/
noncomputable def Coord.S (q : Fc β A₀ a₀) : Fin 3 → ℝ² :=
  vals id Y.nd (fun t ↦ cc (T β A₀ a₀ t)) q

/-- The coordinates of the two nodes of an edge. -/
noncomputable def Coord.wh (p : Ed β A₀ a₀) (σ : Bool) : ℝ := Y.w (sd σ p)

lemma Coord.wh_lt (p : Ed β A₀ a₀) (σ : Bool) : 0 < Y.wh p σ ∧ Y.wh p σ < rh p σ :=
  ⟨Y.pos _, Y.lt _⟩

lemma Coord.S_some (p : Ed β A₀ a₀) (s : Bool) :
    Y.S (p, some s) = ![ep s p, Y.nd p, cc (T β A₀ a₀ p.1)] := vals_some _ _ _ _ _

lemma Coord.S_none (p : Ed β A₀ a₀) :
    Y.S (p, none) = ![ep (side p) p, Y.nd (sd true p), Y.nd (sd false p)] := rfl

lemma Coord.S_zero (q : Fc β A₀ a₀) : Y.S q 0 = ep (en q) q.1 := by
  obtain ⟨p, _ | s⟩ := q <;> rfl

/-- The node is between the midpoint and the center. -/
lemma Coord.nd_line (p : Ed β A₀ a₀) : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧
    Y.nd p = mid p + μ • (cc (T β A₀ a₀ p.1) - mid p) := by
  have h0 := eC_pos p
  refine ⟨Y.w p / eC p, div_pos (Y.pos p) h0, (div_lt_one h0).2 (Y.lt p), ?_⟩
  rw [cc_coord_e rfl rfl, nd, mid, epos, epos, epos, pos_sub, Confinement.pos, Confinement.pos,
    smul_comm, ← smul_add, ← map_smul, add_assoc, ← map_add]
  congr 3
  ext i
  fin_cases i
  · simp
  · simp
    field_simp

lemma Coord.lam_nd_pos (p : Ed β A₀ a₀) (k : Fin 3) : 0 < lam (T β A₀ a₀ p.1) k (Y.nd p) := by
  obtain ⟨μ, h0, h1, e⟩ := Y.nd_line p
  rw [e, lam_line]
  have h2 := lam_cc_pos p.1 k
  have h3 : 0 ≤ lam (T β A₀ a₀ p.1) k (mid p) := (star_mid p.1).M_nonneg p.2 k
  have h4 : 0 < μ * lam (T β A₀ a₀ p.1) k (cc (T β A₀ a₀ p.1)) := mul_pos h0 h2
  have h5 : 0 ≤ (1 - μ) * lam (T β A₀ a₀ p.1) k (mid p) := mul_nonneg (by linarith) h3
  linarith

section

variable (hA : 0 < A₀) (ha : 0 < a₀) (ha' : a₀ < 1 / 2) (hβ : ∀ z w, |β z - β w| ≤ A₀ * ‖z - w‖)

include hA ha ha' hβ

lemma Coord.nd_sd (σ : Bool) (p : Ed β A₀ a₀) :
    Y.nd (sd σ p) = epos (eA p) (eB p) (uM (Y.wh p) σ) := by
  rw [nd, (sd_ends hA ha ha' hβ σ p).1, (sd_ends hA ha ha' hβ σ p).2, side_sd hA ha ha' hβ]
  rfl

lemma cc_sd (σ : Bool) (p : Ed β A₀ a₀) :
    cc (T β A₀ a₀ (sd σ p).1) = epos (eA p) (eB p) (uC (rh p) σ) :=
  nei_coord hA ha ha' hβ p (.inr σ)

/-- **The vertices in the coordinates of the edge.** -/
lemma Coord.S_coord (q : Fc β A₀ a₀) (k : Fin 3) : Y.S q k = epos (eA q.1) (eB q.1)
    (face uE (uM (Y.wh q.1)) (uC (rh q.1)) (side q.1) q.2 k) :=
  face_rel (r := fun x y ↦ x = epos (eA q.1) (eB q.1) y) (fun s ↦ ep_coord s q.1)
    (fun σ ↦ Y.nd_sd hA ha ha' hβ σ q.1) (fun σ ↦ cc_sd hA ha ha' hβ σ q.1) _ _ k

lemma qu_coord (σ s : Bool) (p : Ed β A₀ a₀) : qu (sd σ p, s) = fun k ↦ epos (eA p) (eB p)
    ((![uE s, !₂[0, 0], !₂[0, bs σ * rh p σ]] : Fin 3 → ℝ²) k) := by
  refine funext (forall_three ?_ ?_ ?_)
  · change ep s (sd σ p) = _
    rw [ep_sd hA ha ha' hβ, ep_coord]
    rfl
  · change epos (eA (sd σ p)) (eB (sd σ p)) !₂[0, 0] = _
    rw [(sd_ends hA ha ha' hβ σ p).1, (sd_ends hA ha ha' hβ σ p).2]
    rfl
  · exact cc_sd hA ha ha' hβ σ p

lemma Coord.orient_S (q : Fc β A₀ a₀) : orient (Y.S q 0) (Y.S q 1) (Y.S q 2) ≠ 0 := by
  have hAB := (atEdge q.1).facts.1
  rw [Y.S_coord hA ha ha' hβ, Y.S_coord hA ha ha' hβ, Y.S_coord hA ha ha' hβ,
    (orient_epos hAB _ _ _).1]
  exact mul_ne_zero (pow_ne_zero 2 (edgeH_pos hAB).ne')
    (orient_ne_of_indep (indep_face (Y.wh_lt q.1) (side q.1) q.2))

/-- An affine triangle is in one of the two quarters of the diamond with the same endpoint. -/
lemma Coord.locate {q : Fc β A₀ a₀} {z : ℝ²} (hz : z ∈ tri (Y.S q)) :
    ∃ σ, (q.2 ≠ none → σ = side q.1) ∧ z ∈ tri (qu (sd σ q.1, en q)) := by
  obtain ⟨p, o⟩ := q
  have hw := Y.wh_lt p
  rw [funext (Y.S_coord hA ha ha' hβ (p, o))] at hz
  rcases o with _ | s
  · obtain ⟨a, t, a0, a1, t0, t1, rfl⟩ := mem_fan.1 hz
    have h1 := sub_nonneg.2 t1
    have p1 := hw true
    have p2 := hw false
    obtain ⟨v, hv⟩ :
      ∃ v, v = (1 - t) * (bs true * Y.wh p true) + t * (bs false * Y.wh p false) := ⟨_, rfl⟩
    have q1 := mul_nonneg h1 p1.1.le
    have q2 := mul_nonneg t0 p2.1.le
    have q3 := mul_nonneg t0 p1.1.le
    have q4 := mul_nonneg h1 p2.1.le
    obtain ⟨σ, h2, h3⟩ : ∃ σ, 0 ≤ bs σ * v ∧ bs σ * v ≤ rh p σ := by
      simp only [bs, ite_true, Bool.false_eq_true, ite_false] at hv
      rcases le_total 0 v with h | h
      · refine ⟨true, ?_, ?_⟩ <;> simp only [bs, ite_true] <;> linarith
      · refine ⟨false, ?_, ?_⟩ <;> simp only [bs, Bool.false_eq_true, ite_false] <;> linarith
    have hr : 0 < rh p σ := (hw σ).1.trans (hw σ).2
    refine ⟨σ, fun h ↦ absurd rfl h, ?_⟩
    rw [qu_coord hA ha ha' hβ]
    refine mem_fan.2 ⟨a, bs σ * v / rh p σ, a0, a1, by positivity, (div_le_one hr).2 h3, ?_⟩
    have e : bs σ * v / rh p σ * (bs σ * rh p σ) = v := by
      rw [div_mul_eq_mul_div, div_eq_iff hr.ne']
      linear_combination v * rh p σ * bs_sq σ
    rw [← hv, e, mul_zero, zero_add]
    rfl
  · obtain ⟨a, t, a0, a1, t0, t1, rfl⟩ := mem_fan.1 hz
    obtain ⟨p1, p2⟩ := hw (side p)
    have h1 := sub_nonneg.2 t1
    have hr := p1.trans p2
    have h2 : 0 ≤ (1 - t) * Y.wh p (side p) + t * rh p (side p) := by positivity
    have h3 : (1 - t) * Y.wh p (side p) + t * rh p (side p) ≤ rh p (side p) := by
      have := mul_le_mul_of_nonneg_left p2.le h1
      linarith
    refine ⟨side p, fun _ ↦ rfl, ?_⟩
    rw [qu_coord hA ha ha' hβ]
    refine mem_fan.2 ⟨a, ((1 - t) * Y.wh p (side p) + t * rh p (side p)) / rh p (side p), a0, a1,
      by positivity, (div_le_one hr).2 h3, ?_⟩
    congr 4
    field_simp
    ring

/-- An affine triangle is in the union of the two triangles at the edge. -/
lemma Coord.near_T {q : Fc β A₀ a₀} {z : ℝ²} (hz : z ∈ tri (Y.S q)) :
    ∃ σ, (q.2 ≠ none → σ = side q.1) ∧ z ∈ tri (T β A₀ a₀ (sd σ q.1).1) := by
  obtain ⟨σ, h1, h2⟩ := Y.locate hA ha ha' hβ hz
  exact ⟨σ, h1, qu_subset_T (sd σ q.1, en q) h2⟩

/-- The affine triangles cover the quarters. -/
lemma Coord.cover_qu {p : Ed β A₀ a₀} {s : Bool} {z : ℝ²} (hz : z ∈ tri (qu (p, s))) :
    ∃ q, z ∈ tri (Y.S q) := by
  have hz' := hz
  rw [← sd_side p, qu_coord hA ha ha' hβ] at hz'
  obtain ⟨a, t, a0, a1, t0, t1, rfl⟩ := mem_fan.1 hz'
  obtain ⟨p1, p2⟩ := Y.wh_lt p (side p)
  have q1 := (Y.wh_lt p true).1
  have q2 := (Y.wh_lt p false).1
  have hr := p1.trans p2
  by_cases h : Y.wh p (side p) ≤ t * rh p (side p)
  · refine ⟨(p, some s), ?_⟩
    rw [funext (Y.S_coord hA ha ha' hβ (p, some s))]
    have h1 := sub_pos.2 p2
    refine mem_fan.2 ⟨a, (t * rh p (side p) - Y.wh p (side p)) / (rh p (side p) - Y.wh p (side p)),
      a0, a1, div_nonneg (sub_nonneg.2 h) h1.le, (div_le_one h1).2 ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right t1 hr.le
      linarith
    · congr 4
      field_simp
      ring
  · refine ⟨(sd s p, none), ?_⟩
    rw [funext (Y.S_coord hA ha ha' hβ (sd s p, none))]
    have e1 : Y.wh (sd s p) = Y.wh p := funext fun τ ↦ by rw [wh, wh, sd_sd hA ha ha' hβ]
    have e2 : rh (sd s p) = rh p := funext fun τ ↦ by rw [rh, rh, sd_sd hA ha ha' hβ]
    dsimp only
    rw [(sd_ends hA ha ha' hβ s p).1, (sd_ends hA ha ha' hβ s p).2, side_sd hA ha ha' hβ, e1, e2]
    have h1 : 0 < Y.wh p true + Y.wh p false := by linarith
    have h2 : bs (side p) * (t * rh p (side p)) ≤ Y.wh p true ∧
        -Y.wh p false ≤ bs (side p) * (t * rh p (side p)) := by
      have h3 : 0 ≤ t * rh p (side p) := by positivity
      revert h h3
      cases side p <;> simp only [bs, ite_true, Bool.false_eq_true, ite_false] <;> intro h h3 <;>
        constructor <;> linarith
    refine mem_fan.2 ⟨a, (Y.wh p true - bs (side p) * (t * rh p (side p))) /
      (Y.wh p true + Y.wh p false), a0, a1, div_nonneg (by linarith [h2.1]) h1.le,
      (div_le_one h1).2 (by linarith [h2.2]), ?_⟩
    congr 4
    rw [show bs true = 1 from rfl, show bs false = -1 from rfl]
    field_simp
    ring

/-- **The affine triangles cover `Ω`.** -/
theorem Coord.iUnion_S : ⋃ q, tri (Y.S q) = {z | 0 < β z} := by
  rw [← iUnion_T (a₀ := a₀) hA ha hβ]
  refine Subset.antisymm (iUnion_subset fun q z hz ↦ ?_) (iUnion_subset fun t z hz ↦ ?_)
  · obtain ⟨σ, -, h⟩ := Y.near_T hA ha ha' hβ hz
    exact mem_iUnion.2 ⟨_, h⟩
  · obtain ⟨q, -, h⟩ := qu_cover_T t hz
    obtain ⟨q', h⟩ := Y.cover_qu hA ha ha' hβ h
    exact mem_iUnion.2 ⟨q', h⟩

/-- **Local finiteness.** -/
theorem Coord.locallyFinite_S {z : ℝ²} (hz : 0 < β z) :
    ∃ U ∈ 𝓝 z, {q | (tri (Y.S q) ∩ U).Nonempty}.Finite := by
  obtain ⟨U, hU, hf⟩ := locallyFinite_T (a₀ := a₀) hA ha hβ hz
  have hP : ({p : Ed β A₀ a₀ | (tri (T β A₀ a₀ p.1) ∩ U).Nonempty}).Finite :=
    (hf.prod (finite_univ (α := Fin 3))).subset fun p h ↦ ⟨h, mem_univ _⟩
  refine ⟨U, hU, (((hP.union (hP.image opp))).prod (finite_univ (α := Option Bool))).subset ?_⟩
  rintro q ⟨w, h1, h2⟩
  refine ⟨?_, mem_univ _⟩
  obtain ⟨σ, -, h3⟩ := Y.near_T hA ha ha' hβ h1
  rw [sd] at h3
  split_ifs at h3
  · exact .inl ⟨w, h3, h2⟩
  · exact .inr ⟨_, ⟨w, h3, h2⟩, opp_opp hA ha ha' hβ _⟩

/-- An interior point of a triangle is not in another triangle. -/
lemma interior_unique {t u : Idx β A₀ a₀} {z : ℝ²} (h : ∀ k, 0 < lam (T β A₀ a₀ t) k z)
    (hz : z ∈ tri (T β A₀ a₀ u)) : t = u := by
  by_contra hne
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := not_subset.1 (not_range_subset hA ha.le ha' hβ hne)
  exact (h j).ne' (lam_eq_zero (orient_T t) hj ((conform_T hA ha.le ha' hβ hne).le
    ⟨(mem_tri_iff (orient_T t)).2 fun k ↦ (h k).le, hz⟩))

/-- **Values at the vertices.** Values which are given by a function at the vertices of the
triangulation, by the index of the edge at the nodes and by the index of the triangle at the centers
do not depend on the affine triangle. -/
theorem Coord.compat {E : Type*} (f : ℝ² → E) (n : Ed β A₀ a₀ → E) (c : Idx β A₀ a₀ → E)
    (q q' : Fc β A₀ a₀) (i j : Fin 3) (h : Y.S q i = Y.S q' j) :
    vals f n c q i = vals f n c q' j := by
  -- an endpoint is not in the interior of a triangle
  have vert : ∀ (t : Idx β A₀ a₀) (s : Bool) (p : Ed β A₀ a₀),
      (∀ k, 0 < lam (T β A₀ a₀ t) k (ep s p)) → False := fun t s p h ↦ by
    obtain ⟨k, hk⟩ : ∃ k, ep s p = T β A₀ a₀ p.1 k := by
      rw [ep, eA_eq, eB_eq]
      split_ifs
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    have ht : t = p.1 := interior_unique hA ha ha' hβ h
      (by rw [hk]; exact subset_convexHull ℝ _ (mem_range_self k))
    have h1 := h (k + 1)
    rw [hk, ← ht, lam_vertex (orient_T _)] at h1
    have e : ∀ k : Fin 3, k ≠ k + 1 := by decide
    rw [ite_eq_right (e k)] at h1
    exact lt_irrefl _ h1
  have hn : ∀ p, Y.nd p ∈ tri (T β A₀ a₀ p.1) :=
    fun p ↦ (mem_tri_iff (orient_T _)).2 fun k ↦ (Y.lam_nd_pos p k).le
  have hc : ∀ t, cc (T β A₀ a₀ t) ∈ tri (T β A₀ a₀ t) :=
    fun t ↦ (mem_tri_iff (orient_T _)).2 fun k ↦ (lam_cc_pos t k).le
  -- a node is not a center
  have nc : ∀ t p, cc (T β A₀ a₀ t) = Y.nd p → False := fun t p h ↦ by
    have ht : t = p.1 := interior_unique hA ha ha' hβ (lam_cc_pos t) (h ▸ hn p)
    subst ht
    rw [cc_coord_e rfl rfl, nd] at h
    have h1 := congrFun (congrArg WithLp.ofLp (epos_injective (atEdge p).facts.1 h)) 1
    change bs (side p) * eC p = bs (side p) * Y.w p at h1
    have h2 : eC p = Y.w p := by
      linear_combination bs (side p) * h1 - (eC p - Y.w p) * bs_sq (side p)
    exact (Y.lt p).ne' h2
  -- a node determines the edge
  have nn : ∀ p p', Y.nd p = Y.nd p' → p = p' := fun p p' h ↦ by
    have ht : p.1 = p'.1 := interior_unique hA ha ha' hβ (Y.lam_nd_pos p) (h ▸ hn p')
    obtain ⟨t, l⟩ := p
    obtain ⟨t', l'⟩ := p'
    change t = t' at ht
    subst ht
    by_contra hne
    have hl : l ≠ l' := fun e ↦ hne (by rw [e])
    obtain ⟨μ, m0, m1, e⟩ := Y.nd_line (t, l)
    obtain ⟨μ', m0', m1', e'⟩ := Y.nd_line (t, l')
    have hS := star_mid (β := β) (A₀ := A₀) (a₀ := a₀) t
    have a1 := congrArg (lam (T β A₀ a₀ t) l) h
    have a2 := congrArg (lam (T β A₀ a₀ t) l') h
    rw [e, e', lam_line, lam_line] at a1 a2
    have b1 : lam (T β A₀ a₀ t) l (mid (t, l)) = 0 := hS.M_zero l
    have b2 : lam (T β A₀ a₀ t) l' (mid (t, l')) = 0 := hS.M_zero l'
    have b3 : 0 < lam (T β A₀ a₀ t) l (mid (t, l')) := hS.M_pos l' l hl
    have b4 : 0 < lam (T β A₀ a₀ t) l' (mid (t, l)) := hS.M_pos l l' hl.symm
    have c1 := lam_cc_pos t l
    have c2 := lam_cc_pos t l'
    rw [b1] at a1
    rw [b2] at a2
    have d1 := mul_pos (sub_pos.2 m1') b3
    have d2 := mul_pos (sub_pos.2 m1) b4
    dsimp only at a1 a2
    have f1 : 0 < (μ - μ') * lam (T β A₀ a₀ t) l (cc (T β A₀ a₀ t)) := by linarith
    have f2 : 0 < (μ' - μ) * lam (T β A₀ a₀ t) l' (cc (T β A₀ a₀ t)) := by linarith
    have g1 := (mul_pos_iff_of_pos_right c1).1 f1
    have g2 := (mul_pos_iff_of_pos_right c2).1 f2
    linarith
  have key : ∀ x y : VT,
      vtOf (fun s ↦ ep s q.1) (fun σ ↦ Y.nd (sd σ q.1)) (fun σ ↦ cc (T β A₀ a₀ (sd σ q.1).1)) x =
      vtOf (fun s ↦ ep s q'.1) (fun σ ↦ Y.nd (sd σ q'.1)) (fun σ ↦ cc (T β A₀ a₀ (sd σ q'.1).1)) y →
      vtOf (fun s ↦ f (ep s q.1)) (fun σ ↦ n (sd σ q.1)) (fun σ ↦ c (sd σ q.1).1) x =
      vtOf (fun s ↦ f (ep s q'.1)) (fun σ ↦ n (sd σ q'.1)) (fun σ ↦ c (sd σ q'.1).1) y := by
    rintro (s | σ | σ) (s' | σ' | σ') h
    · exact congrArg f h
    · refine (vert (sd σ' q'.1).1 s q.1 fun k ↦ ?_).elim
      rw [show ep s q.1 = _ from h]
      exact Y.lam_nd_pos _ k
    · refine (vert (sd σ' q'.1).1 s q.1 fun k ↦ ?_).elim
      rw [show ep s q.1 = _ from h]
      exact lam_cc_pos _ k
    · refine (vert (sd σ q.1).1 s' q'.1 fun k ↦ ?_).elim
      rw [show ep s' q'.1 = _ from h.symm]
      exact Y.lam_nd_pos _ k
    · exact congrArg n (nn _ _ h)
    · exact (nc _ _ h.symm).elim
    · refine (vert (sd σ q.1).1 s' q'.1 fun k ↦ ?_).elim
      rw [show ep s' q'.1 = _ from h.symm]
      exact lam_cc_pos _ k
    · exact (nc _ _ h).elim
    · exact congrArg c (interior_unique hA ha ha' hβ (lam_cc_pos _)
        (by rw [show cc _ = _ from h]; exact hc _))
  rw [S, S, vals, vals, face_tag, face_tag _ _ _ (side q'.1)] at h
  rw [vals, vals, face_tag, face_tag _ _ _ (side q'.1)]
  exact key _ _ h

/-- The types of the common vertices of two quarters at different edges. -/
lemma qu_type {p p' : Ed β A₀ a₀} {s s' : Bool} (hp : sd true p ≠ sd true p') (i j : Fin 3)
    (h : qu (p, s) i = qu (p', s') j) : (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) := by
  have h3 := compat_qu hA ha ha' hβ (fun _ ↦ (0 : Fin 3)) (fun _ ↦ 1) (fun _ ↦ 2)
    (fun _ ↦ rfl) (p, s) (p', s') i j h
  have e : ∀ i j : Fin 3, (![0, 1, 2] : Fin 3 → Fin 3) i = (![0, 1, 2] : Fin 3 → Fin 3) j →
    ((i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2)) ∨ (i = 1 ∧ j = 1) := by decide
  refine (e i j h3).resolve_right ?_
  rintro ⟨rfl, rfl⟩
  have h4 := compat_qu hA ha ha' hβ (fun _ ↦ none) (fun p ↦ some (sd true p)) (fun _ ↦ none)
      (fun p ↦ by rw [sd_opp hA ha ha' hβ]) (p, s) (p', s') 1 1 h
  exact hp (Option.some_injective _ h4)

/-- A point of an affine triangle on the segment between the endpoint and the center. -/
lemma Coord.on_segment {q : Fc β A₀ a₀} {σ : Bool} {z : ℝ²} (hz : z ∈ tri (Y.S q))
    (h1 : lam (qu (sd σ q.1, en q)) 1 z = 0) : z = Y.S q 0 ∨ q.2 ≠ none := by
  obtain ⟨p, _ | s⟩ := q
  swap
  · exact .inr (by simp)
  left
  have hAB := (atEdge p).facts.1
  rw [funext (Y.S_coord hA ha ha' hβ (p, none))] at hz
  obtain ⟨a, t, -, -, t0, t1, hz⟩ := mem_fan.1 hz
  obtain ⟨w1, w2⟩ := sum_lam (orient_qu ((sd σ p, side p) : Ed β A₀ a₀ × Bool)) z
  change lam (qu (sd σ p, side p)) 1 z = 0 at h1
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = fun k ↦ lam (qu (sd σ p, side p)) k z := ⟨_, rfl⟩
  rw [show lam (qu (sd σ p, side p)) 1 z = w 1 by rw [hw]] at h1
  simp only [show ∀ k, lam (qu (sd σ p, side p)) k z = w k from fun k ↦ by rw [hw]] at w1 w2
  simp only [qu_coord hA ha ha' hβ] at w2
  rw [epos_sum _ _ w1, hz] at w2
  have e := epos_injective hAB w2
  have e0 := congrFun (congrArg WithLp.ofLp e) 0
  have e1 := congrFun (congrArg WithLp.ofLp e) 1
  rw [Fin.sum_univ_three] at w1
  simp only [Fin.sum_univ_three, h1, uE, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val] at e0 e1
  have ha1 : w 0 = a := by linear_combination bs (side p) * e0 - (w 0 - a) * bs_sq (side p)
  have p1 := Y.wh_lt p true
  have p2 := Y.wh_lt p false
  have h3 := (Y.wh_lt p σ).1.trans (Y.wh_lt p σ).2
  have h4 : (1 - a) * (rh p σ - bs σ * ((1 - t) * (bs true * Y.wh p true) +
      t * (bs false * Y.wh p false))) = 0 := by
    linear_combination bs σ * e1 - w 2 * rh p σ * bs_sq σ - rh p σ * (w1 - h1 - ha1)
  have h5 : bs σ * ((1 - t) * (bs true * Y.wh p true) + t * (bs false * Y.wh p false)) <
      rh p σ := by
    have h1 := sub_nonneg.2 t1
    have q1 := mul_nonneg h1 p1.1.le
    have q2 := mul_nonneg t0 p2.1.le
    have q3 := mul_nonneg t0 p1.1.le
    have q4 := mul_nonneg h1 p2.1.le
    cases σ <;> simp only [bs, ite_true, Bool.false_eq_true, ite_false] <;> linarith
  have h6 : a = 1 := by
    have := (mul_eq_zero.1 h4).resolve_right (sub_pos.2 h5).ne'
    linarith
  rw [Y.S_coord hA ha ha' hβ, hz, h6]
  congr 1
  ext i
  fin_cases i <;> simp [face, uE]

/-- **The affine triangles meet in common faces.** -/
theorem Coord.conform_S (q q' : Fc β A₀ a₀) :
    tri (Y.S q) ∩ tri (Y.S q') ⊆ convexHull ℝ (range (Y.S q) ∩ range (Y.S q')) := by
  by_cases hp : ∃ τ, q'.1 = sd τ q.1
  · -- one edge
    obtain ⟨τ, hp⟩ := hp
    have e1 : Y.wh q'.1 = Y.wh q.1 := by
      rw [hp]
      exact funext fun τ ↦ by rw [wh, wh, sd_sd hA ha ha' hβ]
    have e2 : rh q'.1 = rh q.1 := by
      rw [hp]
      exact funext fun τ ↦ by rw [rh, rh, sd_sd hA ha ha' hβ]
    have e3 : eA q'.1 = eA q.1 ∧ eB q'.1 = eB q.1 := by
      rw [hp]
      exact sd_ends hA ha ha' hβ τ q.1
    rw [funext (Y.S_coord hA ha ha' hβ q), funext (Y.S_coord hA ha ha' hβ q'), e1, e2, e3.1, e3.2]
    exact conform_face (atEdge q.1).facts.1 (Y.wh_lt q.1) _ _ _ _
  · rintro z ⟨hz, hz'⟩
    obtain ⟨σ, h1, h2⟩ := Y.locate hA ha ha' hβ hz
    obtain ⟨σ', h1', h2'⟩ := Y.locate hA ha ha' hβ hz'
    -- the types of the common vertices of the two quarters
    have hty := qu_type hA ha ha' hβ (p := sd σ q.1) (p' := sd σ' q'.1) (s := en q) (s' := en q')
      fun h4 ↦ hp ⟨side q'.1, by
        rw [sd_sd hA ha ha' hβ, sd_sd hA ha ha' hβ] at h4
        rw [← sd_sd hA ha ha' hβ _ true q.1, h4, sd_sd hA ha ha' hβ, sd_side]⟩
    have hne : (sd σ q.1, en q) ≠ (sd σ' q'.1, en q') := fun e ↦ by
      have := hty 1 1 (by rw [e])
      simp at this
    have hu := conform_qu hA ha ha' hβ hne ⟨h2, h2'⟩
    have hu' := hu
    rw [inter_comm] at hu'
    -- the common endpoint
    have e0 : ∀ (q : Fc β A₀ a₀) σ, qu (sd σ q.1, en q) 0 = Y.S q 0 := fun q σ ↦ by
      rw [Y.S_zero]
      exact ep_sd hA ha ha' hβ _ _ _
    have end_ : ∀ (q q' : Fc β A₀ a₀) (σ σ' : Bool),
        (∀ i j, qu (sd σ q.1, en q) i = qu (sd σ' q'.1, en q') j →
          (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2)) →
        z ∈ convexHull ℝ (range (qu (sd σ q.1, en q)) ∩ range (qu (sd σ' q'.1, en q'))) →
        z ∈ tri (Y.S q) → (z = Y.S q 0 ∧ z = Y.S q' 0) ∨ q.2 ≠ none := by
      intro q q' σ σ' hty hu hz
      have h3 : lam (qu (sd σ q.1, en q)) 1 z = 0 := by
        refine lam_eq_zero (orient_qu _) ?_ hu
        rintro ⟨j, hj⟩
        have := hty 1 j hj.symm
        simp at this
      refine (Y.on_segment hA ha ha' hβ hz h3).imp_left fun h4 ↦ ⟨h4, ?_⟩
      have h5 : qu (sd σ q.1, en q) 0 ∈ range (qu (sd σ' q'.1, en q')) := by
        by_contra hcon
        have h6 := lam_eq_zero (orient_qu _) hcon hu
        rw [h4, ← e0 q σ, lam_vertex (orient_qu _), ite_eq_left rfl] at h6
        exact one_ne_zero h6
      obtain ⟨j, hj⟩ := h5
      rcases hty 0 j hj.symm with ⟨-, rfl⟩ | ⟨h7, -⟩
      · rw [h4, ← e0 q σ, ← hj, e0]
      · exact absurd h7 (by decide)
    have fin : z = Y.S q 0 → z = Y.S q' 0 →
        z ∈ convexHull ℝ (range (Y.S q) ∩ range (Y.S q')) := fun h h' ↦
      subset_convexHull ℝ _ ⟨⟨0, h.symm⟩, ⟨0, h'.symm⟩⟩
    rcases end_ q q' σ σ' hty hu hz with ⟨h, h'⟩ | ho
    · exact fin h h'
    rcases end_ q' q σ' σ (fun i j h ↦ (hty j i h.symm).imp And.symm And.symm) hu' hz' with
      ⟨h', h⟩ | ho'
    · exact fin h h'
    -- two triangles with centers
    have h1 := h1 ho
    have h1' := h1' ho'
    have e2 : ∀ q : Fc β A₀ a₀, q.2 ≠ none → qu (sd (side q.1) q.1, en q) 2 = Y.S q 2 := by
      rintro ⟨p, _ | s⟩ h
      · exact absurd rfl h
      · rw [Y.S_some]
        change qu (sd (side p) p, _) 2 = _
        rw [sd_side]
        rfl
    refine convexHull_mono ?_ hu
    rintro x ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    rcases hty i j hj.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨0, (e0 q σ).symm⟩, ⟨0, by rw [← hj, e0]⟩⟩
    · rw [h1] at hj ⊢
      rw [h1'] at hj
      exact ⟨⟨2, (e2 q ho).symm⟩, ⟨2, by rw [← hj, e2 q' ho']⟩⟩

end

end Dyadic

end Confinement
