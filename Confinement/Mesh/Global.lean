/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Dyadic
import Confinement.Mesh.Place

/-!
# The triangulation of the open set

[CM], Section 4.1. The maximal dyadic squares are divided into four. Each of the resulting squares
(`Cell`) is triangulated with one of the triangulations of [CM], Figure 4.1, depending on the sides
which face smaller squares (`Fine`). We show that the result is a triangulation of the set `β > 0`
with acute triangles, which is locally finite and invariant under the translations which leave `β`
invariant.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

namespace Dyadic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {β : ℝ² → ℝ} {A a₀ : ℝ}

/-- The squares of the mesh: the side is `2 ^ c.1`, the position is `c.2`, and the parent is one of
the maximal squares. -/
def Cell (β : ℝ² → ℝ) (A a₀ : ℝ) (c : ℤ × (Fin 2 → ℤ)) : Prop := Maxi β A a₀ (c.1 + 1) (par c.2)

/-- The position of the neighbor in direction `i`, on the right (`σ = true`) or on the left. -/
def nbr (n : Fin 2 → ℤ) (i : Fin 2) (σ : Bool) : Fin 2 → ℤ :=
  Function.update n i (if σ then n i + 1 else n i - 1)

/-- The square `c` faces smaller squares on this side: the neighbor of the same size is a maximal
square, so it has been divided into four. -/
def Fine (β : ℝ² → ℝ) (A a₀ : ℝ) (c : ℤ × (Fin 2 → ℤ)) (i : Fin 2) (σ : Bool) : Prop :=
  Maxi β A a₀ c.1 (nbr c.2 i σ)

lemma nbr_same (n : Fin 2 → ℤ) (i : Fin 2) (σ : Bool) :
    nbr n i σ i = if σ then n i + 1 else n i - 1 := Function.update_self ..

lemma nbr_other (n : Fin 2 → ℤ) (i : Fin 2) (σ : Bool) : nbr n i σ (i + 1) = n (i + 1) :=
  Function.update_of_ne (by fin_cases i <;> decide) _ _

lemma ext_int {n m : Fin 2 → ℤ} (i : Fin 2) (h0 : n i = m i) (h1 : n (i + 1) = m (i + 1)) :
    n = m := by
  ext j
  fin_cases i <;> fin_cases j
  exacts [h0, h1, h1, h0]

lemma Cell.small {c : ℤ × (Fin 2 → ℤ)} (hA : 0 ≤ A) (hc : Cell β A a₀ c) : Small β A a₀ c.1 c.2 :=
  hc.1.of_par hA

/-- The side on which `c` has a neighbor of a different family. -/
def outer (n : Fin 2 → ℤ) (i : Fin 2) : Bool := decide (n i % 2 = 1)

/-- On the other two sides there are no smaller squares. -/
lemma not_fine {c : ℤ × (Fin 2 → ℤ)} (hc : Cell β A a₀ c) {i : Fin 2} {σ : Bool}
    (hσ : σ ≠ outer c.2 i) : ¬ Fine β A a₀ c i σ := fun h ↦ by
  have e : par (nbr c.2 i σ) = par c.2 := by
    refine ext_int i ?_ (by rw [par, par, nbr_other])
    rw [par, par, nbr_same]
    cases σ <;> simp [outer] at hσ ⊢ <;> omega
  exact h.2 (e ▸ hc.1)

/-! ### Two squares which touch -/

/-- The point `z` is on the side of `c`. -/
def OnSide (c : ℤ × (Fin 2 → ℤ)) (i : Fin 2) (σ : Bool) (z : ℝ²) : Prop :=
  z i = (c.2 i + if σ then 1 else 0) * (2 : ℝ) ^ c.1

lemma cases_same {a a' : ℤ} {u y : ℝ} (hu : 0 < u) (h1 : a * u ≤ y) (h2 : y ≤ (a + 1) * u)
    (h3 : a' * u ≤ y) (h4 : y ≤ (a' + 1) * u) :
    a' = a ∨ (a' = a + 1 ∧ y = (a + 1) * u) ∨ (a' = a - 1 ∧ y = a * u) := by
  have h5 : (a : ℝ) ≤ a' + 1 := le_of_mul_le_mul_right (h1.trans h4) hu
  have h6 : (a' : ℝ) ≤ a + 1 := le_of_mul_le_mul_right (h3.trans h2) hu
  have h7 : a ≤ a' + 1 := by exact_mod_cast h5
  have h8 : a' ≤ a + 1 := by exact_mod_cast h6
  rcases (by omega : a' = a ∨ a' = a + 1 ∨ a' = a - 1) with h | h | h
  · exact .inl h
  · refine .inr (.inl ⟨h, le_antisymm h2 ?_⟩)
    rw [h] at h3
    exact_mod_cast h3
  · refine .inr (.inr ⟨h, le_antisymm ?_ h1⟩)
    rw [h] at h4
    push_cast at h4
    linarith

/-- The three possibilities for one coordinate, if `c'` has the same size or half of the size. -/
lemma cases_coord {c c' : ℤ × (Fin 2 → ℤ)} {z : ℝ²} (hz : z ∈ sq c.1 c.2) (hz' : z ∈ sq c'.1 c'.2)
    (h : c'.1 = c.1 ∨ c.1 = c'.1 + 1) (i : Fin 2) :
    ((c'.1 = c.1 → c'.2 i = c.2 i) ∧ (c.1 = c'.1 + 1 → c'.2 i / 2 = c.2 i)) ∨
    ∃ σ σ', OnSide c i σ z ∧ OnSide c' i σ' z ∧
      (c'.1 = c.1 → c'.2 i = nbr c.2 i σ i ∧ c.2 i = nbr c'.2 i σ' i) ∧
      (c.1 = c'.1 + 1 → c'.2 i / 2 = nbr c.2 i σ i ∧ nbr c'.2 i σ' i / 2 = c.2 i) := by
  obtain ⟨h1, h2⟩ := mem_sq.1 hz i
  obtain ⟨h3, h4⟩ := mem_sq.1 hz' i
  have hu : (0 : ℝ) < 2 ^ c'.1 := by positivity
  simp only [nbr_same, OnSide]
  rcases h with h | h
  · rw [← h] at h1 h2 ⊢
    rcases cases_same hu h1 h2 h3 h4 with h5 | ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact .inl ⟨fun _ ↦ h5, fun h ↦ by omega⟩
    · refine .inr ⟨true, false, ?_, ?_, fun _ ↦ ?_, fun h ↦ by omega⟩
      · simpa using h6
      · rw [h6, h5]
        simp
      · simp [h5]
    · refine .inr ⟨false, true, ?_, ?_, fun _ ↦ ?_, fun h ↦ by omega⟩
      · simpa using h6
      · rw [h6, h5]
        simp
      · simp [h5]
  · have e : (2 : ℝ) ^ c.1 = 2 * 2 ^ c'.1 := by rw [h, zpow_add_one₀ two_ne_zero, mul_comm]
    rw [e] at h1 h2 ⊢
    have h5 : ((2 * c.2 i : ℤ) : ℝ) ≤ c'.2 i + 1 := by
      push_cast
      exact le_of_mul_le_mul_right (by linarith) hu
    have h6 : (c'.2 i : ℝ) ≤ ((2 * c.2 i + 2 : ℤ) : ℝ) := by
      push_cast
      exact le_of_mul_le_mul_right (by linarith) hu
    have h7 : 2 * c.2 i ≤ c'.2 i + 1 := by exact_mod_cast h5
    have h8 : c'.2 i ≤ 2 * c.2 i + 2 := by exact_mod_cast h6
    rcases (by omega : c'.2 i / 2 = c.2 i ∨ c'.2 i = 2 * c.2 i + 2 ∨ c'.2 i = 2 * c.2 i - 1) with
      h9 | h9 | h9
    · exact .inl ⟨fun h ↦ by omega, fun _ ↦ h9⟩
    · rw [h9] at h3
      push_cast at h3
      refine .inr ⟨true, false, ?_, ?_, fun h ↦ by omega, fun _ ↦ ?_⟩
      · simp only [ite_true]
        linarith
      · rw [h9]
        push_cast
        linarith
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        omega
    · rw [h9] at h4
      push_cast at h4
      refine .inr ⟨false, true, ?_, ?_, fun h ↦ by omega, fun _ ↦ ?_⟩
      · simp only [Bool.false_eq_true, ite_false]
        linarith
      · rw [h9]
        push_cast
        simp only [ite_true]
        linarith
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        omega

/-- The number of intervals on a side. -/
noncomputable def num (β : ℝ² → ℝ) (A a₀ : ℝ) (c : ℤ × (Fin 2 → ℤ)) (i : Fin 2) (σ : Bool) : ℕ :=
  open Classical in cnt (decide (Fine β A a₀ c i σ))

lemma num_pos (c : ℤ × (Fin 2 → ℤ)) (i : Fin 2) (σ : Bool) : 0 < num β A a₀ c i σ := by
  rw [num, cnt]
  split_ifs <;> norm_num

lemma num_fine {c : ℤ × (Fin 2 → ℤ)} {i : Fin 2} {σ : Bool} (h : Fine β A a₀ c i σ) :
    num β A a₀ c i σ = 4 := by simp [num, cnt, h]

lemma num_not_fine {c : ℤ × (Fin 2 → ℤ)} {i : Fin 2} {σ : Bool} (h : ¬ Fine β A a₀ c i σ) :
    num β A a₀ c i σ = 2 := by simp [num, cnt, h]

/-- **Two squares which touch.** Either the common point is a corner of both, or it is on a side of
both and the sides are divided into intervals of the same length. -/
theorem touch (hA : 0 < A) (ha : 0 ≤ a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) {c c' : ℤ × (Fin 2 → ℤ)} (hc : Cell β A a₀ c)
    (hc' : Cell β A a₀ c') (hne : c ≠ c') (hle : c'.1 ≤ c.1) {z : ℝ²} (hz : z ∈ sq c.1 c.2)
    (hz' : z ∈ sq c'.1 c'.2) : ∃ i σ σ', OnSide c i σ z ∧ OnSide c' i σ' z ∧
      ((∃ τ τ', OnSide c (i + 1) τ z ∧ OnSide c' (i + 1) τ' z) ∨
        (2 : ℝ) ^ c.1 / num β A a₀ c i σ = 2 ^ c'.1 / num β A a₀ c' i σ') := by
  have h1 := Maxi.le_add_one hA ha ha' hβ hc' hc (sq_subset_par _ _ hz') (sq_subset_par _ _ hz)
  have h2 : c'.1 = c.1 ∨ c.1 = c'.1 + 1 := by omega
  have key : ∀ i, ((c'.1 = c.1 → c'.2 (i + 1) = c.2 (i + 1)) ∧
      (c.1 = c'.1 + 1 → c'.2 (i + 1) / 2 = c.2 (i + 1))) → ∀ σ σ',
      (c'.1 = c.1 → c'.2 i = nbr c.2 i σ i ∧ c.2 i = nbr c'.2 i σ' i) →
      (c.1 = c'.1 + 1 → c'.2 i / 2 = nbr c.2 i σ i ∧ nbr c'.2 i σ' i / 2 = c.2 i) →
      (2 : ℝ) ^ c.1 / num β A a₀ c i σ = 2 ^ c'.1 / num β A a₀ c' i σ' := by
    rintro i ⟨p1, p2⟩ σ σ' q1 q2
    rcases h2 with h | h
    · -- squares of the same size
      have e1 : c'.2 = nbr c.2 i σ := ext_int i (q1 h).1 (by rw [nbr_other, p1 h])
      have e2 : c.2 = nbr c'.2 i σ' := ext_int i (q1 h).2 (by rw [nbr_other, p1 h])
      have f1 : ¬ Fine β A a₀ c i σ := fun hf ↦ by
        rw [Fine, ← e1, ← h] at hf
        exact hf.2 hc'.1
      have f2 : ¬ Fine β A a₀ c' i σ' := fun hf ↦ by
        rw [Fine, ← e2, h] at hf
        exact hf.2 hc.1
      rw [num_not_fine f1, num_not_fine f2, h]
    · -- the square `c'` is smaller
      have e1 : par c'.2 = nbr c.2 i σ := ext_int i (q2 h).1 (by rw [nbr_other, par, p2 h])
      have e2 : par (nbr c'.2 i σ') = c.2 := ext_int i (q2 h).2 (by rw [par, nbr_other, p2 h])
      have f1 : Fine β A a₀ c i σ := by
        rw [Fine, ← e1, h]
        exact hc'
      have f2 : ¬ Fine β A a₀ c' i σ' := fun hf ↦ by
        have h4 := hf.2
        rw [e2, ← h] at h4
        exact h4 (hc.small hA.le)
      rw [num_fine f1, num_not_fine f2, h, zpow_add_one₀ two_ne_zero]
      push_cast
      ring
  rcases cases_coord hz hz' h2 0 with h0 | ⟨σ, σ', s1, s2, s3, s4⟩
  · rcases cases_coord hz hz' h2 1 with h1' | ⟨σ, σ', s1, s2, s3, s4⟩
    · exfalso
      rcases h2 with h | h
      · exact hne (Prod.ext h.symm (ext_int 0 (h0.1 h).symm (h1'.1 h).symm))
      · have e : par c'.2 = c.2 := ext_int 0 (h0.2 h) (h1'.2 h)
        have h4 := hc'.2
        rw [e, ← h] at h4
        exact h4 hc.1
    · exact ⟨1, σ, σ', s1, s2, .inr (key 1 h0 σ σ' s3 s4)⟩
  · rcases cases_coord hz hz' h2 1 with h1' | ⟨τ, τ', t1, t2, -, -⟩
    · exact ⟨0, σ, σ', s1, s2, .inr (key 0 h1' σ σ' s3 s4)⟩
    · exact ⟨0, σ, σ', s1, s2, .inl ⟨τ, τ', t1, t2⟩⟩

/-! ### The triangles in one square -/

/-- The integer triangulations have the smaller squares at the right and at the bottom side. If the
outer side is a different one, we reflect the coordinate. -/
def flip (n : Fin 2 → ℤ) (i : Fin 2) : Bool := if i = 0 then !(outer n i) else outer n i

/-- The triangulation used in the square `c`. -/
noncomputable def cellMesh (β : ℝ² → ℝ) (A a₀ : ℝ) (c : ℤ × (Fin 2 → ℤ)) : List ITri :=
  open Classical in meshOf (decide (Fine β A a₀ c 0 (outer c.2 0)))
    (decide (Fine β A a₀ c 1 (outer c.2 1)))

/-- The triangle `k` in the square `c`. -/
noncomputable def piece (β : ℝ² → ℝ) (A a₀ : ℝ) (c : ℤ × (Fin 2 → ℤ))
    (k : Fin (cellMesh β A a₀ c).length) : Fin 3 → ℝ² :=
  place ((2 : ℝ) ^ c.1) c.2 (flip c.2) ∘ ((cellMesh β A a₀ c).get k).real

lemma acuteMesh_cell (β : ℝ² → ℝ) (A a₀ : ℝ) (c : ℤ × (Fin 2 → ℤ)) :
    AcuteMesh 16 fun k : Fin (cellMesh β A a₀ c).length ↦ ((cellMesh β A a₀ c).get k).real :=
  acuteMesh_meshOf _ _

lemma iUnion_piece (c : ℤ × (Fin 2 → ℤ)) : ⋃ k, tri (piece β A a₀ c k) = sq c.1 c.2 := by
  simp only [piece, tri_place]
  rw [← image_iUnion, (acuteMesh_cell β A a₀ c).cover, image_meshSquare (by positivity)]
  rfl

lemma tri_piece_subset (c : ℤ × (Fin 2 → ℤ)) (k : Fin (cellMesh β A a₀ c).length) :
    tri (piece β A a₀ c k) ⊆ sq c.1 c.2 := by
  rw [← iUnion_piece (β := β) (A := A) (a₀ := a₀) c]
  exact subset_iUnion (fun k ↦ tri (piece β A a₀ c k)) k

lemma piece_mem (c : ℤ × (Fin 2 → ℤ)) (k : Fin (cellMesh β A a₀ c).length) (l : Fin 3) :
    piece β A a₀ c k l ∈ sq c.1 c.2 :=
  tri_piece_subset c k (subset_convexHull ℝ _ (mem_range_self l))

lemma one_side (c : ℤ × (Fin 2 → ℤ)) (k : Fin (cellMesh β A a₀ c).length) (i : Fin 2) (σ : Bool) :
    (∀ l, (c.2 i + if σ then 1 else 0) * (2 : ℝ) ^ c.1 ≤ piece β A a₀ c k l i) ∨
      ∀ l, piece β A a₀ c k l i ≤ (c.2 i + if σ then 1 else 0) * (2 : ℝ) ^ c.1 := by
  cases σ
  · exact .inl fun l ↦ by simpa using (mem_sq.1 (piece_mem c k l) i).1
  · exact .inr fun l ↦ by simpa using (mem_sq.1 (piece_mem c k l) i).2

/-- The vertices on the sides of the square are on the grid. -/
lemma onGrid_piece {c : ℤ × (Fin 2 → ℤ)} (hc : Cell β A a₀ c)
    (k : Fin (cellMesh β A a₀ c).length) (i : Fin 2) (σ : Bool) :
    OnGrid (piece β A a₀ c k) i ((c.2 i + if σ then 1 else 0) * (2 : ℝ) ^ c.1)
      ((2 : ℝ) ^ c.1 / num β A a₀ c i σ) := by
  classical
  have h := (onGrid_meshOf _ _ k i (xor σ (flip c.2 i))).place (s := (2 : ℝ) ^ c.1) (n := c.2)
    (f := flip c.2) (by positivity) (cntSide_pos _ _ _ _)
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at h
  have e : cntSide (decide (Fine β A a₀ c 0 (outer c.2 0))) (decide (Fine β A a₀ c 1 (outer c.2 1)))
      i (xor σ (flip c.2 i)) = num β A a₀ c i σ := by
    by_cases hσ : σ = outer c.2 i
    · subst hσ
      fin_cases i
      · simp [cntSide, flip, num]
      · simp [cntSide, flip, num]
    · rw [num_not_fine (not_fine hc hσ)]
      have hσ' : σ = !(outer c.2 i) := by
        cases σ <;> cases h : outer c.2 i <;> simp_all
      subst hσ'
      fin_cases i
      · simp [cntSide, flip]
      · simp [cntSide, flip]
  rw [e] at h
  exact h

/-! ### The triangulation -/

/-- Two triangles in different squares. -/
theorem conform_ne (hA : 0 < A) (ha : 0 ≤ a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) {c c' : ℤ × (Fin 2 → ℤ)} (hc : Cell β A a₀ c)
    (hc' : Cell β A a₀ c') (hne : c ≠ c') (hle : c'.1 ≤ c.1)
    (k : Fin (cellMesh β A a₀ c).length) (k' : Fin (cellMesh β A a₀ c').length) :
    tri (piece β A a₀ c k) ∩ tri (piece β A a₀ c' k') =
      convexHull ℝ (range (piece β A a₀ c k) ∩ range (piece β A a₀ c' k')) := by
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro z ⟨hz, hz'⟩
  obtain ⟨i, σ, σ', s1, s2, h⟩ := touch hA ha ha' hβ hc hc' hne hle (tri_piece_subset c k hz)
    (tri_piece_subset c' k' hz')
  have hg := onGrid_piece hc k i σ
  have hg' := onGrid_piece hc' k' i σ'
  have hn : (0 : ℝ) < num β A a₀ c i σ := by exact_mod_cast num_pos c i σ
  have hn' : (0 : ℝ) < num β A a₀ c' i σ' := by exact_mod_cast num_pos c' i σ'
  have h0 : 0 < (2 : ℝ) ^ c.1 / num β A a₀ c i σ := by positivity
  have h0' : 0 < (2 : ℝ) ^ c'.1 / num β A a₀ c' i σ' := by positivity
  rcases h with ⟨τ, τ', t1, t2⟩ | h
  · -- a common corner
    refine subset_convexHull ℝ _ ⟨?_, ?_⟩
    · refine hg.mem_range h0 (one_side c k i σ) hz s1
        (t := num β A a₀ c i σ * (c.2 (i + 1) + if τ then 1 else 0)) ?_
      rw [t1]
      push_cast
      field_simp
    · refine hg'.mem_range h0' (one_side c' k' i σ') hz' s2
        (t := num β A a₀ c' i σ' * (c'.2 (i + 1) + if τ' then 1 else 0)) ?_
      rw [t2]
      push_cast
      field_simp
  · -- a common side
    have hs' := one_side c' k' i σ'
    rw [← h, ← s2, s1] at hg'
    rw [← s2, s1] at hs'
    exact hg.mem_inter hg' h0 (one_side c k i σ) hs' hz hz' s1

variable (β A a₀) in
/-- The index of a triangle: a square and a triangle of its triangulation. -/
abbrev Idx : Type := Σ c : {c : ℤ × (Fin 2 → ℤ) // Cell β A a₀ c}, Fin (cellMesh β A a₀ c.1).length

variable (β A a₀) in
/-- **The triangles.** -/
noncomputable def T (t : Idx β A a₀) : Fin 3 → ℝ² := piece β A a₀ t.1.1 t.2

/-- **The triangles cover the set `β > 0`.** -/
theorem iUnion_T (hA : 0 < A) (ha : 0 < a₀) (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) :
    ⋃ t, tri (T β A a₀ t) = {z | 0 < β z} := by
  ext z
  rw [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨c, hc⟩, k⟩, hz⟩
    have h1 := hc.small hA.le z (tri_piece_subset c k hz)
    have h2 : 0 < (2 : ℝ) ^ c.1 * A := by positivity
    exact pos_of_mul_pos_right (h2.trans_le h1) ha.le
  · intro hz
    obtain ⟨k, hk⟩ := exists_maxi hA ha hβ hz
    have hc : Cell β A a₀ (k - 1, pos (k - 1) z) := by
      rw [Cell, par_pos]
      simpa using hk
    have h1 := mem_sq_pos (k - 1) z
    rw [← iUnion_piece (β := β) (A := A) (a₀ := a₀) (k - 1, pos (k - 1) z), mem_iUnion] at h1
    obtain ⟨l, hl⟩ := h1
    exact ⟨⟨⟨_, hc⟩, l⟩, hl⟩

/-- **The triangulation is conforming**: two triangles meet in the convex hull of the common
vertices, so in a common edge, in a common vertex, or not at all. -/
theorem conform_T (hA : 0 < A) (ha : 0 ≤ a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) {t t' : Idx β A a₀} (hne : t ≠ t') :
    tri (T β A a₀ t) ∩ tri (T β A a₀ t') =
      convexHull ℝ (range (T β A a₀ t) ∩ range (T β A a₀ t')) := by
  obtain ⟨⟨c, hc⟩, k⟩ := t
  obtain ⟨⟨c', hc'⟩, k'⟩ := t'
  change tri (piece β A a₀ c k) ∩ tri (piece β A a₀ c' k') =
    convexHull ℝ (range (piece β A a₀ c k) ∩ range (piece β A a₀ c' k'))
  by_cases h : c = c'
  · subst h
    have hk : k ≠ k' := fun h ↦ hne (by rw [h])
    have hi : Function.Injective (place ((2 : ℝ) ^ c.1) c.2 (flip c.2)) :=
      place_injective (by positivity)
    rw [piece, piece, tri_place, tri_place, ← image_inter hi,
      (acuteMesh_cell β A a₀ c).conform k k' hk, image_convexHull_place, image_inter hi, range_comp,
      range_comp]
  · rcases le_total c'.1 c.1 with hle | hle
    · exact conform_ne hA ha ha' hβ hc hc' h hle k k'
    · rw [inter_comm, conform_ne hA ha ha' hβ hc' hc (Ne.symm h) hle k' k, inter_comm]

/-- **The triangles are acute.** -/
theorem acute_T (t : Idx β A a₀) (l : Fin 3) :
    0 < ⟪T β A a₀ t (l + 1) - T β A a₀ t l, T β A a₀ t (l + 2) - T β A a₀ t l⟫ := by
  rw [T, piece, Function.comp_apply, Function.comp_apply, Function.comp_apply, inner_place]
  exact mul_pos (by positivity) ((acuteMesh_cell β A a₀ t.1.1).acute t.2 l)

/-- The triangles are not degenerate. -/
theorem orient_T (t : Idx β A a₀) : orient (T β A a₀ t 0) (T β A a₀ t 1) (T β A a₀ t 2) ≠ 0 := by
  rw [T, piece, Function.comp_apply, Function.comp_apply, Function.comp_apply, orient_place]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (by positivity))
    ((acuteMesh_cell β A a₀ t.1.1).pos t.2).ne'
  all_goals split_ifs <;> norm_num

/-- **Finitely many shapes.** Up to a similarity, the triangle is one of the triangles of the four
integer triangulations. -/
theorem shape_T (t : Idx β A a₀) : ∃ q ∈ mesh0 ++ mesh1 ++ mesh2 ++ mesh3,
    T β A a₀ t = place ((2 : ℝ) ^ t.1.1.1) t.1.1.2 (flip t.1.1.2) ∘ q.real := by
  refine ⟨_, ?_, rfl⟩
  have h : ∀ r b, ∀ q ∈ meshOf r b, q ∈ mesh0 ++ mesh1 ++ mesh2 ++ mesh3 := fun r b q hq ↦ by
    cases r <;> cases b <;> simp [meshOf] at hq <;> simp [hq]
  exact h _ _ _ (List.get_mem _ _)

/-- **The size of the triangles.** With `l` the side of the square, `2 l ≤ a₀ β / A ≤ (4 + 8 a₀) l`
on the triangle, as in [CM], Section 4.1. -/
theorem size_T (hA : 0 ≤ A) (ha : 0 ≤ a₀) (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖)
    (t : Idx β A a₀) {z : ℝ²} (hz : z ∈ tri (T β A a₀ t)) :
    2 * (2 : ℝ) ^ t.1.1.1 * A ≤ a₀ * β z ∧ a₀ * β z ≤ (4 + 8 * a₀) * 2 ^ t.1.1.1 * A := by
  obtain ⟨h1, h2⟩ := t.1.2.size hA ha hβ (sq_subset_par _ _ (tri_piece_subset _ _ hz))
  rw [zpow_add_one₀ two_ne_zero] at h1 h2
  constructor <;> linarith

/-- **The triangulation is locally finite.** -/
theorem locallyFinite_T (hA : 0 < A) (ha : 0 < a₀) (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) {z : ℝ²}
    (hz : 0 < β z) : ∃ U ∈ 𝓝 z, {t | (tri (T β A a₀ t) ∩ U).Nonempty}.Finite := by
  have hr : 0 < β z / (2 * A) := by positivity
  refine ⟨Metric.ball z (β z / (2 * A)), Metric.ball_mem_nhds z hr, ?_⟩
  have hb : ∀ w ∈ Metric.ball z (β z / (2 * A)), β z / 2 ≤ β w ∧ β w ≤ 2 * β z := fun w hw ↦ by
    have h1 := abs_le.1 (hβ w z)
    rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hw
    constructor <;> linarith
  -- the sizes are bounded from above and from below
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (a₀ * β z / A) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < a₀ * β z / (2 * (4 + 8 * a₀) * A)) (by norm_num : (1 / 2 : ℝ) < 1)
  have hM' : (2 : ℝ) ^ (-(M : ℤ)) < a₀ * β z / (2 * (4 + 8 * a₀) * A) := by
    rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
  rw [lt_div_iff₀ (by positivity)] at hM'
  rw [div_lt_iff₀ hA] at hN
  -- the positions are bounded
  set B : ℤ → Set (Fin 2 → ℤ) := fun j ↦ univ.pi fun i ↦
    Icc (⌊(z i - β z / (2 * A)) / (2 : ℝ) ^ j⌋ - 1) ⌈(z i + β z / (2 * A)) / (2 : ℝ) ^ j⌉ with hB
  have hfin : (⋃ j ∈ Icc (-(M : ℤ)) N, (fun n ↦ (j, n)) '' B j).Finite :=
    (finite_Icc _ _).biUnion fun j _ ↦ (Finite.pi fun i ↦ finite_Icc _ _).image _
  have hfin' : {c : {c : ℤ × (Fin 2 → ℤ) // Cell β A a₀ c} |
      c.1 ∈ ⋃ j ∈ Icc (-(M : ℤ)) N, (fun n ↦ (j, n)) '' B j}.Finite :=
    hfin.preimage Subtype.val_injective.injOn
  refine (hfin'.sigma (t := fun _ ↦ univ) fun _ _ ↦ finite_univ).subset ?_
  rintro ⟨⟨c, hc⟩, k⟩ ⟨w, hw, hwU⟩
  refine ⟨?_, mem_univ _⟩
  obtain ⟨h1, h2⟩ := size_T hA.le ha.le hβ ⟨⟨c, hc⟩, k⟩ hw
  obtain ⟨h3, h4⟩ := hb w hwU
  change 2 * (2 : ℝ) ^ c.1 * A ≤ _ at h1
  change _ ≤ (4 + 8 * a₀) * 2 ^ c.1 * A at h2
  have j1 : -(M : ℤ) ≤ c.1 := by
    refine (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ?_
    have h5 : a₀ * (β z / 2) ≤ a₀ * β w := by gcongr
    have h6 : 0 < 2 * (4 + 8 * a₀) * A := by positivity
    exact le_of_mul_le_mul_right (by linarith) h6
  have j2 : c.1 ≤ N := by
    refine (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ?_
    have h5 : a₀ * β w ≤ a₀ * (2 * β z) := by gcongr
    rw [zpow_natCast]
    exact le_of_mul_le_mul_right (by linarith) hA
  simp only [mem_ofPred_eq, mem_iUnion, mem_image]
  refine ⟨c.1, ⟨j1, j2⟩, c.2, fun i _ ↦ ?_, rfl⟩
  have hu : (0 : ℝ) < 2 ^ c.1 := by positivity
  obtain ⟨h5, h6⟩ := mem_sq.1 (tri_piece_subset c k hw) i
  have h7 : |w i - z i| < β z / (2 * A) := by
    rw [Metric.mem_ball, dist_eq_norm] at hwU
    exact (PiLp.norm_apply_le (w - z) i).trans_lt hwU
  obtain ⟨h8, h9⟩ := abs_lt.1 h7
  constructor
  · have h10 : (z i - β z / (2 * A)) / (2 : ℝ) ^ c.1 ≤ c.2 i + 1 := by
      rw [div_le_iff₀ hu]
      linarith
    have h11 := Int.floor_le_floor h10
    rw [Int.floor_add_one, Int.floor_intCast] at h11
    linarith
  · have h10 : (c.2 i : ℝ) ≤ (z i + β z / (2 * A)) / (2 : ℝ) ^ c.1 := by
      rw [le_div_iff₀ hu]
      linarith
    exact_mod_cast h10.trans (Int.le_ceil _)

/-! ### Translations -/

/-- The translation in units of `2 ^ k`, for the vector `2 ^ K w`. -/
def sh (K : ℤ) (w : Fin 2 → ℤ) (k : ℤ) (i : Fin 2) : ℤ := 2 ^ (K - k).toNat * w i

lemma sh_real {K k : ℤ} (hk : k ≤ K) (w : Fin 2 → ℤ) (i : Fin 2) :
    (sh K w k i : ℝ) * 2 ^ k = 2 ^ K * w i := by
  have h : ((K - k).toNat : ℤ) = K - k := Int.toNat_of_nonneg (by omega)
  rw [sh]
  push_cast
  rw [← zpow_natCast, h, zpow_sub₀ two_ne_zero]
  field_simp

lemma sh_succ {K k : ℤ} (hk : k + 1 ≤ K) (w : Fin 2 → ℤ) (i : Fin 2) :
    sh K w k i = 2 * sh K w (k + 1) i := by
  have h : (K - k).toNat = (K - (k + 1)).toNat + 1 := by omega
  rw [sh, sh, h, pow_succ]
  ring

lemma par_add_sh {K k : ℤ} (hk : k + 1 ≤ K) (w m : Fin 2 → ℤ) :
    par (m + sh K w k) = par m + sh K w (k + 1) := by
  ext i
  rw [par, Pi.add_apply, Pi.add_apply, sh_succ hk, par]
  omega

lemma mem_sq_add {K k : ℤ} (hk : k ≤ K) {w m : Fin 2 → ℤ} {v z : ℝ²}
    (hv : ∀ i, v i = 2 ^ K * w i) : z ∈ sq k (m + sh K w k) ↔ z - v ∈ sq k m := by
  simp only [mem_sq, Pi.add_apply, PiLp.sub_apply]
  refine forall_congr' fun i ↦ ?_
  have h := sh_real hk w i
  rw [← hv] at h
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

section Translate

variable {K : ℤ} {w : Fin 2 → ℤ} {v : ℝ²}

lemma small_add (hv : ∀ i, v i = 2 ^ K * w i) (hper : ∀ z, β (z + v) = β z) {k : ℤ} (hk : k ≤ K)
    (m : Fin 2 → ℤ) : Small β A a₀ k (m + sh K w k) ↔ Small β A a₀ k m := by
  constructor
  · intro h z hz
    rw [← hper]
    exact h _ ((mem_sq_add hk hv).2 (by rwa [add_sub_cancel_right]))
  · intro h z hz
    have h1 := h _ ((mem_sq_add hk hv).1 hz)
    rwa [← hper, sub_add_cancel] at h1

/-- Large squares do not have the property. -/
lemma not_small (hA : 0 < A) (hK : ∀ z, a₀ * β z ≤ 2 ^ K * A) {k : ℤ} (hk : K < k)
    (m : Fin 2 → ℤ) : ¬ Small β A a₀ k m := fun h ↦ by
  have hu : (0 : ℝ) < 2 ^ k := by positivity
  have h1 := (h (WithLp.toLp 2 fun i ↦ m i * (2 : ℝ) ^ k) (mem_sq.2 fun i ↦
    ⟨le_rfl, by change (m i : ℝ) * 2 ^ k ≤ _; linarith⟩)).trans (hK _)
  have h2 : (2 : ℝ) ^ K < 2 ^ k := zpow_lt_zpow_right₀ (by norm_num) hk
  exact absurd (le_of_mul_le_mul_right h1 hA) (not_le.2 h2)

lemma maxi_add (hA : 0 < A) (hv : ∀ i, v i = 2 ^ K * w i) (hper : ∀ z, β (z + v) = β z)
    (hK : ∀ z, a₀ * β z ≤ 2 ^ K * A) {k : ℤ} (hk : k ≤ K) (m : Fin 2 → ℤ) :
    Maxi β A a₀ k (m + sh K w k) ↔ Maxi β A a₀ k m := by
  rw [Maxi, Maxi, small_add hv hper hk]
  refine and_congr_right fun _ ↦ not_congr ?_
  rcases lt_or_ge K (k + 1) with h | h
  · exact iff_of_false (not_small hA hK h _) (not_small hA hK h _)
  · rw [par_add_sh h, small_add hv hper h]

/-- **Translations.** If `β` is invariant under the translation by `v ∈ 2 ^ K ℤ²`, and
`a₀ β / A ≤ 2 ^ K`, then the triangulation is invariant. At the first step of the construction `β`
is constant, and with the period as unit of length one can take `K = 0`. -/
theorem translate_idx (hA : 0 < A) (hv : ∀ i, v i = 2 ^ K * w i) (hper : ∀ z, β (z + v) = β z)
    (hK : ∀ z, a₀ * β z ≤ 2 ^ K * A) (t : Idx β A a₀) :
    ∃ t' : Idx β A a₀, T β A a₀ t' = (fun l ↦ T β A a₀ t l + v) ∧ t.1.1.1 + 1 ≤ K ∧
      t'.1.1 = (t.1.1.1, t.1.1.2 + sh K w t.1.1.1) := by
  classical
  obtain ⟨⟨⟨j, n⟩, hc⟩, k⟩ := t
  have hj : j + 1 ≤ K := by
    by_contra h
    exact not_small hA hK (not_le.1 h) _ hc.1
  have hj' : j ≤ K := by omega
  have hc' : Cell β A a₀ (j, n + sh K w j) := by
    rw [Cell, par_add_sh hj, maxi_add hA hv hper hK hj]
    exact hc
  have ho : outer (n + sh K w j) = outer n := funext fun i ↦ by
    rw [outer, outer, Pi.add_apply, sh_succ hj]
    congr 1
    exact propext (by omega)
  have hf : ∀ i σ, Fine β A a₀ (j, n + sh K w j) i σ ↔ Fine β A a₀ (j, n) i σ := fun i σ ↦ by
    have e : nbr (n + sh K w j) i σ = nbr n i σ + sh K w j := by
      refine ext_int i ?_ ?_
      · rw [Pi.add_apply, nbr_same, nbr_same, Pi.add_apply]
        cases σ <;> simp <;> ring
      · rw [Pi.add_apply, nbr_other, nbr_other, Pi.add_apply]
    rw [Fine, Fine, e]
    exact maxi_add hA hv hper hK hj' _
  have hm : cellMesh β A a₀ (j, n + sh K w j) = cellMesh β A a₀ (j, n) := by
    simp only [cellMesh, hf, ho]
  have hl : (cellMesh β A a₀ (j, n)).length = (cellMesh β A a₀ (j, n + sh K w j)).length := by
    rw [hm]
  refine ⟨⟨⟨_, hc'⟩, Fin.cast hl k⟩, funext fun l ↦ ?_, hj, rfl⟩
  have hg : (cellMesh β A a₀ (j, n + sh K w j)).get (Fin.cast hl k) =
      (cellMesh β A a₀ (j, n)).get k := by
    simp only [List.get_eq_getElem, Fin.val_cast]
    congr 1
  have hfl : flip (n + sh K w j) = flip n := by
    ext i
    rw [flip, flip, ho]
  change place _ (n + sh K w j) (flip (n + sh K w j)) (ITri.real _ l) =
    place _ n (flip n) (ITri.real _ l) + v
  rw [hg, hfl]
  ext i
  have h := sh_real hj' w i
  rw [← hv] at h
  rw [PiLp.add_apply, place_apply, place_apply, Pi.add_apply, ← h]
  push_cast
  ring

theorem translate_T (hA : 0 < A) (hv : ∀ i, v i = 2 ^ K * w i) (hper : ∀ z, β (z + v) = β z)
    (hK : ∀ z, a₀ * β z ≤ 2 ^ K * A) {P : Fin 3 → ℝ²} (hP : P ∈ range (T β A a₀)) :
    (fun l ↦ P l + v) ∈ range (T β A a₀) := by
  obtain ⟨t, rfl⟩ := hP
  obtain ⟨t', h, -⟩ := translate_idx hA hv hper hK t
  exact ⟨t', h⟩

end Translate

end Dyadic

end Confinement
