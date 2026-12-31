/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Global

/-!
# The angles of the triangulation

The angles of the triangles are those of the finitely many integer triangles. A triangle is used
only via the cotangents of its angles.
-/

open Set
open scoped RealInnerProductSpace

namespace Confinement

namespace Dyadic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The vertex `l` of an integer triangle. -/
def vert (q : ITri) : Fin 3 → ℤ × ℤ := ![q.1, q.2.1, q.2.2]

/-- The cotangent of the angle at the vertex `l` of an integer triangle. -/
noncomputable def cotI (q : ITri) (l : Fin 3) : ℝ :=
  idot (vert q l) (vert q (l + 1)) (vert q (l + 2)) /
    iorient (vert q (l + 1)) (vert q (l + 2)) (vert q l)

lemma real_eq (q : ITri) (l : Fin 3) : q.real l = ipt (vert q l) := by fin_cases l <;> rfl

/-- The cotangent of the angle at the vertex `l` of a triangle in the plane. -/
noncomputable def cotAt (P : Fin 3 → ℝ²) (l : Fin 3) : ℝ :=
  ⟪P (l + 1) - P l, P (l + 2) - P l⟫ / |orient (P 0) (P 1) (P 2)|

variable {β : ℝ² → ℝ} {A a₀ : ℝ}

/-- The integer triangle for the index `t`. -/
noncomputable def itri (t : Idx β A a₀) : ITri := (cellMesh β A a₀ t.1.1).get t.2

lemma itri_mem (t : Idx β A a₀) : itri t ∈ cellMesh β A a₀ t.1.1 := List.get_mem _ _

lemma T_eq (t : Idx β A a₀) (l : Fin 3) :
    T β A a₀ t l = place ((2 : ℝ) ^ t.1.1.1) t.1.1.2 (flip t.1.1.2) (ipt (vert (itri t) l)) := by
  rw [← real_eq]
  rfl

lemma cotI_eq (t : Idx β A a₀) (l : Fin 3) : cotI (itri t) l = cotAt (T β A a₀ t) l := by
  have h1 := (acuteMesh_cell β A a₀ t.1.1).pos t.2
  change 0 < orient ((itri t).real 0) ((itri t).real 1) ((itri t).real 2) at h1
  have e : orient ((itri t).real (l + 1)) ((itri t).real (l + 2)) ((itri t).real l) =
      orient ((itri t).real 0) ((itri t).real 1) ((itri t).real 2) := by
    fin_cases l
    · change orient ((itri t).real 1) ((itri t).real 2) ((itri t).real 0) = _
      simp only [orient]
      ring
    · change orient ((itri t).real 2) ((itri t).real 0) ((itri t).real 1) = _
      simp only [orient]
      ring
    · rfl
  have hu : (0 : ℝ) < ((2 : ℝ) ^ t.1.1.1 / 16) ^ 2 := by positivity
  have e2 : |orient (T β A a₀ t 0) (T β A a₀ t 1) (T β A a₀ t 2)| = ((2 : ℝ) ^ t.1.1.1 / 16) ^ 2 *
      orient ((itri t).real 0) ((itri t).real 1) ((itri t).real 2) := by
    rw [T_eq, T_eq, T_eq, orient_place, ← real_eq, ← real_eq, ← real_eq, abs_mul, abs_mul, abs_mul,
      abs_of_pos h1, abs_of_pos hu]
    split_ifs <;> simp
  rw [cotAt, e2, T_eq, T_eq, T_eq, inner_place, mul_div_mul_left _ _ hu.ne', ← e]
  rw [real_eq, real_eq, real_eq, orient_ipt, cotI, inner_ipt]

/-- A common point of two different squares is on a side of both. -/
lemma onSide_of_mem (hA : 0 < A) (ha : 0 ≤ a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) {c c' : ℤ × (Fin 2 → ℤ)} (hc : Cell β A a₀ c)
    (hc' : Cell β A a₀ c') (hne : c ≠ c') {z : ℝ²} (hz : z ∈ sq c.1 c.2) (hz' : z ∈ sq c'.1 c'.2) :
    ∃ i σ, OnSide c i σ z := by
  rcases le_total c'.1 c.1 with h | h
  · obtain ⟨i, σ, σ', h1, -, -⟩ := touch hA ha ha' hβ hc hc' hne h hz hz'
    exact ⟨i, σ, h1⟩
  · obtain ⟨i, σ, σ', -, h1, -⟩ := touch hA ha ha' hβ hc' hc (Ne.symm hne) h hz' hz
    exact ⟨i, σ', h1⟩

/-- The edge of `t` opposite to the vertex `l` is the edge of `u` opposite to `m`. -/
def SameEdge (P Q : Fin 3 → ℝ²) (l m : Fin 3) : Prop :=
  (P (l + 1) = Q (m + 1) ∧ P (l + 2) = Q (m + 2)) ∨ (P (l + 1) = Q (m + 2) ∧ P (l + 2) = Q (m + 1))

end Dyadic

end Confinement
