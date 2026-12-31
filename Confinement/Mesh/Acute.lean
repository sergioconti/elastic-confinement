/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.AcuteData
import Confinement.Mesh.Tiling

/-!
# The acute triangulations

[CM], Figure 4.1. We check that the three families of triangles are conforming triangulations of the
square, that all angles are acute, and that the vertices on the boundary are those prescribed. The
conditions are relations between integers. They are checked by the kernel.
-/

open Set
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Twice the oriented area, for integer points. -/
def iorient (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The scalar product `(b - a) · (c - a)`. -/
def idot (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)

namespace ITri

/-- The vertices. -/
def verts (t : ITri) : List (ℤ × ℤ) := [t.1, t.2.1, t.2.2]

/-- The oriented edges. -/
def edges (t : ITri) : List ((ℤ × ℤ) × (ℤ × ℤ)) := [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

/-- The line `e` separates `t` and `t'`, and the vertices of one of them on this line are common. -/
def sepBy (t t' : ITri) (e : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  decide (e.1 ≠ e.2) && t.verts.all (fun p ↦ decide (0 ≤ iorient e.1 e.2 p)) &&
    t'.verts.all (fun p ↦ decide (iorient e.1 e.2 p ≤ 0)) &&
    (t.verts.all (fun p ↦ decide (iorient e.1 e.2 p ≠ 0) || t'.verts.contains p) ||
      t'.verts.all (fun p ↦ decide (iorient e.1 e.2 p ≠ 0) || t.verts.contains p))

/-- The lines which are tried in `sep`: the edges, and the vertical and horizontal lines through the
vertices. The latter are needed for two triangles whose edges are on the same two lines. -/
def lines (t : ITri) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  t.edges ++ t.verts.map (fun p ↦ (p, (p.1, p.2 + 1))) ++ t.verts.map fun p ↦ (p, (p.1 + 1, p.2))

/-- One of the lines separates the two triangles. -/
def sep (t t' : ITri) : Bool := t.lines.any (sepBy t t') || t'.lines.any (sepBy t' t)

/-- The triangle is oriented and acute, and it is contained in `[0, N]²`. -/
def acute (N : ℤ) (t : ITri) : Bool :=
  decide (0 < iorient t.1 t.2.1 t.2.2) && decide (0 < idot t.1 t.2.1 t.2.2) &&
    decide (0 < idot t.2.1 t.2.2 t.1) && decide (0 < idot t.2.2 t.1 t.2.1) &&
    t.verts.all (fun p ↦ decide (0 ≤ p.1) && decide (p.1 ≤ N) && decide (0 ≤ p.2) &&
      decide (p.2 ≤ N))

end ITri

/-- All pairs are separated. -/
def sepAll : List ITri → Bool
  | [] => true
  | t :: l => l.all t.sep && sepAll l

/-- The oriented boundary edges of `[0, N]²`, if the bottom and the right side are divided into `m`
and `k` intervals, and the other two sides into two. -/
def bdEdges (N : ℤ) (m k : ℕ) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((List.range m).map fun j ↦ ((N * j / m, 0), (N * (j + 1) / m, 0))) ++
  ((List.range k).map fun j ↦ ((N, N * j / k), (N, N * (j + 1) / k))) ++
  ((List.range 2).map fun j ↦ ((N - N * j / 2, N), (N - N * (j + 1) / 2, N))) ++
  ((List.range 2).map fun j ↦ ((0, N - N * j / 2), (0, N - N * (j + 1) / 2)))

/-- Every edge is either on the boundary or it is also an edge of a second triangle, with the
opposite orientation. All boundary edges occur. -/
def edgesOk (l : List ITri) (b : List ((ℤ × ℤ) × (ℤ × ℤ))) : Bool :=
  let E := l.flatMap ITri.edges
  E.all (fun e ↦ b.contains e || E.contains (e.2, e.1)) && b.all E.contains

/-- The conditions which are checked. -/
def checkMesh (l : List ITri) (m k : ℕ) : Bool :=
  l.all (ITri.acute 16) && sepAll l && edgesOk l (bdEdges 16 m k) &&
    decide ((l.map fun t ↦ iorient t.1 t.2.1 t.2.2).sum = 2 * 16 ^ 2)

theorem checkMesh0 : checkMesh mesh0 2 2 = true := by decide +kernel

theorem checkMesh1 : checkMesh mesh1 4 2 = true := by decide +kernel

theorem checkMesh2 : checkMesh mesh2 4 4 = true := by decide +kernel

theorem checkMesh3 : checkMesh mesh3 2 4 = true := by decide +kernel

/-! ### The triangulations in the plane -/

/-- An integer point as a point of the plane. -/
def ipt (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]

lemma ipt_injective : Function.Injective ipt := fun p q h ↦ by
  have h0 : (p.1 : ℝ) = q.1 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (p.2 : ℝ) = q.2 := congrFun (congrArg WithLp.ofLp h) 1
  exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

lemma orient_ipt (a b c : ℤ × ℤ) : orient (ipt a) (ipt b) (ipt c) = iorient a b c := by
  simp only [orient, ipt, iorient, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast
  ring

lemma inner_ipt (a b c : ℤ × ℤ) : ⟪ipt b - ipt a, ipt c - ipt a⟫ = idot a b c := by
  simp only [idot, ipt, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

/-- The vertices of a triangle as points of the plane. -/
def ITri.real (t : ITri) : Fin 3 → ℝ² := ![ipt t.1, ipt t.2.1, ipt t.2.2]

lemma ITri.forall_real {t : ITri} {p : ℝ² → Prop} :
    (∀ k, p (t.real k)) ↔ ∀ q ∈ t.verts, p (ipt q) := by
  simp [Fin.forall_fin_succ, ITri.real, ITri.verts]

lemma ITri.mem_range_real {t : ITri} {q : ℤ × ℤ} : ipt q ∈ range t.real ↔ q ∈ t.verts := by
  simp only [mem_range, Fin.exists_fin_succ, ITri.real, ITri.verts, List.mem_cons,
    List.not_mem_nil, or_false]
  simp [ipt_injective.eq_iff, eq_comm (b := q)]

lemma ITri.orient_nonneg {t : ITri} {a b : ℤ × ℤ} (h : ∀ q ∈ t.verts, 0 ≤ iorient a b q)
    (k : Fin 3) : 0 ≤ orient (ipt a) (ipt b) (t.real k) :=
  (ITri.forall_real (p := fun z ↦ 0 ≤ orient (ipt a) (ipt b) z)).2 (fun q hq ↦ by
    rw [orient_ipt]
    exact_mod_cast h q hq) k

lemma ITri.orient_nonpos {t : ITri} {a b : ℤ × ℤ} (h : ∀ q ∈ t.verts, iorient a b q ≤ 0)
    (k : Fin 3) : orient (ipt a) (ipt b) (t.real k) ≤ 0 :=
  (ITri.forall_real (p := fun z ↦ orient (ipt a) (ipt b) z ≤ 0)).2 (fun q hq ↦ by
    rw [orient_ipt]
    exact_mod_cast h q hq) k

lemma sum_get (g : ITri → ℤ) : ∀ l : List ITri, ∑ i : Fin l.length, g (l.get i) = (l.map g).sum
  | [] => rfl
  | t :: l => by
    rw [List.map_cons, List.sum_cons, ← sum_get g l]
    exact Fin.sum_univ_succ _

/-- The square `[0, N]²`. -/
def meshSquare (N : ℝ) : Set ℝ² := {z | ∀ i, z i ∈ Icc 0 N}

lemma mem_meshSquare {N : ℝ} {z : ℝ²} : z ∈ meshSquare N ↔ ∀ i, z i ∈ Icc 0 N := Iff.rfl

lemma convex_meshSquare (N : ℝ) : Convex ℝ (meshSquare N) := fun _ hx _ hy _ _ ha hb hab i ↦
  (convex_Icc (0 : ℝ) N) (hx i) (hy i) ha hb hab

lemma interior_meshSquare {N : ℝ} (hN : 0 < N) : (interior (meshSquare N)).Nonempty := by
  have ho : IsOpen {z : ℝ² | ∀ i, z i ∈ Ioo 0 N} := by
    have h1 : {z : ℝ² | ∀ i, z i ∈ Ioo 0 N} = ⋂ i, (fun z : ℝ² ↦ z i) ⁻¹' Ioo 0 N := by
      ext z
      simp
    rw [h1]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (by fun_prop)
  refine ⟨!₂[N / 2, N / 2], interior_maximal (fun z hz ↦
    mem_meshSquare.2 fun i ↦ Ioo_subset_Icc_self (mem_ofPred_eq ▸ hz i)) ho ?_⟩
  intro i
  fin_cases i <;> constructor <;> simp <;> linarith

/-- The two halves of the square. -/
lemma meshSquare_subset {N : ℝ} (hN : 0 < N) : meshSquare N ⊆
    tri ![!₂[0, 0], !₂[N, 0], !₂[N, N]] ∪ tri ![!₂[0, 0], !₂[N, N], !₂[0, N]] := by
  intro z hz
  obtain ⟨a0, a1⟩ := hz 0
  obtain ⟨b0, b1⟩ := hz 1
  rcases le_total (z 1) (z 0) with h | h
  · refine .inl (mem_tri.2 ⟨![1 - z 0 / N, (z 0 - z 1) / N, z 1 / N], ?_, ?_, ?_⟩)
    · intro k
      fin_cases k
      · exact sub_nonneg.2 ((div_le_one hN).2 a1)
      · exact div_nonneg (sub_nonneg.2 h) hN.le
      · exact div_nonneg b0 hN.le
    · simp [Fin.sum_univ_three]
      field_simp
      ring
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_three] <;> field_simp; ring
  · refine .inr (mem_tri.2 ⟨![1 - z 1 / N, z 0 / N, (z 1 - z 0) / N], ?_, ?_, ?_⟩)
    · intro k
      fin_cases k
      · exact sub_nonneg.2 ((div_le_one hN).2 b1)
      · exact div_nonneg a0 hN.le
      · exact div_nonneg (sub_nonneg.2 h) hN.le
    · simp [Fin.sum_univ_three]
      field_simp
      ring
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_three] <;> field_simp; ring

lemma ITri.sep_of_sepBy {t t' : ITri} {e : (ℤ × ℤ) × (ℤ × ℤ)} (h : t.sepBy t' e = true) :
    ∃ a b, a ≠ b ∧ (Sep a b t.real t'.real ∨ Sep a b t'.real t.real) := by
  simp only [ITri.sepBy, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have hrev : ∀ c, orient (ipt e.2) (ipt e.1) c = -orient (ipt e.1) (ipt e.2) c := fun c ↦ by
    simp only [orient]
    ring
  rcases h3 with h3 | h3
  · refine ⟨ipt e.1, ipt e.2, ipt_injective.ne h0, .inl ⟨?_, ?_, ?_⟩⟩
    · exact ITri.orient_nonneg h1
    · exact ITri.orient_nonpos h2
    · refine (ITri.forall_real (t := t)
        (p := fun z ↦ orient (ipt e.1) (ipt e.2) z = 0 → z ∈ range t'.real)).2 fun q hq hz ↦ ?_
      rw [orient_ipt] at hz
      exact ITri.mem_range_real.2 ((h3 q hq).resolve_left (not_not.2 (by exact_mod_cast hz)))
  · refine ⟨ipt e.2, ipt e.1, ipt_injective.ne h0.symm, .inr ⟨?_, ?_, ?_⟩⟩
    · exact fun k ↦ by
        rw [hrev, neg_nonneg]
        exact ITri.orient_nonpos h2 k
    · exact fun k ↦ by
        rw [hrev, neg_nonpos]
        exact ITri.orient_nonneg h1 k
    · refine (ITri.forall_real (t := t')
        (p := fun z ↦ orient (ipt e.2) (ipt e.1) z = 0 → z ∈ range t.real)).2 fun q hq hz ↦ ?_
      rw [hrev, orient_ipt, neg_eq_zero] at hz
      exact ITri.mem_range_real.2 ((h3 q hq).resolve_left (not_not.2 (by exact_mod_cast hz)))

/-- The two triangles are separated by a line, in one of the two orders. -/
def SepTri (t t' : ITri) : Prop :=
  ∃ a b, a ≠ b ∧ (Sep a b t.real t'.real ∨ Sep a b t'.real t.real)

lemma SepTri.symm {t t' : ITri} (h : SepTri t t') : SepTri t' t := by
  obtain ⟨a, b, hab, h⟩ := h
  exact ⟨a, b, hab, h.symm⟩

lemma ITri.sepTri {t t' : ITri} (h : t.sep t' = true) : SepTri t t' := by
  simp only [ITri.sep, Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨e, -, h⟩ | ⟨e, -, h⟩ := h
  · exact ITri.sep_of_sepBy h
  · exact SepTri.symm (ITri.sep_of_sepBy h)

lemma pairwise_of_sepAll : ∀ {l : List ITri}, sepAll l = true → l.Pairwise SepTri
  | [], _ => .nil
  | t :: l, h => by
    rw [sepAll, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons (fun t' ht' ↦ ITri.sepTri (h.1 t' ht')) (pairwise_of_sepAll h.2)

/-- A conforming triangulation of the square `[0, N]²` with acute triangles. -/
structure AcuteMesh (N : ℝ) {n : ℕ} (P : Fin n → Fin 3 → ℝ²) : Prop where
  cover : ⋃ i, tri (P i) = meshSquare N
  conform : ∀ i j, i ≠ j → tri (P i) ∩ tri (P j) = convexHull ℝ (range (P i) ∩ range (P j))
  sep : ∀ i j, i ≠ j → ∃ a b, a ≠ b ∧ (Sep a b (P i) (P j) ∨ Sep a b (P j) (P i))
  pos : ∀ i, 0 < orient (P i 0) (P i 1) (P i 2)
  acute : ∀ i k, 0 < ⟪P i (k + 1) - P i k, P i (k + 2) - P i k⟫

/-- **The integer check implies that the triangles form a triangulation.** -/
theorem acuteMesh_of_check {l : List ITri} {m k : ℕ} (h : checkMesh l m k = true) :
    AcuteMesh 16 fun i : Fin l.length ↦ (l.get i).real := by
  simp only [checkMesh, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ITri.acute] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
  have hpos : ∀ i : Fin l.length, 0 < orient ((l.get i).real 0) ((l.get i).real 1)
      ((l.get i).real 2) := fun i ↦ by
    have := (h1 _ (l.get_mem i)).1.1.1.1
    change 0 < orient (ipt _) (ipt _) (ipt _)
    rw [orient_ipt]
    exact_mod_cast this
  have hsep : ∀ i j : Fin l.length, i ≠ j → SepTri (l.get i) (l.get j) := fun i j hij ↦ by
    have hp := List.pairwise_iff_get.1 (pairwise_of_sepAll h2)
    rcases lt_or_gt_of_ne hij with h | h
    exacts [hp i j h, (hp j i h).symm]
  refine ⟨iUnion_tri (convex_meshSquare _) (interior_meshSquare (by norm_num))
    (meshSquare_subset (by norm_num)) (fun i ↦ ?_) hsep ?_, fun i j hij ↦ ?_, hsep,
    hpos, fun i k ↦ ?_⟩
  · refine (ITri.forall_real (p := fun z ↦ z ∈ meshSquare 16)).2 fun q hq ↦ ?_
    obtain ⟨⟨⟨a0, a1⟩, b0⟩, b1⟩ := (h1 _ (l.get_mem i)).2 q hq
    intro k
    fin_cases k
    · exact ⟨by change (0 : ℝ) ≤ (q.1 : ℝ); exact_mod_cast a0,
        by change (q.1 : ℝ) ≤ 16; exact_mod_cast a1⟩
    · exact ⟨by change (0 : ℝ) ≤ (q.2 : ℝ); exact_mod_cast b0,
        by change (q.2 : ℝ) ≤ 16; exact_mod_cast b1⟩
  · have e1 : ∑ i : Fin l.length, |orient ((l.get i).real 0) ((l.get i).real 1)
        ((l.get i).real 2)| = ((l.map fun t ↦ iorient t.1 t.2.1 t.2.2).sum : ℤ) := by
      rw [← sum_get, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_of_pos (hpos i)]
      exact orient_ipt _ _ _
    rw [e1, h4]
    norm_num [orient]
  · obtain ⟨a, b, -, h | h⟩ := hsep i j hij
    · exact h.inter
    · rw [inter_comm, h.inter, inter_comm]
  · obtain ⟨⟨⟨⟨-, d0⟩, d1⟩, d2⟩, -⟩ := h1 _ (l.get_mem i)
    fin_cases k
    · change 0 < ⟪ipt _ - ipt _, ipt _ - ipt _⟫
      rw [inner_ipt]
      exact_mod_cast d0
    · change 0 < ⟪ipt _ - ipt _, ipt _ - ipt _⟫
      rw [inner_ipt]
      exact_mod_cast d1
    · change 0 < ⟪ipt _ - ipt _, ipt _ - ipt _⟫
      rw [inner_ipt]
      exact_mod_cast d2

end Confinement
