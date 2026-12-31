/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Angles

/-!
# The edges of the triangulation

Every edge of the triangulation of `Mesh/Global.lean` belongs to exactly two triangles, and they are
on the two sides of the edge.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Barycentric coordinates -/

/-- The barycentric coordinate for the vertex `l`. -/
noncomputable def lam (P : Fin 3 → ℝ²) (l : Fin 3) (z : ℝ²) : ℝ :=
  orient (P (l + 1)) (P (l + 2)) z / orient (P 0) (P 1) (P 2)

lemma orient_cyc (P : Fin 3 → ℝ²) (l : Fin 3) :
    orient (P (l + 1)) (P (l + 2)) (P l) = orient (P 0) (P 1) (P 2) := by
  fin_cases l
  · change orient (P 1) (P 2) (P 0) = _
    simp only [orient]
    ring
  · change orient (P 2) (P 0) (P 1) = _
    simp only [orient]
    ring
  · rfl

lemma orient_same (a b : ℝ²) : orient a b a = 0 ∧ orient a b b = 0 := by
  constructor <;> simp only [orient] <;> ring

lemma add_one_ne (l : Fin 3) : l + 1 ≠ l := by revert l; decide

lemma add_two_ne (l : Fin 3) : l + 2 ≠ l := by revert l; decide

lemma fin_cases_ne : ∀ k m : Fin 3, k ≠ m → (k = m + 1 ∧ m + 2 ≠ k) ∨ (k = m + 2 ∧ m + 1 ≠ k) := by
  decide

lemma lam_vertex {P : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0) (l k : Fin 3) :
    lam P l (P k) = if k = l then 1 else 0 := by
  have h : k = l ∨ k = l + 1 ∨ k = l + 2 := by revert k l; decide
  rcases h with h | h | h
  · rw [ite_eq_left h, lam, h, orient_cyc, div_self hP]
  · have h1 : k ≠ l := h ▸ add_one_ne l
    rw [ite_eq_right h1, lam, h, (orient_same _ _).1, zero_div]
  · have h1 : k ≠ l := h ▸ add_two_ne l
    rw [ite_eq_right h1, lam, h, (orient_same _ _).2, zero_div]

/-- The coordinates are affine. -/
lemma lam_line (P : Fin 3 → ℝ²) (l : Fin 3) (z z' : ℝ²) (s : ℝ) :
    lam P l (z + s • (z' - z)) = lam P l z + s * (lam P l z' - lam P l z) := by
  simp only [lam, orient, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

lemma lam_sum {P : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0) {w : Fin 3 → ℝ}
    (hw : ∑ k, w k = 1) (l : Fin 3) : lam P l (∑ k, w k • P k) = w l := by
  have h1 : lam P l (∑ k, w k • P k) = ∑ k, w k * lam P l (P k) := by
    rw [lam, orient_sum _ _ _ hw, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [lam]; ring
  rw [h1]
  simp [lam_vertex hP]

lemma sum_lam {P : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0) (z : ℝ²) :
    ∑ l, lam P l z = 1 ∧ ∑ l, lam P l z • P l = z := by
  have e : ∀ l, lam P l z = orient (P (l + 1)) (P (l + 2)) z / orient (P 0) (P 1) (P 2) :=
    fun _ ↦ rfl
  have e0 : orient (P 1) (P 2) z + orient (P 2) (P 0) z + orient (P 0) (P 1) z =
      orient (P 0) (P 1) (P 2) := by
    simp only [orient]
    ring
  constructor
  · rw [Fin.sum_univ_three, e, e, e, ← add_div, ← add_div]
    change (orient (P 1) (P 2) z + orient (P 2) (P 0) z + orient (P 0) (P 1) z) / _ = 1
    rw [e0, div_self hP]
  · ext i
    rw [Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e]
    change orient (P 1) (P 2) z / _ * P 0 i + orient (P 2) (P 0) z / _ * P 1 i +
      orient (P 0) (P 1) z / _ * P 2 i = z i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
      div_eq_iff hP]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [orient] <;> ring

lemma mem_tri_iff {P : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0) {z : ℝ²} :
    z ∈ tri P ↔ ∀ l, 0 ≤ lam P l z := by
  constructor
  · intro h l
    obtain ⟨w, w0, w1, rfl⟩ := mem_tri.1 h
    rw [lam_sum hP w1]
    exact w0 l
  · intro h
    exact mem_tri.2 ⟨fun l ↦ lam P l z, h, (sum_lam hP z).1, (sum_lam hP z).2⟩

/-- In a face without the vertex `l` the coordinate is zero. -/
lemma lam_eq_zero {P : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0) {S : Set ℝ²} {l : Fin 3}
    (hl : P l ∉ S) {z : ℝ²} (hz : z ∈ convexHull ℝ (range P ∩ S)) : lam P l z = 0 := by
  have hc : Convex ℝ {z | lam P l z = 0} := fun x hx y hy a b _ _ hab ↦ by
    have e : a • x + b • y = x + b • (y - x) := by
      rw [← eq_sub_iff_add_eq] at hab
      rw [hab, sub_smul, one_smul, smul_sub]
      abel
    rw [mem_ofPred_eq] at hx hy ⊢
    rw [e, lam_line, hx, hy]
    ring
  refine convexHull_min ?_ hc hz
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  rw [mem_ofPred_eq, lam_vertex hP]
  refine ite_eq_right fun h ↦ hl ?_
  rwa [← h]

lemma injective_of_orient {P : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0) :
    Function.Injective P := fun k l h ↦ by
  by_contra hne
  have h1 := lam_vertex hP l k
  have h2 := lam_vertex hP l l
  rw [h, h2] at h1
  simp [hne] at h1

/-- Three points on one line. -/
lemma orient_eq_zero_of_line {a b p q r : ℝ²} (hab : a ≠ b) (hp : orient a b p = 0)
    (hq : orient a b q = 0) (hr : orient a b r = 0) : orient p q r = 0 := by
  have h0 : (b 0 - a 0) * orient p q r = 0 := by
    simp only [orient] at *
    linear_combination (q 0 - p 0) * (hr - hp) - (r 0 - p 0) * (hq - hp)
  have h1 : (b 1 - a 1) * orient p q r = 0 := by
    simp only [orient] at *
    linear_combination (q 1 - p 1) * (hr - hp) - (r 1 - p 1) * (hq - hp)
  by_contra h
  refine hab ?_
  ext i
  fin_cases i
  · change a 0 = b 0
    linarith [(mul_eq_zero.1 h0).resolve_right h]
  · change a 1 = b 1
    linarith [(mul_eq_zero.1 h1).resolve_right h]

lemma orient_eq_zero_of_coord {p q r : ℝ²} (i : Fin 2) {κ : ℝ} (h0 : p i = κ) (h1 : q i = κ)
    (h2 : r i = κ) : orient p q r = 0 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨fun h0 h1 h2 ↦ ?_, fun h0 h1 h2 ↦ ?_⟩ <;>
    rw [orient, h0, h1, h2] <;> ring

lemma continuous_lam (P : Fin 3 → ℝ²) (l : Fin 3) : Continuous (lam P l) := by
  unfold lam orient
  fun_prop

/-- If two triangles are on the same side of a common edge then they have a common point which is
not on the edge. -/
lemma exists_common {P Q : Fin 3 → ℝ²} (hP : orient (P 0) (P 1) (P 2) ≠ 0)
    (hQ : orient (Q 0) (Q 1) (Q 2) ≠ 0) {l m : Fin 3} (h : Dyadic.SameEdge P Q l m)
    (hs : 0 ≤ orient (P (l + 1)) (P (l + 2)) (P l) * orient (P (l + 1)) (P (l + 2)) (Q m)) :
    ∃ z ∈ tri P ∩ tri Q, 0 < lam P l z := by
  obtain ⟨A, hA⟩ : ∃ A, A = P (l + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = P (l + 2) := ⟨_, rfl⟩
  rw [← hA, ← hB] at hs
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℝ², z₀ = A + (1 / 2 : ℝ) • (B - A) := ⟨_, rfl⟩
  have n1 := add_one_ne l
  have n2 := add_two_ne l
  have hPz : ∀ k, 0 ≤ lam P k z₀ := fun k ↦ by
    rw [hz₀, lam_line, hA, hB, lam_vertex hP, lam_vertex hP]
    split_ifs <;> norm_num
  have hPl : lam P l z₀ = 0 := by
    rw [hz₀, lam_line, hA, hB, lam_vertex hP, lam_vertex hP, ite_eq_right n1, ite_eq_right n2]
    norm_num
  -- the coordinates with respect to `Q`
  have hQAB : lam Q m A = 0 ∧ lam Q m B = 0 ∧ ∀ k, k ≠ m → lam Q k A + lam Q k B = 1 := by
    have n1 := add_one_ne m
    have n2 := add_two_ne m
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hA, hB, h1, h2]
      refine ⟨by rw [lam_vertex hQ, ite_eq_right n1], by rw [lam_vertex hQ, ite_eq_right n2],
        fun k hkm ↦ ?_⟩
      rw [lam_vertex hQ, lam_vertex hQ]
      rcases fin_cases_ne k m hkm with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [ite_eq_left e1.symm, ite_eq_right e2, add_zero]
      · rw [ite_eq_right e2, ite_eq_left e1.symm, zero_add]
    · rw [hA, hB, h1, h2]
      refine ⟨by rw [lam_vertex hQ, ite_eq_right n2], by rw [lam_vertex hQ, ite_eq_right n1],
        fun k hkm ↦ ?_⟩
      rw [lam_vertex hQ, lam_vertex hQ]
      rcases fin_cases_ne k m hkm with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [ite_eq_right e2, ite_eq_left e1.symm, zero_add]
      · rw [ite_eq_left e1.symm, ite_eq_right e2, add_zero]
  obtain ⟨q1, q2, q3⟩ := hQAB
  have hQm : lam Q m z₀ = 0 := by rw [hz₀, lam_line, q1, q2]; ring
  have hQk : ∀ k, k ≠ m → lam Q k z₀ = 1 / 2 := fun k hk ↦ by
    rw [hz₀, lam_line]
    linarith [q3 k hk]
  -- the vertex `P l` is on the side of `Q`
  have hpos : 0 ≤ lam Q m (P l) := by
    rw [lam, ← orient_cyc Q m]
    refine div_nonneg_iff.2 (mul_nonneg_iff.1 (hs.trans_eq ?_))
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hA, hB, h1, h2]
    · rw [hA, hB, h1, h2]
      simp only [orient]
      ring
  set M := ∑ k, |lam Q k (P l) - lam Q k z₀| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMk : ∀ k, |lam Q k (P l) - lam Q k z₀| ≤ M := fun k ↦
    Finset.single_le_sum (f := fun k ↦ |lam Q k (P l) - lam Q k z₀|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ k)
  set s := 1 / (2 * (1 + M)) with hs'
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1 := by
    rw [hs', div_le_one (by positivity)]
    linarith
  have s2 : s * M ≤ 1 / 2 := by
    rw [hs', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨z₀ + s • (P l - z₀), ⟨(mem_tri_iff hP).2 fun k ↦ ?_, (mem_tri_iff hQ).2 fun k ↦ ?_⟩, ?_⟩
  · rw [lam_line, lam_vertex hP]
    have h1 := hPz k
    split_ifs
    · nlinarith
    · nlinarith
  · rw [lam_line]
    by_cases hk : k = m
    · rw [hk, hQm, sub_zero, zero_add]
      exact mul_nonneg s0.le hpos
    · have h1 := (abs_le.1 (hMk k)).1
      have h2 := mul_le_mul_of_nonneg_left h1 s0.le
      rw [hQk k hk] at h2 ⊢
      linarith
  · rw [lam_line, hPl, lam_vertex hP, ite_eq_left rfl]
    linarith

namespace Dyadic

variable {β : ℝ² → ℝ} {A a₀ : ℝ}

/-- Two different triangles do not have the same vertices. -/
theorem not_range_subset (hA : 0 < A) (ha : 0 ≤ a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) {t u : Idx β A a₀} (hne : t ≠ u) :
    ¬ range (T β A a₀ t) ⊆ range (T β A a₀ u) := by
  intro hsub
  have hot := orient_T t
  by_cases hc : t.1.1 = u.1.1
  · obtain ⟨⟨c, hc1⟩, k⟩ := t
    obtain ⟨⟨c', hc1'⟩, k'⟩ := u
    change c = c' at hc
    subst hc
    have hk : k ≠ k' := fun h ↦ hne (by rw [h])
    have hinj : Function.Injective (place ((2 : ℝ) ^ c.1) c.2 (flip c.2)) :=
      place_injective (by positivity)
    change range (piece β A a₀ c k) ⊆ range (piece β A a₀ c k') at hsub
    rw [piece, piece, range_comp, range_comp, image_subset_image_iff hinj] at hsub
    have hp := (acuteMesh_cell β A a₀ c).pos k
    obtain ⟨a, b, hab, h | h⟩ := (acuteMesh_cell β A a₀ c).sep k k' hk
    · have h0 : ∀ l, orient a b (((cellMesh β A a₀ c).get k).real l) = 0 := fun l ↦ by
        obtain ⟨m, hm⟩ := hsub (mem_range_self l)
        exact le_antisymm (hm ▸ h.2.1 m) (h.1 l)
      exact hp.ne' (orient_eq_zero_of_line hab (h0 0) (h0 1) (h0 2))
    · have h0 : ∀ l, orient a b (((cellMesh β A a₀ c).get k).real l) = 0 := fun l ↦ by
        obtain ⟨m, hm⟩ := hsub (mem_range_self l)
        exact le_antisymm (h.2.1 l) (hm ▸ h.1 m)
      exact hp.ne' (orient_eq_zero_of_line hab (h0 0) (h0 1) (h0 2))
  · -- the barycenter is on a side of the square
    have h3 : (0 : ℝ) ≤ 1 / 3 := by norm_num
    set z := ∑ l, (1 / 3 : ℝ) • T β A a₀ t l with hz
    have hz1 : z ∈ tri (T β A a₀ t) :=
      mem_tri.2 ⟨fun _ ↦ 1 / 3, fun _ ↦ h3, by norm_num, rfl⟩
    have hz2 : z ∈ tri (T β A a₀ u) := convexHull_mono hsub hz1
    obtain ⟨i, σ, h⟩ := onSide_of_mem hA ha ha' hβ t.1.2 u.1.2 hc (tri_piece_subset _ _ hz1)
      (tri_piece_subset _ _ hz2)
    have hzi : z i = 1 / 3 * T β A a₀ t 0 i + 1 / 3 * T β A a₀ t 1 i + 1 / 3 * T β A a₀ t 2 i := by
      rw [hz, Fin.sum_univ_three]
      rfl
    have h0 : T β A a₀ t 0 i = z i ∧ T β A a₀ t 1 i = z i ∧ T β A a₀ t 2 i = z i := by
      rw [OnSide] at h
      rcases one_side t.1.1 t.2 i σ with h1 | h1
      · have k0 : z i ≤ T β A a₀ t 0 i := h ▸ h1 0
        have k1 : z i ≤ T β A a₀ t 1 i := h ▸ h1 1
        have k2 : z i ≤ T β A a₀ t 2 i := h ▸ h1 2
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · have k0 : T β A a₀ t 0 i ≤ z i := h ▸ h1 0
        have k1 : T β A a₀ t 1 i ≤ z i := h ▸ h1 1
        have k2 : T β A a₀ t 2 i ≤ z i := h ▸ h1 2
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    obtain ⟨h0, h1, h2⟩ := h0
    exact hot (orient_eq_zero_of_coord i h0 h1 h2)

lemma SameEdge.symm {P Q : Fin 3 → ℝ²} {l m : Fin 3} (h : SameEdge P Q l m) : SameEdge Q P m l := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [.inl ⟨h1.symm, h2.symm⟩, .inr ⟨h2.symm, h1.symm⟩]

/-- **The two triangles at an edge are on different sides.** -/
theorem opposite (hA : 0 < A) (ha : 0 ≤ a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) {t u : Idx β A a₀} (hne : t ≠ u) {l m : Fin 3}
    (h : SameEdge (T β A a₀ t) (T β A a₀ u) l m) :
    orient (T β A a₀ t (l + 1)) (T β A a₀ t (l + 2)) (T β A a₀ t l) *
      orient (T β A a₀ t (l + 1)) (T β A a₀ t (l + 2)) (T β A a₀ u m) < 0 := by
  by_contra hcon
  obtain ⟨z, hz, hz0⟩ := exists_common (orient_T t) (orient_T u) h (not_lt.1 hcon)
  rw [conform_T hA ha ha' hβ hne] at hz
  refine hz0.ne' (lam_eq_zero (orient_T t) (fun hl ↦ ?_) hz)
  refine not_range_subset hA ha ha' hβ hne ?_
  rintro _ ⟨k, rfl⟩
  by_cases hk : k = l
  · rwa [hk]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases fin_cases_ne k l hk with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
    rw [e1]
  exacts [h1 ▸ mem_range_self _, h2 ▸ mem_range_self _, h1 ▸ mem_range_self _,
    h2 ▸ mem_range_self _]

/-- **There is a triangle on the other side of each edge.** -/
theorem exists_opposite (hA : 0 < A) (ha : 0 < a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) (t : Idx β A a₀) (l : Fin 3) :
    ∃ u m, t ≠ u ∧ SameEdge (T β A a₀ t) (T β A a₀ u) l m := by
  have hP := orient_T t
  set P := T β A a₀ t with hPd
  have n1 := add_one_ne l
  have n2 := add_two_ne l
  have n3 : l + 1 ≠ l + 2 := by revert l; decide
  set z : ℝ² := P (l + 1) + (1 / 2 : ℝ) • (P (l + 2) - P (l + 1)) with hz
  have z0 : lam P l z = 0 := by
    rw [hz, lam_line, lam_vertex hP, lam_vertex hP, ite_eq_right n1, ite_eq_right n2]
    norm_num
  have z1 : lam P (l + 1) z = 1 / 2 := by
    rw [hz, lam_line, lam_vertex hP, lam_vertex hP, ite_eq_left rfl, ite_eq_right n3.symm]
    norm_num
  have z2 : lam P (l + 2) z = 1 / 2 := by
    rw [hz, lam_line, lam_vertex hP, lam_vertex hP, ite_eq_left rfl, ite_eq_right n3]
    norm_num
  have hzt : z ∈ tri P := (mem_tri_iff hP).2 fun k ↦ by
    by_cases hk : k = l
    · rw [hk, z0]
    · rcases fin_cases_ne k l hk with ⟨e, -⟩ | ⟨e, -⟩
      · rw [e, z1]; norm_num
      · rw [e, z2]; norm_num
  have hzΩ : 0 < β z := by
    have : z ∈ ⋃ t, tri (T β A a₀ t) := mem_iUnion.2 ⟨t, hzt⟩
    rwa [iUnion_T hA ha hβ] at this
  -- there is a second triangle which contains `z`
  obtain ⟨u, hu, hzu⟩ : ∃ u, t ≠ u ∧ z ∈ tri (T β A a₀ u) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨U, hU, hfin⟩ := locallyFinite_T hA ha hβ hzΩ
    have hfin' : {u | (tri (T β A a₀ u) ∩ U).Nonempty ∧ t ≠ u}.Finite :=
      hfin.subset fun u (hu : _ ∧ _) ↦ hu.1
    have hcl : IsClosed (⋃ u ∈ {u | (tri (T β A a₀ u) ∩ U).Nonempty ∧ t ≠ u}, tri (T β A a₀ u)) :=
      hfin'.isClosed_biUnion fun u _ ↦ (isCompact_tri _).isClosed
    have hcont : Continuous β := by
      refine (LipschitzWith.of_dist_le_mul (K := A.toNNReal) fun x y ↦ ?_).continuous
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hA.le]
      exact hβ x y
    have h1 : ∀ᶠ y in 𝓝 z, 0 ≤ lam P l y := by
      filter_upwards [hU, hcl.isOpen_compl.mem_nhds (x := z) (by
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        exact fun u hu ↦ hcon u hu.2), continuousAt_const.eventually_lt hcont.continuousAt hzΩ]
        with y h1 h2 h3
      have h4 : y ∈ ⋃ t, tri (T β A a₀ t) := by
        rw [iUnion_T hA ha hβ]
        exact h3
      obtain ⟨u, hu⟩ := mem_iUnion.1 h4
      by_cases htu : t = u
      · rw [← htu] at hu
        exact (mem_tri_iff hP).1 hu l
      · exact absurd (mem_iUnion₂.2 ⟨u, ⟨⟨y, hu, h1⟩, htu⟩, hu⟩) h2
    have h2 : Tendsto (fun s : ℝ ↦ z + (-s) • (P l - z)) (𝓝[>] 0) (𝓝 z) := by
      have h3 : Continuous fun s : ℝ ↦ z + (-s) • (P l - z) := by fun_prop
      have h4 := h3.tendsto 0
      rw [neg_zero, zero_smul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h3, h4⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
    rw [lam_line, z0, lam_vertex hP, ite_eq_left rfl] at h3
    have h5 : 0 < s := h4
    linarith
  -- the common face contains both ends of the edge
  have hz' : z ∈ convexHull ℝ (range P ∩ range (T β A a₀ u)) := by
    rw [← conform_T hA ha.le ha' hβ hu]
    exact ⟨hzt, hzu⟩
  have m1 : P (l + 1) ∈ range (T β A a₀ u) := by
    by_contra h
    linarith [lam_eq_zero hP h hz']
  have m2 : P (l + 2) ∈ range (T β A a₀ u) := by
    by_contra h
    linarith [lam_eq_zero hP h hz']
  obtain ⟨a, h1⟩ := m1
  obtain ⟨b, h2⟩ := m2
  have hab : a ≠ b := fun e ↦ n3 (injective_of_orient hP (by rw [← h1, ← h2, e]))
  have h3 : ∀ a b : Fin 3, a ≠ b → ∃ m, (a = m + 1 ∧ b = m + 2) ∨ (a = m + 2 ∧ b = m + 1) := by
    decide
  obtain ⟨m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h3 a b hab
  · exact ⟨u, m, hu, .inl ⟨by rw [← h1, e1], by rw [← h2, e2]⟩⟩
  · exact ⟨u, m, hu, .inr ⟨by rw [← h1, e1], by rw [← h2, e2]⟩⟩

/-- **The other triangle is unique.** -/
theorem opposite_unique (hA : 0 < A) (ha : 0 ≤ a₀) (ha' : a₀ < 1 / 2)
    (hβ : ∀ z w, |β z - β w| ≤ A * ‖z - w‖) {t u u' : Idx β A a₀} (hu : t ≠ u) (hu' : t ≠ u')
    {l m m' : Fin 3} (h : SameEdge (T β A a₀ t) (T β A a₀ u) l m)
    (h' : SameEdge (T β A a₀ t) (T β A a₀ u') l m') : u = u' ∧ m = m' := by
  have huu : u = u' := by
    by_contra hne
    have h1 := opposite hA ha ha' hβ hu h
    have h2 := opposite hA ha ha' hβ hu' h'
    have h3 : SameEdge (T β A a₀ u) (T β A a₀ u') m m' := by
      rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h' with ⟨b1, b2⟩ | ⟨b1, b2⟩
      exacts [.inl ⟨a1.symm.trans b1, a2.symm.trans b2⟩, .inr ⟨a1.symm.trans b1, a2.symm.trans b2⟩,
        .inr ⟨a2.symm.trans b2, a1.symm.trans b1⟩, .inl ⟨a2.symm.trans b2, a1.symm.trans b1⟩]
    have h4 := opposite hA ha ha' hβ hne h3
    set o := orient (T β A a₀ t (l + 1)) (T β A a₀ t (l + 2)) (T β A a₀ t l)
    have h5 : orient (T β A a₀ t (l + 1)) (T β A a₀ t (l + 2)) (T β A a₀ u m) *
        orient (T β A a₀ t (l + 1)) (T β A a₀ t (l + 2)) (T β A a₀ u' m') < 0 := by
      rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · rwa [a1, a2]
      · rw [a1, a2]
        refine lt_of_eq_of_lt ?_ h4
        simp only [orient]
        ring
    nlinarith [mul_pos_of_neg_of_neg h1 h2, sq_nonneg o]
  refine ⟨huu, ?_⟩
  subst huu
  have hi := injective_of_orient (orient_T u)
  have h3 : ∀ m m' : Fin 3, (m + 1 = m' + 1 ∧ m + 2 = m' + 2) ∨ (m + 1 = m' + 2 ∧ m + 2 = m' + 1) →
      m = m' := by decide
  refine h3 m m' ?_
  rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h' with ⟨b1, b2⟩ | ⟨b1, b2⟩
  exacts [.inl ⟨hi (a1.symm.trans b1), hi (a2.symm.trans b2)⟩,
    .inr ⟨hi (a1.symm.trans b1), hi (a2.symm.trans b2)⟩,
    .inr ⟨hi (a2.symm.trans b2), hi (a1.symm.trans b1)⟩,
    .inl ⟨hi (a2.symm.trans b2), hi (a1.symm.trans b1)⟩]

end Dyadic

end Confinement
