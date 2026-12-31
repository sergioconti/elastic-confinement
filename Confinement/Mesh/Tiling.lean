/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# Triangulations of a square

[CM], Section 4.1. A finite family of triangles in a square is a triangulation if any two of them
are separated by a line, such that the vertices of one of them on this line are vertices of both,
and if the areas add up. The first condition gives that two triangles meet in a common face, the
second one that they cover the square. Both conditions are finitely many relations between integers,
if the vertices are integer points.
-/

open Set MeasureTheory Metric

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Twice the oriented area of the triangle `a`, `b`, `c`. -/
def orient (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- The closed triangle with vertices `P 0`, `P 1`, `P 2`. -/
def tri (P : Fin 3 → ℝ²) : Set ℝ² := convexHull ℝ (range P)

lemma isCompact_tri (P : Fin 3 → ℝ²) : IsCompact (tri P) :=
  (finite_range P).isCompact_convexHull (𝕜 := ℝ)

lemma mem_tri {P : Fin 3 → ℝ²} {z : ℝ²} :
    z ∈ tri P ↔ ∃ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ ∑ k, w k • P k = z := by
  constructor
  · refine fun h ↦ convexHull_min (𝕜 := ℝ) (s := range P)
      (t := {z | ∃ w : Fin 3 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ ∑ k, w k • P k = z}) ?_ ?_ h
    · rintro _ ⟨k, rfl⟩
      exact ⟨Pi.single k 1, fun j ↦ by by_cases h : j = k <;> simp [h],
        by simp, by simp [Pi.single_apply]⟩
    · rintro _ ⟨w, w0, w1, rfl⟩ _ ⟨v, v0, v1, rfl⟩ a b ha hb hab
      refine ⟨fun k ↦ a * w k + b * v k, fun k ↦
        add_nonneg (mul_nonneg ha (w0 k)) (mul_nonneg hb (v0 k)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, w1, v1, mul_one,
          mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rintro ⟨w, w0, w1, rfl⟩
    exact (convex_convexHull ℝ (range P)).sum_mem (fun k _ ↦ w0 k) w1
      fun k _ ↦ subset_convexHull ℝ _ (mem_range_self k)

lemma orient_sum (a b : ℝ²) (P : Fin 3 → ℝ²) {w : Fin 3 → ℝ} (h1 : ∑ k, w k = 1) :
    orient a b (∑ k, w k • P k) = ∑ k, w k * orient a b (P k) := by
  simp only [Fin.sum_univ_three, orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢
  linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * h1

/-- The line through `a`, `b` separates the triangles `P`, `Q`, and the vertices of `P` on this line
are also vertices of `Q`. -/
def Sep (a b : ℝ²) (P Q : Fin 3 → ℝ²) : Prop :=
  (∀ k, 0 ≤ orient a b (P k)) ∧ (∀ k, orient a b (Q k) ≤ 0) ∧
    ∀ k, orient a b (P k) = 0 → P k ∈ range Q

lemma Sep.orient_eq {a b : ℝ²} {P Q : Fin 3 → ℝ²} (h : Sep a b P Q) {z : ℝ²} (hP : z ∈ tri P)
    (hQ : z ∈ tri Q) : orient a b z = 0 := by
  obtain ⟨w, w0, w1, rfl⟩ := mem_tri.1 hP
  obtain ⟨v, v0, v1, hv⟩ := mem_tri.1 hQ
  refine le_antisymm ?_ ?_
  · rw [← hv, orient_sum a b Q v1]
    exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (v0 k) (h.2.1 k)
  · rw [orient_sum a b P w1]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (w0 k) (h.1 k)

/-- **Conformity.** Two separated triangles meet in the convex hull of their common vertices. -/
theorem Sep.inter {a b : ℝ²} {P Q : Fin 3 → ℝ²} (h : Sep a b P Q) :
    tri P ∩ tri Q = convexHull ℝ (range P ∩ range Q) := by
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro z ⟨hP, hQ⟩
  have h0 := h.orient_eq hP hQ
  obtain ⟨w, w0, w1, rfl⟩ := mem_tri.1 hP
  rw [orient_sum a b P w1, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (w0 k) (h.1 k)]
    at h0
  -- only vertices on the line contribute
  have h2 : ∑ k, w k • P k = ∑ k ∈ Finset.univ.filter (fun k ↦ w k ≠ 0), w k • P k := by
    refine (Finset.sum_filter_of_ne (p := fun k ↦ w k ≠ 0) fun k _ hk hw ↦ hk ?_).symm
    rw [hw, zero_smul]
  rw [h2]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ ↦ w0 k) ?_ fun k hk ↦ subset_convexHull ℝ _
    ⟨mem_range_self k, h.2.2 k ((mul_eq_zero.1 (h0 k (Finset.mem_univ k))).resolve_left
      (Finset.mem_filter.1 hk).2)⟩
  rw [Finset.sum_filter_ne_zero, w1]

lemma volume_line {a b : ℝ²} (hab : a ≠ b) : volume {z : ℝ² | orient a b z = 0} = 0 := by
  set f : ℝ² →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ (b 0 - a 0) * z 1 - (b 1 - a 1) * z 0
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun c x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    with hf
  have h1 : {z : ℝ² | orient a b z = 0} = (AffineSubspace.mk' a (LinearMap.ker f) : Set ℝ²) := by
    ext z
    rw [mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub]
    simp only [hf, orient, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply]
  rw [h1]
  refine Measure.addHaar_affineSubspace _ _ fun h2 ↦ hab ?_
  have h3 : ∀ z : ℝ², f (z - a) = 0 := fun z ↦ by
    have : z ∈ AffineSubspace.mk' a (LinearMap.ker f) := h2 ▸ AffineSubspace.mem_top ℝ ℝ² z
    rwa [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub] at this
  have h4 := h3 (a + !₂[0, 1])
  have h5 := h3 (a + !₂[1, 0])
  simp [hf] at h4 h5
  ext i
  fin_cases i
  · change a 0 = b 0
    linarith
  · change a 1 = b 1
    linarith

/-- The reference triangle. -/
def refTri : Fin 3 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]

/-- The area of a triangle, up to a universal factor. -/
theorem volume_tri (P : Fin 3 → ℝ²) :
    volume (tri P) = ENNReal.ofReal |orient (P 0) (P 1) (P 2)| * volume (tri refTri) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![P 1 0 - P 0 0, P 2 0 - P 0 0; P 1 1 - P 0 1, P 2 1 - P 0 1] with hM
  set L : ℝ² →ₗ[ℝ] ℝ² := Matrix.toLpLin 2 2 M with hL
  have hdet : LinearMap.det L = orient (P 0) (P 1) (P 2) := by
    rw [hL, LinearMap.det_toLpLin, hM, Matrix.det_fin_two_of, orient]
    ring
  have h1 : tri P = (fun z ↦ P 0 + z) '' (L '' tri refTri) := by
    set T : ℝ² →ᵃ[ℝ] ℝ² := AffineMap.const ℝ ℝ² (P 0) + L.toAffineMap with hT
    have h2 : (fun z ↦ P 0 + z) '' (L '' tri refTri) = T '' tri refTri := by
      rw [image_image]
      rfl
    rw [h2, tri, tri, T.image_convexHull, ← range_comp]
    congr 2
    ext k i
    fin_cases k <;> fin_cases i <;>
      simp [hT, hL, hM, refTri, Matrix.toLpLin_apply]
  rw [h1, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hdet]

lemma volume_refTri : volume (tri refTri) ≠ ⊤ := (isCompact_tri _).measure_lt_top.ne

/-- **Covering.** Triangles in a convex set `Q`, any two of which are separated by a line, cover `Q`
if their areas add up to at least the area of two triangles which cover `Q`. -/
theorem iUnion_tri {n : ℕ} {P : Fin n → Fin 3 → ℝ²} {A B : Fin 3 → ℝ²} {Q : Set ℝ²}
    (hQ : Convex ℝ Q) (hQi : (interior Q).Nonempty) (hAB : Q ⊆ tri A ∪ tri B)
    (hPQ : ∀ i k, P i k ∈ Q)
    (hsep : ∀ i j, i ≠ j → ∃ a b, a ≠ b ∧ (Sep a b (P i) (P j) ∨ Sep a b (P j) (P i)))
    (harea : |orient (A 0) (A 1) (A 2)| + |orient (B 0) (B 1) (B 2)| ≤
      ∑ i, |orient (P i 0) (P i 1) (P i 2)|) : ⋃ i, tri (P i) = Q := by
  set κ := volume (tri refTri)
  have hsub : ⋃ i, tri (P i) ⊆ Q :=
    iUnion_subset fun i ↦ convexHull_min (range_subset_iff.2 (hPQ i)) hQ
  have hclosed : IsClosed (⋃ i, tri (P i)) :=
    isClosed_iUnion_of_finite fun i ↦ (isCompact_tri _).isClosed
  have hvol : volume (⋃ i, tri (P i)) = ∑ i, volume (tri (P i)) := by
    rw [measure_iUnion₀ (fun i j hij ↦ ?_)
      fun i ↦ (isCompact_tri _).isClosed.measurableSet.nullMeasurableSet, tsum_fintype]
    obtain ⟨a, b, hab, h | h⟩ := hsep i j hij
    · exact measure_mono_null (fun z hz ↦ h.orient_eq hz.1 hz.2) (volume_line hab)
    · exact measure_mono_null (fun z hz ↦ h.orient_eq hz.2 hz.1) (volume_line hab)
  have hle : volume Q ≤ volume (⋃ i, tri (P i)) := by
    refine (measure_mono hAB).trans ((measure_union_le _ _).trans ?_)
    rw [hvol, volume_tri A, volume_tri B, ← add_mul, ← ENNReal.ofReal_add (abs_nonneg _)
      (abs_nonneg _), Finset.sum_congr rfl fun i _ ↦ volume_tri (P i), ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _]
    gcongr
  have hfin : volume (⋃ i, tri (P i)) ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.sum_ne_top.2 fun i _ ↦ (isCompact_tri _).measure_lt_top.ne
  have hnull : volume (Q \ ⋃ i, tri (P i)) = 0 := by
    rw [measure_sdiff hsub hclosed.measurableSet.nullMeasurableSet hfin]
    exact tsub_eq_zero_of_le hle
  refine hsub.antisymm fun z hz ↦ by_contra fun hzU ↦ ?_
  have h1 : z ∈ closure (interior Q) := by
    rw [hQ.closure_interior_eq_closure_of_nonempty_interior hQi]
    exact subset_closure hz
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h1 _ hclosed.isOpen_compl hzU
  have h2 : 0 < volume ((⋃ i, tri (P i))ᶜ ∩ interior Q) :=
    (hclosed.isOpen_compl.inter isOpen_interior).measure_pos _ ⟨y, hy1, hy2⟩
  have h3 : (⋃ i, tri (P i))ᶜ ∩ interior Q ⊆ Q \ ⋃ i, tri (P i) :=
    fun w hw ↦ ⟨interior_subset hw.2, hw.1⟩
  exact h2.ne' (measure_mono_null h3 hnull)

end Confinement
