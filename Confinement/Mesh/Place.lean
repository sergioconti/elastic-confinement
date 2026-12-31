/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Acute

/-!
# Placing the triangulations in dyadic squares

[CM], Section 4.1. The triangulations of `[0, 16]²` are mapped to a dyadic square by a similarity,
which can reflect the two coordinates. We also describe the vertices on the four sides: they are on
a grid, and two vertices of one triangle on one side have at most the distance of two neighbors of
the grid. This is used to show that the triangulations of adjacent squares fit together.
-/

open Set
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Vertices on a side -/

/-- The vertices of `P` on the line `z i = κ` are on the grid with spacing `h`, and their distance
is at most `h`. -/
def OnGrid (P : Fin 3 → ℝ²) (i : Fin 2) (κ h : ℝ) : Prop :=
  ∀ k, P k i = κ → (∃ t : ℤ, P k (i + 1) = h * t) ∧ ∀ l, P l i = κ → |P k (i + 1) - P l (i + 1)| ≤ h

lemma ext_coord {z w : ℝ²} (i : Fin 2) (h0 : z i = w i) (h1 : z (i + 1) = w (i + 1)) : z = w := by
  ext j
  fin_cases i <;> fin_cases j
  exacts [h0, h1, h1, h0]

/-- If a point of a triangle is on a side then the neighboring points of the grid are vertices. -/
theorem OnGrid.vertices {P : Fin 3 → ℝ²} {i : Fin 2} {κ h : ℝ} (hP : OnGrid P i κ h) (hh : 0 < h)
    (hs : (∀ k, κ ≤ P k i) ∨ ∀ k, P k i ≤ κ) {z : ℝ²} (hz : z ∈ tri P) (hzi : z i = κ) :
    (∃ k, P k i = κ ∧ P k (i + 1) = h * ⌊z (i + 1) / h⌋) ∧
      ∃ k, P k i = κ ∧ P k (i + 1) = h * ⌈z (i + 1) / h⌉ := by
  obtain ⟨w, w0, w1, hw⟩ := mem_tri.1 hz
  have e : ∀ j, ∑ k, w k * P k j = z j := fun j ↦ by
    rw [← hw]
    simp [Fin.sum_univ_three]
  -- only vertices on the line contribute
  have hk : ∀ k, w k ≠ 0 → P k i = κ := by
    have h1 : ∑ k, w k * (P k i - κ) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w1, e, hzi]
      ring
    intro k hk
    have h2 : w k * (P k i - κ) = 0 := by
      rcases hs with hs | hs
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (w0 k) (sub_nonneg.2 (hs k))).1 h1 k (Finset.mem_univ k)
      · exact (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦
          mul_nonpos_of_nonneg_of_nonpos (w0 k) (sub_nonpos.2 (hs k))).1 h1 k (Finset.mem_univ k)
    linarith [(mul_eq_zero.1 h2).resolve_left hk]
  -- there are vertices on both sides
  have h3 : ∑ k, w k * (P k (i + 1) - z (i + 1)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w1, e]
    ring
  have h4 : ∃ k, P k i = κ ∧ P k (i + 1) ≤ z (i + 1) := by
    by_contra hcon
    push Not at hcon
    have h5 : ∀ k, 0 ≤ w k * (P k (i + 1) - z (i + 1)) := fun k ↦ by
      rcases eq_or_ne (w k) 0 with h | h
      · rw [h, zero_mul]
      · exact mul_nonneg (w0 k) (sub_nonneg.2 (hcon k (hk k h)).le)
    have h6 : ∀ k, w k = 0 := fun k ↦ by
      by_contra h
      have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ h5 k).1 h3 k (Finset.mem_univ k)
      linarith [(mul_eq_zero.1 h7).resolve_left h, hcon k (hk k h)]
    simp [h6] at w1
  have h5 : ∃ k, P k i = κ ∧ z (i + 1) ≤ P k (i + 1) := by
    by_contra hcon
    push Not at hcon
    have h5 : ∀ k, w k * (P k (i + 1) - z (i + 1)) ≤ 0 := fun k ↦ by
      rcases eq_or_ne (w k) 0 with h | h
      · rw [h, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (w0 k) (sub_nonpos.2 (hcon k (hk k h)).le)
    have h6 : ∀ k, w k = 0 := fun k ↦ by
      by_contra h
      have h7 := (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦ h5 k).1 h3 k (Finset.mem_univ k)
      linarith [(mul_eq_zero.1 h7).resolve_left h, hcon k (hk k h)]
    simp [h6] at w1
  obtain ⟨k, k0, k1⟩ := h4
  obtain ⟨l, l0, l1⟩ := h5
  obtain ⟨⟨s, hs⟩, hkl⟩ := hP k k0
  obtain ⟨t, ht⟩ := (hP l l0).1
  have h6 := (abs_le.1 (hkl l l0)).1
  rw [hs, ht] at h6
  rw [hs] at k1
  rw [ht] at l1
  have a1 : (s : ℝ) ≤ z (i + 1) / h := by rw [le_div_iff₀ hh]; linarith
  have a2 : z (i + 1) / h ≤ t := by rw [div_le_iff₀ hh]; linarith
  have a3 : t ≤ s + 1 := by
    have : (t : ℝ) ≤ s + 1 := le_of_mul_le_mul_left (by linarith) hh
    exact_mod_cast this
  have b1 : s ≤ ⌊z (i + 1) / h⌋ := Int.le_floor.2 a1
  have b2 : ⌈z (i + 1) / h⌉ ≤ t := Int.ceil_le.2 a2
  have b3 := Int.floor_le_ceil (z (i + 1) / h)
  have b4 := Int.ceil_le_floor_add_one (z (i + 1) / h)
  constructor
  · rcases (by omega : ⌊z (i + 1) / h⌋ = s ∨ ⌊z (i + 1) / h⌋ = t) with h | h
    exacts [⟨k, k0, by rw [h, hs]⟩, ⟨l, l0, by rw [h, ht]⟩]
  · have b5 : ⌈z (i + 1) / h⌉ = s ∨ ⌈z (i + 1) / h⌉ = t := by omega
    rcases b5 with h | h
    exacts [⟨k, k0, by rw [h, hs]⟩, ⟨l, l0, by rw [h, ht]⟩]

/-- **Two triangles on the two sides of a line**, with vertices on the same grid. -/
theorem OnGrid.mem_inter {P Q : Fin 3 → ℝ²} {i : Fin 2} {κ h : ℝ} (hP : OnGrid P i κ h)
    (hQ : OnGrid Q i κ h) (hh : 0 < h) (hs : (∀ k, κ ≤ P k i) ∨ ∀ k, P k i ≤ κ)
    (hs' : (∀ k, κ ≤ Q k i) ∨ ∀ k, Q k i ≤ κ) {z : ℝ²} (hz : z ∈ tri P) (hz' : z ∈ tri Q)
    (hzi : z i = κ) : z ∈ convexHull ℝ (range P ∩ range Q) := by
  obtain ⟨⟨k, k0, k1⟩, ⟨l, l0, l1⟩⟩ := hP.vertices hh hs hz hzi
  obtain ⟨⟨k', k0', k1'⟩, ⟨l', l0', l1'⟩⟩ := hQ.vertices hh hs' hz' hzi
  have e1 : Q k' = P k := ext_coord i (k0'.trans k0.symm) (k1'.trans k1.symm)
  have e2 : Q l' = P l := ext_coord i (l0'.trans l0.symm) (l1'.trans l1.symm)
  have m1 : P k ∈ range P ∩ range Q := ⟨mem_range_self k, k', e1⟩
  have m2 : P l ∈ range P ∩ range Q := ⟨mem_range_self l, l', e2⟩
  refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ m1)
    (subset_convexHull ℝ _ m2) ?_
  -- `z` is between the two neighboring points of the grid
  have a1 : P k (i + 1) ≤ z (i + 1) := by
    rw [k1, mul_comm, ← le_div_iff₀ hh]
    exact Int.floor_le _
  have a2 : z (i + 1) ≤ P l (i + 1) := by
    rw [l1, mul_comm, ← div_le_iff₀ hh]
    exact Int.le_ceil _
  obtain ⟨a, b, ha, hb, hab, hz⟩ := (segment_eq_Icc (a1.trans a2) ▸ ⟨a1, a2⟩ :
    z (i + 1) ∈ segment ℝ (P k (i + 1)) (P l (i + 1)))
  refine ⟨a, b, ha, hb, hab, ext_coord i ?_ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, k0, l0, hzi]
    rw [← add_mul, hab, one_mul]
  · simpa using hz

/-- **A corner.** If a point of the triangle is on a side and on the grid then it is a vertex. -/
theorem OnGrid.mem_range {P : Fin 3 → ℝ²} {i : Fin 2} {κ h : ℝ} (hP : OnGrid P i κ h) (hh : 0 < h)
    (hs : (∀ k, κ ≤ P k i) ∨ ∀ k, P k i ≤ κ) {z : ℝ²} (hz : z ∈ tri P) (hzi : z i = κ) {t : ℤ}
    (ht : z (i + 1) = h * t) : z ∈ range P := by
  obtain ⟨k, k0, k1⟩ := (hP.vertices hh hs hz hzi).1
  refine ⟨k, ext_coord i (k0.trans hzi.symm) ?_⟩
  rw [k1, ht, mul_div_cancel_left₀ _ hh.ne', Int.floor_intCast]

/-! ### The vertices of the integer triangulations on the sides -/

/-- The condition for two vertices on the same side, which is divided into `q` intervals. -/
def gridOk (q a b : ℤ) : Bool := decide (q * a % 16 = 0) && decide (|q * (a - b)| ≤ 16)

/-- The check for the two vertices `p`, `p'`. The right side is divided into `r` intervals, the
bottom side into `m`, and the other two into two. -/
def sideOk (r m : ℤ) (p p' : ℤ × ℤ) : Bool :=
  (decide (p.1 ≠ 0 ∨ p'.1 ≠ 0) || gridOk 2 p.2 p'.2) &&
    (decide (p.1 ≠ 16 ∨ p'.1 ≠ 16) || gridOk r p.2 p'.2) &&
    (decide (p.2 ≠ 0 ∨ p'.2 ≠ 0) || gridOk m p.1 p'.1) &&
    (decide (p.2 ≠ 16 ∨ p'.2 ≠ 16) || gridOk 2 p.1 p'.1)

/-- The check for all triangles. -/
def sidesOk (r m : ℤ) (l : List ITri) : Bool :=
  l.all fun t ↦ t.verts.all fun p ↦ t.verts.all fun p' ↦ sideOk r m p p'

/-- The triangulation for a square, if the right side (`r`) and the bottom side (`b`) face smaller
squares. -/
def meshOf (r b : Bool) : List ITri :=
  if r then (if b then mesh2 else mesh3) else (if b then mesh1 else mesh0)

/-- The number of intervals. -/
def cnt (b : Bool) : ℕ := if b then 4 else 2

theorem sidesOk_meshOf : ∀ r b, sidesOk (cnt r) (cnt b) (meshOf r b) = true := by decide +kernel

theorem acuteMesh_meshOf (r b : Bool) :
    AcuteMesh 16 fun i : Fin (meshOf r b).length ↦ ((meshOf r b).get i).real := by
  cases r <;> cases b
  exacts [acuteMesh_of_check checkMesh0, acuteMesh_of_check checkMesh1,
    acuteMesh_of_check checkMesh3, acuteMesh_of_check checkMesh2]

/-- The number of intervals on the side `z i = 0` (`τ = false`) or `z i = 16` (`τ = true`). -/
def cntSide (r b : Bool) (i : Fin 2) (τ : Bool) : ℕ :=
  if i = 0 then (if τ then cnt r else 2) else (if τ then 2 else cnt b)

lemma cntSide_pos (r b : Bool) (i : Fin 2) (τ : Bool) : 0 < cntSide r b i τ := by
  revert r b i τ
  decide

lemma gridOk_real {q : ℕ} {a b : ℤ} (hq : 0 < q) (h : gridOk q a b = true) :
    (∃ t : ℤ, (a : ℝ) = 16 / q * t) ∧ |(a : ℝ) - b| ≤ 16 / q := by
  simp only [gridOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨h1, h2⟩ := h
  obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h1
  constructor
  · refine ⟨t, ?_⟩
    have : (q : ℝ) * a = 16 * t := by exact_mod_cast ht
    field_simp
    linarith
  · have h3 : |(q : ℝ) * (a - b)| ≤ 16 := by exact_mod_cast h2
    rw [abs_mul, abs_of_pos hq'] at h3
    rw [le_div_iff₀ hq']
    linarith

/-- The vertices on the sides are on the grids. -/
theorem onGrid_meshOf (r b : Bool) (i : Fin (meshOf r b).length) (j : Fin 2) (τ : Bool) :
    OnGrid ((meshOf r b).get i).real j (if τ then 16 else 0) (16 / cntSide r b j τ) := by
  have h := sidesOk_meshOf r b
  simp only [sidesOk, List.all_eq_true] at h
  have h1 := h _ (List.get_mem _ i)
  generalize (meshOf r b).get i = t at h1
  have key : ∀ p ∈ t.verts, ∀ p' ∈ t.verts, ipt p j = (if τ then 16 else 0) →
      ipt p' j = (if τ then 16 else 0) →
      (∃ s : ℤ, ipt p (j + 1) = 16 / cntSide r b j τ * s) ∧
        |ipt p (j + 1) - ipt p' (j + 1)| ≤ 16 / cntSide r b j τ := by
    intro p hp p' hp' e e'
    have h2 := h1 p hp p' hp'
    simp only [sideOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := h2
    have hc := cntSide_pos r b j τ
    fin_cases j <;> cases τ
    · change (p.1 : ℝ) = 0 at e
      change (p'.1 : ℝ) = 0 at e'
      norm_cast at e e'
      exact gridOk_real hc (s1.resolve_left (by tauto))
    · change (p.1 : ℝ) = 16 at e
      change (p'.1 : ℝ) = 16 at e'
      norm_cast at e e'
      exact gridOk_real hc (s2.resolve_left (by tauto))
    · change (p.2 : ℝ) = 0 at e
      change (p'.2 : ℝ) = 0 at e'
      norm_cast at e e'
      exact gridOk_real hc (s3.resolve_left (by tauto))
    · change (p.2 : ℝ) = 16 at e
      change (p'.2 : ℝ) = 16 at e'
      norm_cast at e e'
      exact gridOk_real hc (s4.resolve_left (by tauto))
  have key2 : ∀ k, ∃ p ∈ t.verts, t.real k = ipt p := fun k ↦ by
    fin_cases k
    exacts [⟨t.1, by simp [ITri.verts], rfl⟩, ⟨t.2.1, by simp [ITri.verts], rfl⟩,
      ⟨t.2.2, by simp [ITri.verts], rfl⟩]
  intro k hk
  obtain ⟨p, hp, e⟩ := key2 k
  rw [e] at hk ⊢
  refine ⟨(key p hp p hp hk hk).1, fun l hl ↦ ?_⟩
  obtain ⟨p', hp', e'⟩ := key2 l
  rw [e'] at hl ⊢
  exact (key p hp p' hp' hk hl).2

/-! ### The similarity -/

/-- The map from `[0, 16]²` to the square with side `s` and position `n`. The coordinate `i` is
reflected if `f i` is true. -/
noncomputable def place (s : ℝ) (n : Fin 2 → ℤ) (f : Fin 2 → Bool) (x : ℝ²) : ℝ² :=
  WithLp.toLp 2 fun i ↦ s * (n i + if f i then 1 - x i / 16 else x i / 16)

lemma place_apply (s : ℝ) (n : Fin 2 → ℤ) (f : Fin 2 → Bool) (x : ℝ²) (i : Fin 2) :
    place s n f x i = s * (n i + if f i then 1 - x i / 16 else x i / 16) := rfl

section Place

variable {s : ℝ} {n : Fin 2 → ℤ} {f : Fin 2 → Bool}

lemma exists_affineMap (s : ℝ) (n : Fin 2 → ℤ) (f : Fin 2 → Bool) :
    ∃ T : ℝ² →ᵃ[ℝ] ℝ², ⇑T = place s n f := by
  let L : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ s * ((if f i then -1 else 1) * (x i / 16))
      map_add' := fun x y ↦ by
        ext i
        simp only [PiLp.add_apply]
        ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  refine ⟨AffineMap.const ℝ ℝ² (place s n f 0) + L.toAffineMap, funext fun x ↦ ?_⟩
  ext i
  change place s n f 0 i + s * ((if f i then -1 else 1) * (x i / 16)) = _
  rw [place_apply, place_apply]
  cases f i <;> simp <;> ring

lemma place_injective (hs : s ≠ 0) : Function.Injective (place s n f) := fun x y h ↦ by
  ext i
  have h1 := congrFun (congrArg WithLp.ofLp h) i
  change place s n f x i = place s n f y i at h1
  rw [place_apply, place_apply] at h1
  have h2 := add_left_cancel (mul_left_cancel₀ hs h1)
  cases hf : f i <;> simp only [hf, Bool.false_eq_true, ite_true, ite_false] at h2 <;> linarith

lemma image_convexHull_place (S : Set ℝ²) :
    place s n f '' convexHull ℝ S = convexHull ℝ (place s n f '' S) := by
  obtain ⟨T, hT⟩ := exists_affineMap s n f
  rw [← hT]
  exact T.image_convexHull S

lemma tri_place (P : Fin 3 → ℝ²) : tri (place s n f ∘ P) = place s n f '' tri P := by
  rw [tri, tri, image_convexHull_place, range_comp]

lemma place_sub (x y : ℝ²) (i : Fin 2) :
    (place s n f x - place s n f y) i = (if f i then -1 else 1) * (s / 16) * (x - y) i := by
  rw [PiLp.sub_apply, place_apply, place_apply, PiLp.sub_apply]
  cases f i <;> simp <;> ring

/-- The scalar products are multiplied by a constant. -/
lemma inner_place (x y z : ℝ²) : ⟪place s n f y - place s n f x, place s n f z - place s n f x⟫ =
    (s / 16) ^ 2 * ⟪y - x, z - x⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, place_sub, RCLike.inner_apply, conj_trivial]
  cases f 0 <;> cases f 1 <;> simp <;> ring

/-- The oriented area changes sign with each reflection. -/
lemma orient_place (x y z : ℝ²) : orient (place s n f x) (place s n f y) (place s n f z) =
    (if f 0 then -1 else 1) * (if f 1 then -1 else 1) * (s / 16) ^ 2 * orient x y z := by
  simp only [orient, ← PiLp.sub_apply, place_sub]
  ring

/-- The square is mapped to the square with side `s` and position `n`. -/
lemma image_meshSquare (hs : 0 < s) : place s n f '' meshSquare 16 =
    {z | ∀ i, n i * s ≤ z i ∧ z i ≤ (n i + 1) * s} := by
  ext z
  rw [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    obtain ⟨h1, h2⟩ := mem_meshSquare.1 hx i
    have h3 : 0 ≤ x i / 16 := by positivity
    have h4 : x i / 16 ≤ 1 := by linarith
    rw [place_apply, mul_comm s]
    cases f i <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) hs.le,
        mul_le_mul_of_nonneg_right (by linarith) hs.le⟩
  · intro hz
    refine ⟨WithLp.toLp 2 fun i ↦ if f i then 16 * (1 - (z i / s - n i))
      else 16 * (z i / s - n i), mem_meshSquare.2 fun i ↦ ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hz i
      rw [← le_div_iff₀ hs] at h1
      rw [← div_le_iff₀ hs] at h2
      change (if f i then _ else _) ∈ _
      cases f i <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
        constructor <;> linarith
    · ext i
      change s * (n i + if f i then 1 - (if f i then _ else _) / 16
        else (if f i then _ else _) / 16) = _
      cases f i <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> field_simp <;> ring

/-- The sides are mapped to sides. -/
lemma place_side (hs : 0 < s) {x : ℝ²} {i : Fin 2} {τ : Bool}
    (h : place s n f x i = (n i + if xor τ (f i) then 1 else 0) * s) :
    x i = if τ then 16 else 0 := by
  rw [place_apply, mul_comm] at h
  have h2 := add_left_cancel (mul_right_cancel₀ hs.ne' h)
  cases τ <;> cases hf : f i <;> simp [hf] at h2 ⊢ <;> linarith

/-- The vertices on the sides of the image are on grids which do not depend on the square. -/
lemma OnGrid.place (hs : 0 < s) {P : Fin 3 → ℝ²} {i : Fin 2} {τ : Bool} {q : ℕ} (hq : 0 < q)
    (h : OnGrid P i (if τ then 16 else 0) (16 / q)) :
    OnGrid (place s n f ∘ P) i ((n i + if xor τ (f i) then 1 else 0) * s) (s / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key : ∀ k, (Confinement.place s n f ∘ P) k i = (n i + if xor τ (f i) then 1 else 0) * s →
      P k i = if τ then 16 else 0 := fun _ hk ↦ place_side hs hk
  intro k hk
  obtain ⟨⟨t, ht⟩, h2⟩ := h k (key k hk)
  constructor
  · rw [Function.comp_apply, place_apply, ht]
    cases f (i + 1)
    · refine ⟨q * n (i + 1) + t, ?_⟩
      push_cast
      field_simp
    · refine ⟨q * n (i + 1) + q - t, ?_⟩
      push_cast
      simp only [ite_true]
      field_simp
      ring
  · intro l hl
    have h3 := h2 l (key l hl)
    rw [Function.comp_apply, Function.comp_apply, ← PiLp.sub_apply, place_sub, PiLp.sub_apply,
      abs_mul, abs_mul, abs_of_pos (by positivity : 0 < s / 16)]
    have h4 : |if f (i + 1) then (-1 : ℝ) else 1| = 1 := by cases f (i + 1) <;> simp
    rw [h4, one_mul]
    calc s / 16 * |P k (i + 1) - P l (i + 1)| ≤ s / 16 * (16 / q) := by gcongr
      _ = s / q := by field_simp

end Place

end Confinement
