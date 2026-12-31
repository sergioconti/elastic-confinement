/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Mesh.Frame
import Confinement.Mesh.Tiling

/-!
# Coordinates at an edge

Two triangles on the two sides of an edge `A B`. We choose coordinates such that `A = (1, 0)`,
`B = (-1, 0)`, up to a rescaling by half the length of the edge. The positions of the other two
vertices and of the circumcenters depend only on the cotangents of the angles. So, up to
similarities, there are finitely many configurations in the triangulation of `Mesh/Global.lean`.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The cotangent of the angle at `X` of the triangle `A`, `B`, `X`. -/
noncomputable def ctg (X A B : ℝ²) : ℝ := ⟪A - X, B - X⟫ / |orient A B X|

/-- The third vertex, on the positive side of the edge, if `α`, `β` are the cotangents of the angles
at `(1, 0)` and `(-1, 0)`. -/
noncomputable def apex (α β : ℝ) : ℝ² := !₂[1 - α * (2 / (α + β)), 2 / (α + β)]

/-- The reflection at the edge. -/
def refl (z : ℝ²) : ℝ² := !₂[z 0, -z 1]

/-- The point with coordinates `y`. The unit of length is `h`. -/
def pos (h : ℝ) (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (y : ℝ²) : ℝ² := h • (m + L y)

lemma inv_smul_pos {h : ℝ} (hh : h ≠ 0) (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (y : ℝ²) :
    h⁻¹ • pos h m L y = m + L y := by rw [pos, smul_smul, inv_mul_cancel₀ hh, one_smul]

lemma pos_sub (h : ℝ) (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (y y' : ℝ²) :
    pos h m L y - pos h m L y' = h • L (y - y') := by
  rw [pos, pos, ← smul_sub, add_sub_add_left_eq_sub, map_sub]

lemma norm_pos_sub {h : ℝ} (hh : 0 < h) (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (y y' : ℝ²) :
    ‖pos h m L y - pos h m L y'‖ = h * ‖y - y'‖ := by
  rw [pos_sub, norm_smul, L.norm_map, Real.norm_eq_abs, abs_of_pos hh]

lemma pos_injective {h : ℝ} (hh : h ≠ 0) (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) :
    Function.Injective (pos h m L) := fun y y' e ↦ by
  have h1 := congrArg (h⁻¹ • ·) e
  simp only [inv_smul_pos hh] at h1
  exact L.injective (add_left_cancel h1)

lemma pos_sum (h : ℝ) (m : ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∑ i, w i = 1) (y : ι → ℝ²) : ∑ i, w i • pos h m L (y i) = pos h m L (∑ i, w i • y i) := by
  simp only [pos, map_sum, map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  · rw [← Finset.sum_smul, hw, one_smul]
  · exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

/-- The isometry with given images of the coordinate vectors. -/
lemma exists_isometry {u : ℝ²} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) {s : ℝ} (hs : s ^ 2 = 1) :
    ∃ L : ℝ² ≃ₗᵢ[ℝ] ℝ², ∀ z, L z = !₂[z 0 * u 0 - s * z 1 * u 1, z 0 * u 1 + s * z 1 * u 0] := by
  let T : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun z ↦ !₂[z 0 * u 0 - s * z 1 * u 1, z 0 * u 1 + s * z 1 * u 0]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
  have hT : ∀ z, ‖T z‖ = ‖z‖ := fun z ↦ by
    have h1 : ‖T z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (z 0 * u 0 - s * z 1 * u 1) ^ 2 + (z 0 * u 1 + s * z 1 * u 0) ^ 2 = _
      linear_combination (z 0 ^ 2 + s ^ 2 * z 1 ^ 2) * hu + z 1 ^ 2 * hs
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  exact ⟨LinearIsometry.toLinearIsometryEquiv ⟨T, hT⟩ rfl, fun z ↦ rfl⟩

/-- The isometry which maps the first coordinate vector to the direction of `A - B`. -/
lemma exists_edgeL (A B : ℝ²) : ∃ L : ℝ² ≃ₗᵢ[ℝ] ℝ², A ≠ B → ∀ z,
    L z = !₂[z 0 * ((A 0 - B 0) / ‖A - B‖) - z 1 * ((A 1 - B 1) / ‖A - B‖),
      z 0 * ((A 1 - B 1) / ‖A - B‖) + z 1 * ((A 0 - B 0) / ‖A - B‖)] := by
  by_cases h : A = B
  · exact ⟨LinearIsometryEquiv.refl ℝ ℝ², fun h' ↦ absurd h h'⟩
  have h0 : ‖A - B‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  have h1 : ‖A - B‖ ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  obtain ⟨L, hL⟩ := exists_isometry (u := !₂[(A 0 - B 0) / ‖A - B‖, (A 1 - B 1) / ‖A - B‖]) (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    linarith) (s := 1) (by norm_num)
  exact ⟨L, fun _ z ↦ by rw [hL]; simp⟩

/-- The isometry of the coordinates at the edge `A B`. It depends only on `A - B`. -/
noncomputable def edgeL (A B : ℝ²) : ℝ² ≃ₗᵢ[ℝ] ℝ² := (exists_edgeL (A - B) 0).choose

/-- Half the length of the edge. -/
noncomputable def edgeH (A B : ℝ²) : ℝ := ‖A - B‖ / 2

/-- The midpoint of the edge, divided by half the length. -/
noncomputable def edgeM (A B : ℝ²) : ℝ² := (2 * edgeH A B)⁻¹ • (A + B)

/-- The point with coordinates `y` at the edge `A B`. -/
noncomputable def epos (A B y : ℝ²) : ℝ² := pos (edgeH A B) (edgeM A B) (edgeL A B) y

lemma edgeH_pos {A B : ℝ²} (h : A ≠ B) : 0 < edgeH A B := by
  have : 0 < ‖A - B‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  rw [edgeH]
  positivity

/-- **The coordinates at an edge.** The endpoints are `(1, 0)` and `(-1, 0)`. The other vertices of
the two triangles depend only on the cotangents of the angles. -/
theorem edgeFrame_spec {A B : ℝ²} (hAB : A ≠ B) : A = epos A B !₂[1, 0] ∧ B = epos A B !₂[-1, 0] ∧
    (∀ X, orient A B X < 0 → X = epos A B (apex (ctg A B X) (ctg B X A))) ∧
    ∀ X, 0 < orient A B X → X = epos A B (refl (apex (ctg A B X) (ctg B X A))) := by
  obtain ⟨l, hld⟩ : ∃ l, l = edgeH A B := ⟨_, rfl⟩
  have l0 : 0 < l := hld ▸ edgeH_pos hAB
  have hn : ‖A - B‖ = 2 * l := by rw [hld, edgeH]; ring
  have l2 : 4 * l ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
    have : ‖A - B‖ ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    rw [← this, hn]
    ring
  obtain ⟨u, hu⟩ : ∃ u : ℝ², u = !₂[(A 0 - B 0) / (2 * l), (A 1 - B 1) / (2 * l)] := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L, L = edgeL A B := ⟨_, rfl⟩
  have hL : ∀ z, L z = !₂[z 0 * u 0 - 1 * z 1 * u 1, z 0 * u 1 + 1 * z 1 * u 0] := fun z ↦ by
    have h1 := (exists_edgeL (A - B) 0).choose_spec (sub_ne_zero.2 hAB) z
    rw [hLd, edgeL, h1, hu, sub_zero, hn]
    simp
  obtain ⟨s, hs1⟩ : ∃ s : ℝ, s = 1 := ⟨1, rfl⟩
  have hs : s ^ 2 = 1 := by rw [hs1]; norm_num
  rw [← hs1] at hL
  obtain ⟨m, hm⟩ : ∃ m : ℝ², m = !₂[(A 0 + B 0) / (2 * l), (A 1 + B 1) / (2 * l)] := ⟨_, rfl⟩
  have hepos : ∀ y, epos A B y = pos l m L y := fun y ↦ by
    have h1 : edgeM A B = m := by
      ext i
      rw [edgeM, ← hld, hm]
      fin_cases i <;> simp <;> ring
    rw [epos, ← hld, h1, ← hLd]
  simp only [hepos]
  have hpos : ∀ y i, pos l m L y i = l * (m i + L y i) := fun _ _ ↦ rfl
  have hA : A = pos l m L !₂[1, 0] := by
    ext i
    rw [hpos, hL]
    fin_cases i <;> simp [hm, hu] <;> field_simp <;> ring
  have hB : B = pos l m L !₂[-1, 0] := by
    ext i
    rw [hpos, hL]
    fin_cases i <;> simp [hm, hu] <;> field_simp <;> ring
  have key : ∀ (Y : ℝ²) (r : ℝ), r ^ 2 = 1 → 0 < -(s * r * orient A B Y) →
      Y = pos l m L !₂[1 - ctg A B Y * (2 / (ctg A B Y + ctg B Y A)),
        r * (2 / (ctg A B Y + ctg B Y A))] := by
    intro Y r hr hY
    set o := orient A B Y with ho
    have ho0 : o ≠ 0 := fun e ↦ by simp [e] at hY
    have hab : |o| = -(s * r * o) := by
      have h1 : |s * r| = 1 := by
        have : (s * r) ^ 2 = 1 := by rw [mul_pow, hs, hr, one_mul]
        exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs, this])
      rw [← abs_of_pos hY, abs_neg, abs_mul, h1, one_mul]
    have e1 : ctg A B Y = ((B 0 - A 0) * (Y 0 - A 0) + (B 1 - A 1) * (Y 1 - A 1)) / |o| := by
      rw [ctg, GFrame.inner_two]
      congr 2
      rw [ho]
      simp only [orient]
      ring
    have e2 : ctg B Y A = ((Y 0 - B 0) * (A 0 - B 0) + (Y 1 - B 1) * (A 1 - B 1)) / |o| := by
      rw [ctg, GFrame.inner_two]
      congr 2
      rw [ho]
      simp only [orient]
      ring
    have hab0 : |o| ≠ 0 := abs_ne_zero.2 ho0
    have e3 : ctg A B Y + ctg B Y A = 4 * l ^ 2 / |o| := by
      rw [e1, e2, ← add_div, l2]
      ring
    have e4 : 2 / (ctg A B Y + ctg B Y A) = |o| / (2 * l ^ 2) := by
      rw [e3]
      field_simp
      ring
    have e5 : ctg A B Y * (2 / (ctg A B Y + ctg B Y A)) =
        ((B 0 - A 0) * (Y 0 - A 0) + (B 1 - A 1) * (Y 1 - A 1)) / (2 * l ^ 2) := by
      rw [e4, e1]
      field_simp
    have e6 : s * (r * (2 / (ctg A B Y + ctg B Y A))) = -o / (2 * l ^ 2) := by
      rw [e4, hab]
      have : s * (r * (-(s * r * o) / (2 * l ^ 2))) = -(s ^ 2 * r ^ 2 * o) / (2 * l ^ 2) := by ring
      rw [this, hs, hr, one_mul, one_mul]
    have ho' : o = (B 0 - A 0) * (Y 1 - A 1) - (B 1 - A 1) * (Y 0 - A 0) := rfl
    ext i
    rw [hpos, hL, hm, hu]
    fin_cases i
    · change Y 0 = l * ((A 0 + B 0) / (2 * l) +
        ((1 - ctg A B Y * (2 / (ctg A B Y + ctg B Y A))) * ((A 0 - B 0) / (2 * l)) -
        s * (r * (2 / (ctg A B Y + ctg B Y A))) * ((A 1 - B 1) / (2 * l))))
      rw [e5, e6, ho']
      field_simp
      linear_combination (Y 0 - A 0) * l2
    · change Y 1 = l * ((A 1 + B 1) / (2 * l) +
        ((1 - ctg A B Y * (2 / (ctg A B Y + ctg B Y A))) * ((A 1 - B 1) / (2 * l)) +
        s * (r * (2 / (ctg A B Y + ctg B Y A))) * ((A 0 - B 0) / (2 * l))))
      rw [e5, e6, ho']
      field_simp
      linear_combination (Y 1 - A 1) * l2
  refine ⟨hA, hB, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · have h1 := key X 1 (by norm_num) (by rw [hs1]; linarith)
    rwa [one_mul] at h1
  · have h1 := key X (-1) (by norm_num) (by rw [hs1]; linarith)
    rw [neg_one_mul] at h1
    exact h1

/-! ### The circumcenter -/

/-- The point `c` has the same distance from the three vertices. -/
def IsCC (P : Fin 3 → ℝ²) (c : ℝ²) : Prop := ∀ i, ‖c - P i‖ = ‖c - P 0‖

lemma IsCC.unique {P : Fin 3 → ℝ²} (hP : LinearIndependent ℝ ![P 1 - P 0, P 2 - P 0]) {c c' : ℝ²}
    (h : IsCC P c) (h' : IsCC P c') : c = c' := by
  have key : ∀ i, ⟪c - c', P i - P 0⟫ = 0 := fun i ↦ by
    have h1 := congrArg (· ^ 2) (h i)
    have h2 := congrArg (· ^ 2) (h' i)
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      PiLp.sub_apply] at h1 h2
    rw [GFrame.inner_two]
    simp only [PiLp.sub_apply]
    linarith
  exact sub_eq_zero.1 (center_nondegenerate (R := 1) (q₁ := 0) (q₂ := P 1 - P 0) (q₃ := P 2 - P 0)
    (G' := 0) one_ne_zero (by simpa using hP) (by simp) (by simp [key]) (by simp [key])).2

/-- The barycentric coordinates of the circumcenter, in terms of the cotangents of the angles. -/
theorem cc_coord {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : α * β + r * (α + β) = 1) :
    (!₂[0, r] : ℝ²) = (α * (β + r) / 2) • !₂[1, 0] + (β * (α + r) / 2) • !₂[-1, 0] +
      (r * (α + β) / 2) • apex α β ∧
    α * (β + r) / 2 + β * (α + r) / 2 + r * (α + β) / 2 = 1 ∧
    ‖(!₂[0, r] : ℝ²) - !₂[1, 0]‖ = √(1 + r ^ 2) ∧ ‖(!₂[0, r] : ℝ²) - !₂[-1, 0]‖ = √(1 + r ^ 2) ∧
    ‖(!₂[0, r] : ℝ²) - apex α β‖ = √(1 + r ^ 2) := by
  have hs : 0 < α + β := by positivity
  have hr : r = (1 - α * β) / (α + β) := by
    field_simp
    linarith
  refine ⟨?_, by linarith, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [apex]
      field_simp
      ring
    · simp [apex]
      field_simp
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    congr 1
    simp only [apex, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hr]
    field_simp
    ring

/-- The relation between the cotangents of the angles of a triangle. -/
theorem ctg_sum {A B X : ℝ²} (h : orient A B X ≠ 0) :
    ctg A B X * ctg B X A + ctg X A B * (ctg A B X + ctg B X A) = 1 := by
  have e1 : |orient B X A| = |orient A B X| := by
    congr 1
    simp only [orient]
    ring
  have e2 : |orient X A B| = |orient A B X| := by
    congr 1
    simp only [orient]
    ring
  have h0 : |orient A B X| ≠ 0 := abs_ne_zero.2 h
  have h2 : |orient A B X| ^ 2 = orient A B X ^ 2 := sq_abs _
  simp only [ctg, GFrame.inner_two, PiLp.sub_apply]
  rw [e1, e2]
  field_simp
  rw [h2]
  simp only [orient]
  ring

/-- The orientation in the coordinates of an edge. -/
lemma orient_epos {A B : ℝ²} (hAB : A ≠ B) (x y z : ℝ²) :
    orient (epos A B x) (epos A B y) (epos A B z) = edgeH A B ^ 2 * orient x y z ∧
    edgeL A B (GFrame.J x) = GFrame.J (edgeL A B x) := by
  have hL := (exists_edgeL (A - B) 0).choose_spec (sub_ne_zero.2 hAB)
  have hl := edgeH_pos hAB
  obtain ⟨c, hc⟩ : ∃ c, c = ((A - B) 0 - (0 : ℝ²) 0) / ‖A - B - 0‖ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ((A - B) 1 - (0 : ℝ²) 1) / ‖A - B - 0‖ := ⟨_, rfl⟩
  have hL' : ∀ z, edgeL A B z = !₂[z 0 * c - z 1 * d, z 0 * d + z 1 * c] := fun z ↦ by
    rw [hc, hd]
    exact hL z
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    have h1 := (edgeL A B).norm_map !₂[1, 0]
    have h2 : ‖edgeL A B !₂[1, 0]‖ ^ 2 = ‖(!₂[1, 0] : ℝ²)‖ ^ 2 := by rw [h1]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      hL'] at h2
    simpa using h2
  constructor
  · simp only [epos, pos, orient, PiLp.smul_apply, PiLp.add_apply, hL', smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination edgeH A B ^ 2 * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) * hcd
  · rw [hL', hL']
    ext i
    fin_cases i
    · simp [GFrame.J]
      ring
    · simp [GFrame.J]
      ring

end Confinement
