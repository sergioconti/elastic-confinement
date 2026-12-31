/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.MeshTri
import Confinement.Regions.Lines

/-!
# The regions defined by the outermost rulings

The outermost rulings of the strip of an edge `h` are the lines `⟪na h, X⟫ = ca h` and
`⟪nb h, X⟫ = cb h`, with the origin at the center of the junction. If they are close to the lines
orthogonal to the edge, at the distance `σ ‖h.vec‖` from the center, then the corners of the
junctions are the intersections of the rulings of adjacent edges, and the assumption `Lines` holds
(`Rulings.lines`).
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- A vector is bounded by its products with two independent vectors. -/
lemma norm_le_of_two {p p' v : ℝ²} {D E : ℝ} (hD : 0 < D) (h : D ≤ Jt.wd p p') (n1 : ‖p‖ ≤ 2)
    (n2 : ‖p'‖ ≤ 2) (h1 : |⟪p, v⟫| ≤ E) (h2 : |⟪p', v⟫| ≤ E) : ‖v‖ ≤ 4 * E / D := by
  have hE : 0 ≤ E := (abs_nonneg _).trans h1
  have e : Jt.wd p p' • v = ⟪p', v⟫ • J p - ⟪p, v⟫ • J p' := by
    ext i
    fin_cases i <;> simp [J, Jt.wd, inner_two] <;> ring
  have h3 : ‖Jt.wd p p' • v‖ ≤ 4 * E := by
    rw [e]
    calc _ ≤ ‖⟪p', v⟫ • J p‖ + ‖⟪p, v⟫ • J p'‖ := norm_sub_le _ _
      _ = |⟪p', v⟫| * ‖p‖ + |⟪p, v⟫| * ‖p'‖ := by
        rw [norm_smul, norm_smul, Confinement.norm_J, Confinement.norm_J, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ ≤ E * 2 + E * 2 := by gcongr
      _ = _ := by ring
  rw [norm_smul, Real.norm_of_nonneg (hD.le.trans h)] at h3
  rw [le_div_iff₀ hD, mul_comm]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans h3

/-- The directions of two vectors which are close. -/
lemma dir_near {a b : ℝ²} (ha : a ≠ 0)
    (hb : b ≠ 0) : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have na := norm_pos_iff.2 ha
  have nb := norm_pos_iff.2 hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖b‖⁻¹ • ((‖b‖ - ‖a‖) • ‖a‖⁻¹ • a + (a - b)) := by
    match_scalars <;> field_simp
    ring
  have h1 : ‖(‖b‖ - ‖a‖) • ‖a‖⁻¹ • a‖ ≤ ‖a - b‖ := by
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ na.ne', mul_one,
      Real.norm_eq_abs, ← norm_sub_rev b a]
    exact abs_norm_sub_norm_le _ _
  rw [e, norm_smul, norm_inv, norm_norm, div_eq_inv_mul]
  gcongr
  exact (norm_add_le _ _).trans (by linarith)

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

/-- **The outermost rulings of the strips**, up to an error `η`. The point `o h` is the center of
the junction, and `2 σ ‖h.vec‖` is the width of the strip. -/
structure Rulings (M : MeshOK κ K N x Y) (η σ : ℝ) (o na nb : Dart N x Y → ℝ²)
    (ca cb : Dart N x Y → ℝ) : Prop where
  η_nonneg : 0 ≤ η
  σ_pos : 0 < σ
  σ_le : σ ≤ η
  center : ∀ h, o h.nxt = o h
  near : ∀ h, ‖o h - h.z‖ ≤ η * h.len
  near_a : ∀ h, ‖na h - h.dir‖ ≤ η
  near_b : ∀ h, ‖nb h - h.dir‖ ≤ η
  pos_a : ∀ h, |ca h + σ * ‖h.vec‖| ≤ η * σ * h.len
  pos_b : ∀ h, |cb h - σ * ‖h.vec‖| ≤ η * σ * h.len
  sep : ∀ h, ∀ z ∈ tri (Y.S h.q), cb h ≤ ⟪nb h, z - o h⟫ → ca h < ⟪na h, z - o h⟫
  op : ∀ h,
    (h.op M).q = h.q → ∀ z, ⟪na (h.op M), z - o (h.op M)⟫ - ca (h.op M) = -(⟪nb h, z - o h⟫ - cb h)

/-- The constants. -/
noncomputable def rC₁ (κ K : ℝ) : ℝ := 24 * K / gA κ K
noncomputable def rC (κ K : ℝ) : ℝ := 2 * K + rC₁ κ K + 1 + 2 * rC₁ κ K * K / κ

/-- The corners of the junctions, the directions and the lengths of their sides. -/
noncomputable def rQ (o na nb : Dart N x Y → ℝ²) (ca cb : Dart N x Y → ℝ) (h : Dart N x Y) : ℝ² :=
  o h + Jt.cr (nb h.nxt.nxt, cb h.nxt.nxt) (na h, ca h)
noncomputable def rL (Q : Dart N x Y → ℝ²) (h : Dart N x Y) : ℝ := ‖Q h.nxt - Q h‖
noncomputable def rt (Q : Dart N x Y → ℝ²)
    (h : Dart N x Y) : ℝ² := ‖Q h.nxt - Q h‖⁻¹ • (Q h.nxt - Q h)

lemma gA_le (M : MeshOK κ K N x Y) (h : Dart N x Y) : 0 < gA κ K ∧ gA κ K ≤ 1 := by
  have hκ := M.κ_pos
  have hK := M.one_le
  refine ⟨by rw [gA]; positivity, ?_⟩
  have hk := kap_le M h
  rw [gA, div_le_iff₀ (by positivity)]
  calc κ ^ 3 ≤ (K ^ 2) ^ 3 := by gcongr
    _ ≤ 1 * (2 * K ^ 6) := by
      have : 0 < K ^ 6 := by positivity
      linarith [show (K ^ 2) ^ 3 = K ^ 6 by ring]

section

variable {M : MeshOK κ K N x Y} {η σ : ℝ} {o na nb : Dart N x Y → ℝ²} {ca cb : Dart N x Y → ℝ}
  (H : Rulings M η σ o na nb ca cb) (hη : 6 * η ≤ gA κ K)

include H hη

/-- **The corners** are close to the ones of the reference triangle. -/
lemma Rulings.corner (h : Dart N x Y) : ⟪na h, rQ o na nb ca cb h - o h⟫ = ca h ∧
    ⟪nb h.nxt.nxt, rQ o na nb ca cb h - o h⟫ = cb h.nxt.nxt ∧
    ‖rQ o na nb ca cb h - o h - (2 * σ) • (h.s₁ - h.z)‖ ≤ rC₁ κ K * (η * σ * h.len) := by
  obtain ⟨g0, g1⟩ := gA_le M h
  have hη0 := H.η_nonneg
  have hσ := H.σ_pos
  have hK := M.one_le
  have hl := h.len_pos
  obtain ⟨v0, d0, -⟩ := h.dir_spec M
  obtain ⟨v0', d0', -⟩ := h.nxt.nxt.dir_spec M
  have a1 := H.near_a h
  have b1 := H.near_b h.nxt.nxt
  have na2 : ‖na h‖ ≤ 1 + η := by
    have := norm_add_le (na h - h.dir) h.dir
    rw [sub_add_cancel, d0] at this
    linarith
  have nb2 : ‖nb h.nxt.nxt‖ ≤ 1 + η := by
    have := norm_add_le (nb h.nxt.nxt - h.nxt.nxt.dir) h.nxt.nxt.dir
    rw [sub_add_cancel, d0'] at this
    linarith
  -- the angle
  have hD : gA κ K / 2 ≤ Jt.wd (nb h.nxt.nxt) (na h) := by
    have h1 : gA κ K ≤ Jt.wd h.nxt.nxt.dir h.dir := h.nxt.nxt.angle M
    have e : Jt.wd (nb h.nxt.nxt) (na h) = Jt.wd h.nxt.nxt.dir h.dir +
        ⟪J (nb h.nxt.nxt - h.nxt.nxt.dir), na h⟫ + ⟪J h.nxt.nxt.dir, na h - h.dir⟫ := by
      simp only [Jt.wd, inner_two, J, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have h2 : |⟪J (nb h.nxt.nxt - h.nxt.nxt.dir), na h⟫| ≤ η * 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Confinement.norm_J]
      exact mul_le_mul b1 (by linarith) (norm_nonneg _) hη0
    have h3 : |⟪J h.nxt.nxt.dir, na h - h.dir⟫| ≤ 1 * η := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Confinement.norm_J, d0']
      gcongr
    rw [e]
    linarith [(abs_le.1 h2).1, (abs_le.1 h3).1]
  obtain ⟨X, hX⟩ : ∃ X, X = Jt.cr (nb h.nxt.nxt, cb h.nxt.nxt) (na h, ca h) := ⟨_, rfl⟩
  have eX : rQ o na nb ca cb h - o h = X := by rw [rQ, hX, add_sub_cancel_left]
  obtain ⟨s1, s2⟩ :=
    Jt.cr_spec (p := (nb h.nxt.nxt, cb h.nxt.nxt)) (p' := (na h, ca h)) (by dsimp only; linarith)
  rw [← hX] at s1 s2
  dsimp only at s1 s2
  rw [eX]
  refine ⟨s2, s1, ?_⟩
  -- the reference corner
  have r0 : ‖h.s₁ - h.z‖ ≤ K * h.len := by
    rw [norm_sub_rev]
    exact h.radius_le M
  have ref : ∀ e : Dart N x Y,
      ⟪e.dir, e.s₁ - e.z⟫ = -(‖e.vec‖ / 2) ∧ ⟪e.dir, e.s₂ - e.z⟫ = ‖e.vec‖ / 2 := fun e ↦ by
    obtain ⟨w0, w1, w2⟩ := e.dir_spec M
    have k1 : gap e.s₁ e.s₂ e.s₁ = -(2 * ‖e.vec‖ * ⟪e.dir, e.s₁ - e.z⟫) := (gap_co M e e.s₁).1
    have k2 : gap e.s₁ e.s₂ e.s₂ = -(2 * ‖e.vec‖ * ⟪e.dir, e.s₂ - e.z⟫) := (gap_co M e e.s₂).1
    have k3 : gap e.s₁ e.s₂ e.s₁ = ‖e.vec‖ ^ 2 := by
      simp only [gap, dist_self, vec]
      rw [dist_eq_norm, norm_sub_rev]
      ring
    have k4 : gap e.s₁ e.s₂ e.s₂ = -‖e.vec‖ ^ 2 := by
      simp only [gap, dist_self, vec]
      rw [dist_eq_norm]
      ring
    constructor
    · refine mul_left_cancel₀ (mul_pos two_pos w0).ne' ?_
      linear_combination k1 - k3
    · refine mul_left_cancel₀ (mul_pos two_pos w0).ne' ?_
      linear_combination k2 - k4
  have key : ∀ (m d : ℝ²) (c : ℝ), ⟪m, X⟫ = c → ‖m - d‖ ≤ η → |c - 2 * σ * ⟪d, h.s₁ - h.z⟫| ≤
      η * σ * h.len → |⟪m, X - (2 * σ) • (h.s₁ - h.z)⟫| ≤ 3 * K * (η * σ * h.len) :=
    fun m d c k1 k2 k3 ↦ by
    have e : ⟪m, X - (2 * σ) • (h.s₁ - h.z)⟫ =
        (c - 2 * σ * ⟪d, h.s₁ - h.z⟫) - 2 * σ * ⟪m - d, h.s₁ - h.z⟫ := by
      rw [inner_sub_right, k1, real_inner_smul_right, inner_sub_left]
      ring
    have k4 : |2 * σ * ⟪m - d, h.s₁ - h.z⟫| ≤ 2 * σ * (η * (K * h.len)) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * σ)]
      gcongr
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul k2 r0 (norm_nonneg _) hη0)
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add k3 k4).trans ?_)
    have : η * σ * h.len ≤ K * (η * σ * h.len) := le_mul_of_one_le_left (by positivity) hK
    linarith
  have k1 := key (nb h.nxt.nxt) h.nxt.nxt.dir _ s1 b1 (by
    have := (ref h.nxt.nxt).2
    change ⟪h.nxt.nxt.dir, h.s₁ - h.z⟫ = _ at this
    rw [this]
    have := H.pos_b h.nxt.nxt
    change _ ≤ η * σ * h.len at this
    convert this using 2
    ring)
  have k2 := key (na h) h.dir _ s2 a1 (by
    rw [(ref h).1]
    have := H.pos_a h
    convert this using 2
    ring)
  refine (norm_le_of_two (by positivity : 0 < gA κ K / 2) hD (by linarith) (by linarith) k1
    k2).trans (le_of_eq ?_)
  rw [rC₁]
  field_simp
  ring

/-- **The assumption `Lines` holds.** -/
theorem Rulings.lines (hη' : rC κ K * η ≤ 1 / 2) : ∃ (Q t : Dart N x Y → ℝ²) (L : Dart N x Y → ℝ),
    Lines M (rC κ K * η) Q t na nb L ∧ (∀ h z, la Q na h z = ⟪na h, z - o h⟫ - ca h) ∧
    (∀ h z, lb Q nb h z = ⟪nb h, z - o h⟫ - cb h) ∧ Q = rQ o na nb ca cb ∧ t = rt Q := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = rQ o na nb ca cb := ⟨_, rfl⟩
  have C := H.corner hη
  rw [← hQ] at C
  have ea : ∀ h z, la Q na h z = ⟪na h, z - o h⟫ - ca h := fun h z ↦ by
    rw [← (C h).1, la, ← inner_sub_right]
    congr 1
    abel
  have eb : ∀ h z, lb Q nb h z = ⟪nb h, z - o h⟫ - cb h := fun h z ↦ by
    have := (C h.nxt).2.1
    rw [nxt_three, H.center h] at this
    rw [← this, lb, ← inner_sub_right]
    congr 1
    abel
  have hη0 := H.η_nonneg
  have hσ := H.σ_pos
  have hκ := M.κ_pos
  have hK := M.one_le
  have hK0 : 0 < K := by linarith
  -- the sides
  have side : ∀ h : Dart N x Y, Q h.nxt - Q h ≠ 0 ∧ ‖rt Q h - h.dir‖ ≤ rC κ K * η := fun h ↦ by
    obtain ⟨g0, -⟩ := gA_le M h
    have c0 : 0 < rC₁ κ K := by rw [rC₁]; positivity
    have hl := h.len_pos
    obtain ⟨v0, d0, d1⟩ := h.dir_spec M
    have e1 := (C h).2.2
    have e2 := (C h.nxt).2.2
    rw [H.center h] at e2
    change ‖_ - (2 * σ) • (h.s₂ - h.z)‖ ≤ rC₁ κ K * (η * σ * h.len) at e2
    have hb : ‖(2 * σ) • h.vec‖ = 2 * σ * ‖h.vec‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖(Q h.nxt - Q h) - (2 * σ) • h.vec‖ ≤ 2 * rC₁ κ K * η * σ * h.len := by
      have e : (Q h.nxt - Q h) - (2 * σ) • h.vec =
          (Q h.nxt - o h - (2 * σ) • (h.s₂ - h.z)) - (Q h - o h - (2 * σ) • (h.s₁ - h.z)) := by
        rw [vec]
        module
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add e2 e1).trans (le_of_eq (by ring)))
    have h2 : h.len ≤ K * ‖h.vec‖ / κ := by
      rw [le_div_iff₀ hκ, mul_comm]
      exact h.edge_ge M
    have h3 : 2 * rC₁ κ K * K / κ * η ≤ rC κ K * η := by
      gcongr
      rw [rC]
      linarith
    have h4 : 2 * rC₁ κ K * η * σ * h.len ≤ (2 * rC₁ κ K * K / κ * η) * (σ * ‖h.vec‖) := by
      calc _ ≤ 2 * rC₁ κ K * η * σ * (K * ‖h.vec‖ / κ) := by gcongr
        _ = _ := by ring
    have h5 : 0 < σ * ‖h.vec‖ := by positivity
    have hb0 : (2 * σ) • h.vec ≠ 0 := smul_ne_zero (by positivity) (norm_pos_iff.1 v0)
    have ha0 : Q h.nxt - Q h ≠ 0 := fun h0 ↦ by
      rw [h0, zero_sub, norm_neg, hb] at h1
      have := mul_le_mul_of_nonneg_right (h3.trans hη') h5.le
      linarith
    refine ⟨ha0, ?_⟩
    have ed : ‖(2 * σ) • h.vec‖⁻¹ • (2 * σ) • h.vec = h.dir := by
      rw [hb, dir, smul_smul]
      congr 1
      field_simp
    have h6 := dir_near ha0 hb0
    rw [ed] at h6
    refine h6.trans (le_trans ?_ h3)
    rw [hb, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨Q, rt Q, rL Q, ⟨?_, fun h ↦ norm_pos_iff.2 (side h).1, fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ (side h).2, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h z hz h1 ↦ ?_, fun h hq z ↦ ?_⟩,
    ea, eb, hQ, rfl⟩
  · by_cases hne : Nonempty (Dart N x Y)
    · obtain ⟨h⟩ := hne
      exact (norm_nonneg _).trans (side h).2
    · have g0 : 0 < gA κ K := by rw [gA]; positivity
      have c0 : 0 < rC₁ κ K := by rw [rC₁]; positivity
      have : 0 < rC κ K := by rw [rC]; positivity
      positivity
  · rw [rL, rt, smul_inv_smul₀ (norm_ne_zero_iff.2 (side h).1)]
    abel
  · rw [rt, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (side h).1)]
  all_goals
    obtain ⟨g0, -⟩ := gA_le M h
    have c0 : 0 < rC₁ κ K := by rw [rC₁]; positivity
    have c1 : 0 < 2 * rC₁ κ K * K / κ := by positivity
    have c2 : 1 ≤ rC κ K := by rw [rC]; linarith
  · exact (H.near_a h).trans (le_mul_of_one_le_left hη0 c2)
  · exact (H.near_b h).trans (le_mul_of_one_le_left hη0 c2)
  · have hl := h.len_pos
    have e1 := (C h).2.2
    have r0 : ‖h.s₁ - h.z‖ ≤ K * h.len := by
      rw [norm_sub_rev]
      exact h.radius_le M
    have hσ1 : σ ≤ 1 := by
      have : η ≤ rC κ K * η := le_mul_of_one_le_left hη0 c2
      linarith [H.σ_le]
    have e : Q h - h.z =
        (Q h - o h - (2 * σ) • (h.s₁ - h.z)) + (2 * σ) • (h.s₁ - h.z) + (o h - h.z) := by module
    rw [e]
    refine (norm_add₃_le).trans ?_
    have e3 : ‖(2 * σ) • (h.s₁ - h.z)‖ ≤ 2 * η * (K * h.len) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact H.σ_le
    have e4 : rC₁ κ K * (η * σ * h.len) ≤ rC₁ κ K * (η * 1 * h.len) := by gcongr
    have e5 : (2 * K + rC₁ κ K + 1) * (η * h.len) ≤ rC κ K * (η * h.len) := by
      gcongr
      rw [rC]
      linarith
    linarith [H.near h]
  · rw [eb] at h1
    rw [ea]
    linarith [H.sep h z hz (by linarith)]
  · rw [ea, eb]
    exact H.op h hq z

end

end Dyadic.Dart

end Confinement
