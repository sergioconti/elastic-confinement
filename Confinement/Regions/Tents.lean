/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.OuterMesh
import Confinement.Regions.Thin
import Confinement.Strips.TentGeo

/-!
# The tents of the mesh

[CM], Section 7.2, "Outside the cuts". A genuine edge is on a common side of two affine triangles.
Its rounded crease is the set `core`, which contains the open edge (`TentPar.seg_core`). The tent
`tentP` is a larger closed set. It is a thin neighborhood of the edge in the sense of `Thin`
(`TentPar.thin`), so that `thin_thin` and `Lines.thin_cell`, `Lines.thin_corridor`,
`Lines.thin_junction` can be used. The part of the tent outside of the core is divided by the
outermost rulings into three parts. There the pair is the one of the first site, the one of the
strips, and the one of the second site (`TentPar.outer`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-! ### The units of the edge -/

section

variable (M : MeshOK κ K N x Y) {m : Dart N x Y → ℝ} (e : Dart N x Y)

include M

lemma eu_line (z : ℝ²) (t : ℝ) : eu m e (z + t • e.vec) = eu m e z + !₂[t, 0] := by
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  have h1 : ⟪e.dir, e.dir⟫ = 1 := by rw [real_inner_self_eq_norm_sq, v1, one_pow]
  have h2 : ⟪J e.dir, e.dir⟫ = 0 := inner_J_self _
  have e1 : z + t • e.vec - e.cut m = (z - e.cut m) + (t * ‖e.vec‖) • e.dir := by
    rw [mul_smul, v2]; abel
  ext i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [eu, fr, PiLp.smul_apply, PiLp.add_apply, Matrix.cons_val_zero, smul_eq_mul]
    rw [e1, inner_add_right, real_inner_smul_right, h1]
    field_simp
  · simp only [eu, fr, PiLp.smul_apply, PiLp.add_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    rw [e1, inner_add_right, real_inner_smul_right, h2]
    ring

omit M in
lemma eu_cut : eu m e (e.cut m) = 0 := by
  ext i
  revert i
  exact Fin.forall_fin_two.2 ⟨by simp [eu, fr], by simp [eu, fr]⟩

/-- The two sites. -/
lemma eu_sites : eu m e e.s₁ = !₂[-(1 / 2 + m e), 0] ∧ eu m e e.s₂ = !₂[1 / 2 - m e, 0] := by
  have e1 : e.s₁ = e.cut m + (-(1 / 2 + m e)) • e.vec := by rw [cut, cutPt]; module
  have e2 : e.s₂ = e.cut m + (1 / 2 - m e) • e.vec := by rw [cut, cutPt, vec]; module
  constructor
  · conv_lhs => rw [e1, eu_line M, eu_cut, zero_add]
  · conv_lhs => rw [e2, eu_line M, eu_cut, zero_add]

lemma eu_dist (z w : ℝ²) : ‖z - w‖ = ‖e.vec‖ * ‖eu m e z - eu m e w‖ := by
  obtain ⟨v0, v1, -⟩ := e.dir_spec M
  have e1 : eu m e z - eu m e w = ‖e.vec‖⁻¹ • fr e.dir (z - w) := by
    ext i
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [eu, fr, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero, smul_eq_mul,
        inner_sub_right]
      ring
    · simp only [eu, fr, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, inner_sub_right]
      ring
  rw [e1, norm_smul, norm_inv, norm_norm, norm_fr v1, mul_inv_cancel_left₀ v0.ne']

lemma continuous_eu : Continuous (eu m e) := by
  refine continuous_iff_continuousAt.2 fun z ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  obtain ⟨v0, -, -⟩ := e.dir_spec M
  have h1 : ∀ w, ‖eu m e w - eu m e z‖ = ‖e.vec‖⁻¹ * ‖w - z‖ :=
    fun w ↦ by rw [eu_dist M e w z, inv_mul_cancel_left₀ v0.ne']
  simp only [h1]
  have : Tendsto (fun w ↦ ‖e.vec‖⁻¹ * ‖w - z‖) (𝓝 z) (𝓝 (‖e.vec‖⁻¹ * ‖z - z‖)) :=
    (show Continuous fun w : ℝ² ↦ ‖e.vec‖⁻¹ * ‖w - z‖ by fun_prop).tendsto z
  simpa using this

/-- **A genuine edge** separates its two triangles: the triangle `h` is on the side `ν`. -/
theorem side_sign (hne : (e.op M).q ≠ e.q) {h : Dart N x Y} {ν : ℝ} (hS : Side M e h ν) {z : ℝ²}
    (hz : z ∈ tri (Y.S h.q)) : 0 ≤ ν * eu m e z 1 := by
  have key : ∀ f : Dart N x Y, (f.op M).q ≠ f.q → ∀ z ∈ tri (Y.S f.q), 0 ≤ ⟪J f.vec, z - f.s₁⟫ :=
    fun f hf z hz ↦ by
    obtain ⟨-, -, d, d0, hd, -⟩ := f.op_spec M
    rcases f.op_side M with h | ⟨l, m, ⟨n, a1⟩, i, hi, hs⟩
    · exact absurd h hf
    have hO := (M.sited f.q).orient
    have k1 := sp_mem_side (M.sited f.q) l i
    have k2 := sp_mem_side (M.sited f.q) l (i + 1)
    have k3 : lam (Y.S f.q) l f.s₁ = 0 ∧ lam (Y.S f.q) l f.s₂ = 0 := by
      rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      exacts [⟨k1, k2⟩, ⟨k2, k1⟩]
    have k4 := Y.neighbor_side M.hA M.ha M.ha' M.hβ n a1 ((f.op M).tr.v.lam_pos (M.sited _))
    have k5 := f.tr.v.lam_pos (M.sited _) l
    have v0 := (f.dir_spec M).1
    -- an affine function which vanishes on the line
    obtain ⟨c, hc⟩ : ∃ c, ∀ w, lam (Y.S f.q) l w = c * ⟪J f.vec, w - f.s₁⟫ := by
      obtain ⟨p, hp⟩ : ∃ p : ℝ², ∀ w, lam (Y.S f.q) l w = lam (Y.S f.q) l f.s₁ + ⟪p, w - f.s₁⟫ := by
        refine ⟨(orient (Y.S f.q 0) (Y.S f.q 1) (Y.S f.q 2))⁻¹ •
          J (Y.S f.q (l + 2) - Y.S f.q (l + 1)), fun w ↦ ?_⟩
        simp only [lam, orient, inner_two, J, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have p1 : ⟪p, f.vec⟫ = 0 := by
        have := hp f.s₂
        rw [k3.1, k3.2, zero_add] at this
        exact this.symm
      refine ⟨⟪p, J f.vec⟫ / ‖f.vec‖ ^ 2, fun w ↦ ?_⟩
      rw [hp, k3.1, zero_add]
      have e2 : ‖f.vec‖ ^ 2 = f.vec 0 ^ 2 + f.vec 1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_two]; ring
      have v2 : f.vec 0 ^ 2 + f.vec 1 ^ 2 ≠ 0 := by rw [← e2]; positivity
      rw [e2]
      simp only [inner_two, J, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at p1 ⊢
      field_simp
      linear_combination (f.vec 0 * (w 0 - f.s₁ 0) + f.vec 1 * (w 1 - f.s₁ 1)) * p1
    have c0 : 0 < c := by
      have h1 : f.z - f.s₁ = ((f.op M).z - f.s₁) + d • J f.vec := by
        change _ = _ + d • J (f.s₂ - f.s₁)
        rw [hd]
        abel
      rw [hc] at k4 k5
      rw [h1, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        Confinement.norm_J] at k5
      have h2 : 0 < c * (d * ‖f.vec‖ ^ 2) := by linarith
      exact (mul_pos_iff_of_pos_right (by positivity)).1 h2
    have h3 := (mem_tri_iff hO).1 hz l
    rw [hc] at h3
    exact (mul_nonneg_iff_of_pos_left c0).1 h3
  obtain ⟨v0, v1, v2⟩ := e.dir_spec M
  obtain ⟨o1, o2, -⟩ := e.op_spec M
  have e1 : eu m e z 1 = (‖e.vec‖ ^ 2)⁻¹ * ⟪J e.vec, z - e.s₁⟫ := by
    have h1 : J e.vec = ‖e.vec‖ • J e.dir := by rw [← J_smul, v2]
    have h2 : z - e.cut m = (z - e.s₁) - (1 / 2 + m e) • e.vec := by rw [cut, cutPt]; abel
    have h3 : ⟪J e.dir, e.vec⟫ = 0 := by
      conv_lhs => rw [← v2]
      rw [real_inner_smul_right, inner_J_self, mul_zero]
    simp only [eu, fr, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    rw [h2, inner_sub_right, real_inner_smul_right, h3, h1, real_inner_smul_left]
    field_simp
    ring
  rw [e1]
  rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [one_mul]
    exact mul_nonneg (by positivity) (key _ hne z hz)
  · have h1 := key (e.op M) (by rw [op_op]; exact hne.symm) z hz
    rw [vec_op, o1] at h1
    have h2 : ⟪J (-e.vec), z - e.s₂⟫ = -⟪J e.vec, z - e.s₁⟫ := by
      simp only [inner_two, J, vec, PiLp.neg_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [h2] at h1
    have : 0 ≤ (‖e.vec‖ ^ 2)⁻¹ * -⟪J e.vec, z - e.s₁⟫ := mul_nonneg (by positivity) h1
    linarith

end

/-! ### The tent in the plane -/

/-- The parameters of the rounded crease of the edge `e`, with `2 n + 1` teeth: the units of the
edge, and the slopes for which the width vanishes at the two sites. -/
structure TentPar (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ) (m s : Dart N x Y → ℝ) (K₀ : ℝ)
    (e : Dart N x Y) (n : ℕ) {k : Cst} (T : Th k) : Prop where
  z : T.z = 0
  ε : T.ε = Unit.ε K₀ n ((nums M F V g r m s e).b 0)
  w : T.w₀ = Unit.w K₀ n ((nums M F V g r m s e).b 0)
  l : T.l = Unit.l K₀ ((nums M F V g r m s e).b 0)
  W : (2 * n + 1) * T.w₀ = Unit.W K₀ ((nums M F V g r m s e).b 0)
  sl : T.sl * (1 / 2 + m e) = 1
  sr : T.sr * (tB M F V g r m s e * (1 / 2 - m e) -
    Lift.D₀ ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c) = 1
  sl_pos : 0 < T.sl
  sr_pos : 0 < T.sr
  sl_le : T.sl ≤ 8
  sr_le : T.sr ≤ 8
  Λ : k.Λ = 8
  u : 0 < (nums M F V g r m s e).b 0
  T₀ :
    0 < Lift.T₀ ((nums M F V g r m s e).p 0) ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c

section

variable {k : Cst} (T : Th k) (Φ : ℝ² ≃ₜ ℝ²) (m : Dart N x Y → ℝ) (e : Dart N x Y)

/-- The tent and its core. -/
def tentP : Set ℝ² := {z | Φ.symm (eu m e z) ∈ T.tent (5 / 2)}
def core : Set ℝ² := {z | |Φ.symm (eu m e z) 1| < 9 / 4 * T.ξ (Φ.symm (eu m e z) 0)}

end

section

variable {M : MeshOK κ K N x Y} {r : ℝ} {m s : Dart N x Y → ℝ} {K₀ : ℝ} {e : Dart N x Y} {n : ℕ}
  {k : Cst} {T : Th k} (hT : TentPar M F V g r m s K₀ e n T) {δ' C Cδ' : ℝ} {G₀ : ℝ² → ℝ}
  {V₀ : Fin 2 → ℝ² → ℝ} {Φ : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {R' : Region}

include hT

lemma TentPar.closed (Φ : ℝ² ≃ₜ ℝ²) :
    IsClosed (tentP T Φ m e) ∧ IsOpen (core T Φ m e) ∧ core T Φ m e ⊆ tentP T Φ m e := by
  have h0 : Continuous fun z ↦ Φ.symm (eu m e z) := Φ.symm.continuous.comp (continuous_eu M e)
  have hξ : Continuous T.ξ := continuous_iff_continuousAt.2 fun x ↦ (Th.dξ (T := T) x).continuousAt
  have c0 : Continuous fun z ↦ Φ.symm (eu m e z) 0 := (co 0).continuous.comp h0
  have c1 : Continuous fun z ↦ Φ.symm (eu m e z) 1 := (co 1).continuous.comp h0
  refine ⟨?_, isOpen_lt c1.abs (continuous_const.mul (hξ.comp c0)), fun z hz ↦ ?_⟩
  · change IsClosed ({z : ℝ² | |Φ.symm (eu m e z) 1| ≤ 5 / 2 * T.ξ (Φ.symm (eu m e z) 0)} ∩ ({z : ℝ²
      | 0 ≤ 1 + T.sl * Φ.symm (eu m e z) 0} ∩ {z : ℝ² | 0 ≤ 1 - T.sr * Φ.symm (eu m e z) 0}))
    exact (isClosed_le c1.abs (continuous_const.mul (hξ.comp c0))).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop)))
  · have hz : |Φ.symm (eu m e z) 1| < 9 / 4 * T.ξ (Φ.symm (eu m e z) 0) := hz
    have hε := T.hε
    have h1 : 0 < T.ξ (Φ.symm (eu m e z) 0) := by linarith [abs_nonneg (Φ.symm (eu m e z) 1)]
    obtain ⟨a1, a2⟩ := Th.ξ_le hT.z hT.sl_pos.le hT.sr_pos.le (Φ.symm (eu m e z) 0)
    exact ⟨by linarith, ((mul_pos_iff_of_pos_left hε).1 (h1.trans_le a1)).le,
      ((mul_pos_iff_of_pos_left hε).1 (h1.trans_le a2)).le⟩

variable (H : Th.Returned T (dd M g r e) n ((nums M F V g r m s e).p 0)
  ((nums M F V g r m s e).p 1) (nums M F V g r m s e).ω ((nums M F V g r m s e).b 0)
  ((nums M F V g r m s e).b 1) (nums M F V g r m s e).c δ' C Cδ' G₀ V₀ Φ g' v' R')

include H

/-- **The tips of the crease are the sites.** -/
theorem TentPar.tips : Φ !₂[-(1 / T.sl), 0] = eu m e e.s₁ ∧ Φ !₂[1 / T.sr, 0] = eu m e e.s₂ := by
  obtain ⟨e1, e2⟩ := eu_sites M (m := m) e
  have s1 := hT.sl_pos
  have s2 := hT.sr_pos
  have hc : (2 * n + 1) * T.w₀ ≤ 1 / 320 := H.cut.trans (le_of_eq (by rw [hT.Λ]; norm_num))
  have hw : 0 ≤ (2 * (n : ℝ) + 1) * T.w₀ := mul_nonneg (by positivity) T.w₀_pos.le
  have key : ∀ t, 0 < t → t ≤ 8 → (2 * n + 1) * T.w₀ * t ≤ 1 := fun t t0 t1 ↦ by
    calc _ ≤ 1 / 320 * (8 : ℝ) := by gcongr
      _ ≤ 1 := by norm_num
  constructor
  · rw [H.tip_left hT.z s1 s2.le (key _ s1 hT.sl_le), e1,
      show 1 / T.sl = 1 / 2 + m e by rw [div_eq_iff s1.ne', mul_comm]; exact hT.sl.symm]
  · rw [e2]
    refine H.tip_right hT.z s1.le s2 (key _ s2 hT.sr_le) hT.u.ne' hT.T₀.ne' ?_
    rw [div_eq_iff s2.ne', mul_comm]
    exact hT.sr.symm

/-- **The tent is a thin neighborhood of the edge.** -/
theorem TentPar.thin {z : ℝ²} (hz : z ∈ tentP T Φ m e) : Thin (80 * T.ε) e.s₁ e.s₂ z := by
  have s1 := hT.sl_pos
  have s2 := hT.sr_pos
  have hε := T.hε
  obtain ⟨t1, t2⟩ := hT.tips H
  obtain ⟨e1, e2⟩ := eu_sites M (m := m) e
  obtain ⟨q, hq⟩ : ∃ q, q = Φ.symm (eu m e z) := ⟨_, rfl⟩
  have hq' : Φ q = eu m e z := by rw [hq, Homeomorph.apply_symm_apply]
  have hz : q ∈ T.tent (5 / 2) := by rw [hq]; exact hz
  obtain ⟨x, hx, -, h1, -⟩ := H.tent_near hT.z s1 s2 (by norm_num) hz
  obtain ⟨c1, c2⟩ := H.tent_cone hT.z s1 s2 (by norm_num) hz
  rw [t1, e1, t2, e2] at hx
  rw [hq', t1] at c1
  rw [hq', t2] at c2
  have hs : q 1 = eu m e z 1 := by rw [← H.snd q, hq']
  rw [hq', hs] at h1
  have hx1 : -(1 / 2 + m e) ≤ x := hx.1
  have hx2 : x ≤ 1 / 2 - m e := hx.2
  have v0 := (e.dir_spec M).1
  obtain ⟨b, hb⟩ : ∃ b, b = e.s₁ + (x + (1 / 2 + m e)) • e.vec := ⟨_, rfl⟩
  have eb : eu m e b = !₂[x, 0] := by
    rw [hb, eu_line M, e1]
    ext i
    revert i
    exact Fin.forall_fin_two.2 ⟨by simp only [PiLp.add_apply, Matrix.cons_val_zero]; ring, by simp⟩
  have d := eu_dist M (m := m) e z b
  rw [eb] at d
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [segment_eq_image']
    exact ⟨x + (1 / 2 + m e), ⟨by linarith, by linarith⟩, hb.symm⟩
  · rw [d, eu_dist M (m := m) e z e.s₁]
    have h2 : 2 * (5 / 2) * T.ε * T.sl * ‖eu m e z - eu m e e.s₁‖ ≤
        2 * (5 / 2) * T.ε * 8 * ‖eu m e z - eu m e e.s₁‖ := by gcongr; exact hT.sl_le
    calc _ ≤ ‖e.vec‖ * (80 * T.ε * ‖eu m e z - eu m e e.s₁‖) := by gcongr; linarith
      _ = _ := by ring
  · rw [d, eu_dist M (m := m) e z e.s₂]
    have h2 : 2 * (5 / 2) * T.ε * T.sr * ‖eu m e z - eu m e e.s₂‖ ≤
        2 * (5 / 2) * T.ε * 8 * ‖eu m e z - eu m e e.s₂‖ := by gcongr; exact hT.sr_le
    calc _ ≤ ‖e.vec‖ * (80 * T.ε * ‖eu m e z - eu m e e.s₂‖) := by gcongr; linarith
      _ = _ := by ring

/-- **The open edge is contained in the core.** -/
theorem TentPar.seg_core {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : e.s₁ + t • e.vec ∈ core T Φ m e := by
  have s1 := hT.sl_pos
  have s2 := hT.sr_pos
  have hε := T.hε
  have hw := T.w₀_pos
  obtain ⟨t1, t2⟩ := hT.tips H
  obtain ⟨e1, e2⟩ := eu_sites M (m := m) e
  obtain ⟨q, hq⟩ : ∃ q, q = Φ.symm (eu m e (e.s₁ + t • e.vec)) := ⟨_, rfl⟩
  have hq' : Φ q = eu m e (e.s₁ + t • e.vec) := by rw [hq, Homeomorph.apply_symm_apply]
  rw [eu_line M, e1] at hq'
  have a0 : Φ q 0 = -(1 / 2 + m e) + t := by rw [hq']; simp
  have a1 : q 1 = 0 := by rw [← H.snd q, hq']; simp
  have eq : q = !₂[q 0, 0] := by
    ext i
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, a1⟩
  have hm := H.mono hT.z s1 s2.le (y := 0) (by simpa using hε)
  have b1 : -(1 / T.sl) < q 0 := by
    refine hm.lt_iff_lt.1 ?_
    dsimp only
    rw [← eq, t1, e1, a0]
    change -(1 / 2 + m e) < _
    linarith
  have b2 : q 0 < 1 / T.sr := by
    refine hm.lt_iff_lt.1 ?_
    dsimp only
    rw [← eq, t2, e2, a0]
    change _ < 1 / 2 - m e
    linarith
  have hξ : 0 < T.ξ (q 0) := by
    rcases le_or_gt |q 0| ((2 * n + 1) * T.w₀) with h | h
    · have := (H.ξ_mid hT.z s1.le s2.le h).1
      linarith
    · have hnw : 0 ≤ (n : ℝ) * T.w₀ := by positivity
      rcases lt_abs.1 h with h | h
      · rw [(T.ξ_right (by linarith : T.w₀ / 4 ≤ q 0)).1, hT.z]
        have : T.sr * q 0 < T.sr * (1 / T.sr) := by gcongr
        rw [mul_one_div_cancel s2.ne'] at this
        exact mul_pos hε (by linarith)
      · rw [(T.ξ_left (by linarith : q 0 ≤ -(T.w₀ / 4))).1, hT.z]
        have : T.sl * -(1 / T.sl) < T.sl * q 0 := by gcongr
        rw [mul_neg, mul_one_div_cancel s1.ne'] at this
        exact mul_pos hε (by linarith)
  change |Φ.symm (eu m e (e.s₁ + t • e.vec)) 1| < 9 / 4 * T.ξ (Φ.symm (eu m e (e.s₁ + t • e.vec)) 0)
  rw [← hq, a1, abs_zero]
  positivity

/-- **The crease outside of the core**, on the side `ν` of a genuine edge, in an open set. Before
the first ruling the pair is the one of the first site. Between the two outermost rulings it is the
pair of each strip `(Φ₁, g₁, v₁)` which is related to `(Φ, g', v')` as in `Th.exists_crease`. After
the last ruling it is the pair of the second site. -/
theorem TentPar.outer' {ν : ℝ} (hν : ν = 1 ∨ ν = -1) {z : ℝ²} (a0 : 0 ≤ ν * eu m e z 1)
  (h3 : |Φ.symm (eu m e z) 1| < 3 * T.ε) (h4 : T.ξ (Φ.symm (eu m e z) 0) ≤ |Φ.symm (eu m e z) 1|)
  (h2 : 20 / 9 * T.ξ (Φ.symm (eu m e z) 0) ≤ |Φ.symm (eu m e z) 1|) :
    let E := nums M F V g r m s e
    let X := eu m e z
    (fA M F V g r m s K₀ e ν z ≤ 0 ∧ g' X = dd M g r e * (ν * X 1) ∧ v' X =
    !₂[0, dd M g r e ^ 2 * X 1]) ∨ (0 ≤ fA M F V g r m s K₀ e ν z ∧ fB M F V g r m s K₀ e ν z ≤ 0 ∧
    ∀ (Yk σ' ζ C₁ : ℝ) (P₁ : Six.Par) (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²) (Φ₁ : ℝ² ≃ₜ ℝ²)
    (g₁ : ℝ² → ℝ) (v₁ : ℝ² → ℝ²), 3 * T.ε ≤ Yk → Th.Strand T n Yk (dd M g r e) ν σ' (E.p 0)
    (E.p 1) E.ω (E.b 0) (E.b 1) E.c ζ C₁ Φ g' v' P₁ F₁ V₁ Φ₁ g₁ v₁ → g' X = g₁ X ∧ v' X = v₁ X) ∨
    (0 ≤ fB M F V g r m s K₀ e ν z ∧ g' X = Lift.gR (dd M g r e) (E.p 0) (E.p 1) E.c (ν * X 1)
    (X 0) (X 1) ∧ v' X = !₂[Lift.vR₁ (dd M g r e) (E.p 0) (E.p 1) E.ω (E.b 0) (ν * X 1) (X 0) (X 1),
    Lift.vR₂ (dd M g r e) (E.p 0) (E.p 1) E.ω (E.b 1) (ν * X 1) (X 0) (X 1)]) := by
  intro E X
  have v0 := (e.dir_spec M).1
  obtain ⟨q, hq⟩ : ∃ q, q = Φ.symm X := ⟨_, rfl⟩
  have hq' : Φ q = X := by rw [hq, Homeomorph.apply_symm_apply]
  have q1 : q 1 = X 1 := by rw [← hq', H.snd]
  have a0 : 0 ≤ ν * X 1 := a0
  have a1 : |X 1| = ν * X 1 := by
    rcases hν with h | h <;> rw [h] at a0 ⊢
    · rw [one_mul] at a0 ⊢; exact abs_of_nonneg a0
    · rw [neg_one_mul] at a0 ⊢; exact abs_of_nonpos (by linarith)
  change |Φ.symm X 1| < _ at h3
  change T.ξ (Φ.symm X 0) ≤ |Φ.symm X 1| at h4
  change 20 / 9 * T.ξ (Φ.symm X 0) ≤ |Φ.symm X 1| at h2
  rw [← hq] at h2 h3 h4
  have hε := T.hε
  obtain ⟨l1, l2⟩ :=
    line_eq (F := F) (V := V) (g := g) (r := r) (m := m) (s := s) (K₀ := K₀) M e ν z
  have key := H.outer' hT.z hT.sl_pos hT.sr_pos hT.u.ne' hT.T₀ h3 h4 h2
  rw [hq', q1, a1, hT.W] at key
  have eA : fA M F V g r m s K₀ e ν z = ‖e.vec‖ * (X 0 + E.b 1 / E.b 0 * X 1 -
      Lift.cc (E.b 0) E.c * dd M g r e * (ν * X 1) + Unit.W K₀ (E.b 0)) := by
    rw [l1, mm]
    ring
  have eB : fB M F V g r m s K₀ e ν z = ‖e.vec‖ * (Lift.T₀ (E.p 0) (E.b 0) E.c ^ 2 * X 0 +
      Lift.a' (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c * X 1 - Lift.cc (E.b 0) E.c * dd M g r e *
      Lift.T₀ (E.p 0) (E.b 0) E.c * (ν * X 1) - Lift.D₀ (E.b 0) E.c - Unit.W K₀ (E.b 0)) := by
    rw [l2, tB, mB, Lift.mR]
    ring
  rw [eA, eB]
  rcases key with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2⟩
  · exact .inl ⟨mul_nonpos_of_nonneg_of_nonpos v0.le b1, b2⟩
  · refine .inr (.inl ⟨mul_nonneg v0.le b1, mul_nonpos_of_nonneg_of_nonpos v0.le (by linarith),
      fun Yk σ' ζ C₁ P₁ F₁ V₁ Φ₁ g₁ v₁ hY S ↦ ?_⟩)
    obtain ⟨-, c2, c3⟩ := S.agree q b3 (by rw [q1]; exact b4) (h3.trans_le hY)
    rw [hq'] at c2 c3
    exact ⟨c2.symm, c3.symm⟩
  · exact .inr (.inr ⟨mul_nonneg v0.le (by linarith), b2⟩)

/-- **The tent outside of the core**, on the side `ν` of a genuine edge. Before the first ruling the
pair is the one of the first site. Between the two outermost rulings it is the pair of each strip
`(Φ₁, g₁, v₁)` which is related to `(Φ, g', v')` as in `Th.exists_crease`. After the last ruling it
is the pair of the second site. -/
theorem TentPar.outer (hne : (e.op M).q ≠ e.q) {h : Dart N x Y} {ν : ℝ} (hS : Side M e h ν) {z : ℝ²}
  (hz : z ∈ tri (Y.S h.q)) (h1 : z ∈ tentP T Φ m e) (h2 : z ∉ core T Φ m e) :
    let E := nums M F V g r m s e
    let X := eu m e z
    (fA M F V g r m s K₀ e ν z ≤ 0 ∧ g' X = dd M g r e * (ν * X 1) ∧ v' X =
    !₂[0, dd M g r e ^ 2 * X 1]) ∨ (0 ≤ fA M F V g r m s K₀ e ν z ∧ fB M F V g r m s K₀ e ν z ≤ 0 ∧
    ∀ (Yk σ' ζ C₁ : ℝ) (P₁ : Six.Par) (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²) (Φ₁ : ℝ² ≃ₜ ℝ²)
    (g₁ : ℝ² → ℝ) (v₁ : ℝ² → ℝ²), 3 * T.ε ≤ Yk → Th.Strand T n Yk (dd M g r e) ν σ' (E.p 0)
    (E.p 1) E.ω (E.b 0) (E.b 1) E.c ζ C₁ Φ g' v' P₁ F₁ V₁ Φ₁ g₁ v₁ → g' X = g₁ X ∧ v' X = v₁ X) ∨
    (0 ≤ fB M F V g r m s K₀ e ν z ∧ g' X = Lift.gR (dd M g r e) (E.p 0) (E.p 1) E.c (ν * X 1)
    (X 0) (X 1) ∧ v' X = !₂[Lift.vR₁ (dd M g r e) (E.p 0) (E.p 1) E.ω (E.b 0) (ν * X 1) (X 0) (X 1),
    Lift.vR₂ (dd M g r e) (E.p 0) (E.p 1) E.ω (E.b 1) (ν * X 1) (X 0) (X 1)]) := by
  have hε := T.hε
  have h1 : Φ.symm (eu m e z) ∈ T.tent (5 / 2) := h1
  have h2 : 9 / 4 * T.ξ (Φ.symm (eu m e z) 0) ≤ |Φ.symm (eu m e z) 1| := not_lt.1 h2
  obtain ⟨-, -, -, -, h3⟩ := H.tent_near hT.z hT.sl_pos hT.sr_pos (by norm_num) h1
  have h0 : 0 ≤ T.ξ (Φ.symm (eu m e z) 0) := by linarith [h1.1, abs_nonneg (Φ.symm (eu m e z) 1)]
  exact hT.outer' H (by rcases hS with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]) (side_sign M e hne hS hz)
    (by linarith) (by linarith) (by linarith)

end

end Dyadic.Dart

end Confinement
