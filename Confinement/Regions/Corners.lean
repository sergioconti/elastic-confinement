/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.MeshJunction
import Confinement.Regions.Fields
import Confinement.Regions.RulingsMesh

/-!
# The corners of the junctions

[CM], Section 7.2, "Coverage and traces". The corners `Q` in `mesh_lines` are the intersections of
the outermost rulings of adjacent strips, in the coordinates of the domain. The corners `Jt.cQ` in
`mesh_junction` are defined in the same way in the frame of the junction. Here we show that they are
the same points (`Dyadic.Dart.corner_eq`), and that the regions `junction` are the images of the
triangles `Jt.Om` (`Dyadic.Dart.mem_junction_iff`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {g : Fc R.β R.A a₀ → ℝ²}

/-- The point of the domain with coordinate `X` in the frame of the junction. -/
noncomputable def pJ (P : Dart N x Y → ℝ²) (Λ : ℝ) (h₀ : Dart N x Y) (X : ℝ²) : ℝ² :=
  h₀.z + P h₀ + Λ • X

section

variable {M : MeshOK κ K N x Y} {r : ℝ} {P : Dart N x Y → ℝ²} {m s : Dart N x Y → ℝ}
  {Λ K₀ ν Yk Rk Rc : ℝ} {h₀ e : Dart N x Y} {n : ℕ} {z : Jn.ZS}
  (St : StripPos M F V g r P m s Λ h₀ e ν (Unit.w K₀ n ((nums M F V g r m s e).b 0)) Yk n Rk z)
  (h1 : 1 / 2 ≤ z.1) (h2 : ‖z.2.1‖ = 1) (h3 : ‖z.2.2.2‖ ≤ 1 / 2)
  (hR : 2 * n + 1 + 4 * (Rc + 1) < Rk) {X : ℝ²} (hX : ‖X‖ < Rc + 1)

include St h1 h2 h3 hR hX

/-- A point of the first ruling, in the domain. -/
lemma StripPos.first (hl : ⟪(Jn.rl n 0 z).1, X⟫ = (Jn.rl n 0 z).2) :
    |eu m e (pJ P Λ h₀ X) 1| < Yk ∧ fA M F V g r m s K₀ e ν (pJ P Λ h₀ X) = 0 := by
  obtain ⟨hz, b1⟩ := Jn.lJ_one_le h1 h2 h3 X
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h4 := Jn.rl_spec (k := 0) hz hl
  rw [Jt.kn_zero, zero_sub] at h4
  have h5 : ‖(!₂[-(2 * n + 1), Jn.lJ (z, X) 1] : ℝ²)‖ < Rk := by
    refine (vec_norm_le _).trans_lt ?_
    change |-(2 * (n : ℝ) + 1)| + |Jn.lJ (z, X) 1| < Rk
    rw [abs_neg, abs_of_nonneg (by positivity)]
    linarith
  have h6 : |(!₂[-(2 * n + 1), Jn.lJ (z, X) 1] : ℝ²) 0| ≤ 2 * n + 1 := by
    change |-(2 * (n : ℝ) + 1)| ≤ _
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have h7 : |(!₂[-(2 * n + 1), Jn.lJ (z, X) 1] : ℝ²) 0 - Jn.bk n 0| ≤ 1 / 2 := by
    change |-(2 * (n : ℝ) + 1) - ((0 : ℕ) - (2 * n + 1))| ≤ _
    rw [Nat.cast_zero, zero_sub, sub_self, abs_zero]
    norm_num
  obtain ⟨p1, p2, -⟩ := St.2 _ h5 0 (by omega) h6 h7 X h4
  refine ⟨p1, ?_⟩
  have p3 := p2 rfl
  rw [(line_eq M e ν _).1, Unit.W_eq n, mm]
  refine mul_eq_zero_of_right _ ?_
  change eu m e (pJ P Λ h₀ X) 0 + _ * eu m e (pJ P Λ h₀ X) 1 = _ at p3
  linarith

/-- A point of the last ruling, in the domain. -/
lemma StripPos.last
    (hl : ⟪(Jn.rl n (2 * (2 * n + 1) + 1) z).1, X⟫ = (Jn.rl n (2 * (2 * n + 1) + 1) z).2) :
    |eu m e (pJ P Λ h₀ X) 1| < Yk ∧ fB M F V g r m s K₀ e ν (pJ P Λ h₀ X) = 0 := by
  obtain ⟨hz, b1⟩ := Jn.lJ_one_le h1 h2 h3 X
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h4 := Jn.rl_spec (k := 2 * (2 * n + 1) + 1) hz hl
  have e1 : ((2 * (2 * n + 1) : ℕ) : ℝ) - (2 * n + 1) = 2 * n + 1 := by push_cast; ring
  rw [Jt.kn_last, e1, Nat.add_sub_cancel] at h4
  have h5 : ‖(!₂[2 * n + 1, Jn.lJ (z, X) 1] : ℝ²)‖ < Rk := by
    refine (vec_norm_le _).trans_lt ?_
    change |2 * (n : ℝ) + 1| + |Jn.lJ (z, X) 1| < Rk
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h6 : |(!₂[2 * n + 1, Jn.lJ (z, X) 1] : ℝ²) 0| ≤ 2 * n + 1 := by
    change |2 * (n : ℝ) + 1| ≤ _
    rw [abs_of_nonneg (by positivity)]
  have h7 : |(!₂[2 * n + 1, Jn.lJ (z, X) 1] : ℝ²) 0 - Jn.bk n (2 * (2 * n + 1))| ≤ 1 / 2 := by
    change |2 * (n : ℝ) + 1 - ((2 * (2 * n + 1) : ℕ) - (2 * n + 1))| ≤ _
    rw [e1, sub_self, abs_zero]
    norm_num
  obtain ⟨p1, -, p2⟩ := St.2 _ h5 _ le_rfl h6 h7 X h4
  refine ⟨p1, ?_⟩
  have p3 := p2 rfl
  rw [(line_eq M e ν _).2, Unit.W_eq n, tB, mB]
  refine mul_eq_zero_of_right _ ?_
  change _ * eu m e (pJ P Λ h₀ X) 0 + _ * eu m e (pJ P Λ h₀ X) 1 - _ = _ at p3
  linarith

end

/-- The corner is determined by the two rulings. -/
lemma Lines.corner_unique {M : MeshOK κ K N x Y} {ε : ℝ} {Q t na nb : Dart N x Y → ℝ²}
    {L : Dart N x Y → ℝ} (H : Lines M ε Q t na nb L) (hε : Small κ K ε) {h h' : Dart N x Y}
    (hh : h'.nxt = h) {p : ℝ²} (h1 : la Q na h p = 0) (h2 : lb Q nb h' p = 0) : p = Q h := by
  subst hh
  obtain ⟨g0, g1⟩ := gA_le M h'
  have a1 := H.near_a h'.nxt
  have b1 := H.near_b h'
  have hε0 := H.ε_nonneg
  have hs := hε.ang
  have d0 := (h'.nxt.dir_spec M).2.1
  have d0' := (h'.dir_spec M).2.1
  have na2 : ‖na h'.nxt‖ ≤ 2 := by
    have := norm_add_le (na h'.nxt - h'.nxt.dir) h'.nxt.dir
    rw [sub_add_cancel, d0] at this
    linarith
  have nb2 : ‖nb h'‖ ≤ 2 := by
    have := norm_add_le (nb h' - h'.dir) h'.dir
    rw [sub_add_cancel, d0'] at this
    linarith
  have hD : gA κ K / 4 ≤ Jt.wd (nb h') (na h'.nxt) := by
    have h3 : gA κ K ≤ Jt.wd h'.dir h'.nxt.dir := h'.angle M
    have e : Jt.wd (nb h') (na h'.nxt) = Jt.wd h'.dir h'.nxt.dir + ⟪J (nb h' - h'.dir), na h'.nxt⟫ +
        ⟪J h'.dir, na h'.nxt - h'.nxt.dir⟫ := by
      simp only [Jt.wd, inner_two, J, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have h4 : |⟪J (nb h' - h'.dir), na h'.nxt⟫| ≤ ε * 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Confinement.norm_J]
      exact mul_le_mul b1 na2 (norm_nonneg _) hε0
    have h5 : |⟪J h'.dir, na h'.nxt - h'.nxt.dir⟫| ≤ 1 * ε := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Confinement.norm_J, d0']
      gcongr
    rw [e]
    linarith [(abs_le.1 h4).1, (abs_le.1 h5).1]
  have h6 := norm_le_of_two (E := 0) (by positivity) hD nb2 na2 (v := p - Q h'.nxt)
      (by rw [lb] at h2; rw [h2, abs_zero]) (by rw [la] at h1; rw [h1, abs_zero])
  rw [mul_zero, zero_div] at h6
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h6)

section

variable {M : MeshOK κ K N x Y} {r : ℝ} {P : Dart N x Y → ℝ²} {m s : Dart N x Y → ℝ}
  {Λ K₀ Yk Rk Rc : ℝ} {h₀ : Dart N x Y} {b : Dart N x Y → Bool}
  {n : Fin 3 → ℕ} {z : Fin 3 → Jn.ZS} (St : ∀ i, StripPos M F V g r P m s Λ h₀
  (side M h₀ (fun i ↦ b (tr3 h₀ i)) i) (bif b (tr3 h₀ i) then 1 else -1) (Unit.w K₀ (n i)
  ((nums M F V g r m s (side M h₀ (fun i ↦ b (tr3 h₀ i)) i)).b 0)) Yk (n i) Rk (z i))
  (hz : ∀ i, 1 / 2 ≤ (z i).1 ∧ ‖(z i).2.1‖ = 1 ∧ ‖(z i).2.2.2‖ ≤ 1 / 2)
  (hR : ∀ i, 2 * n i + 1 + 4 * (Rc + 1) < Rk)

include St hz hR

/-- The first ruling of the side `i`. -/
lemma ga_corner (i : Fin 3) {X : ℝ²} (hX : ‖X‖ < Rc + 1) (hl :
    ⟪(Jt.LJ n (fun i ↦ b (tr3 h₀ i)) i 0 z).1, X⟫ = (Jt.LJ n (fun i ↦ b (tr3 h₀ i)) i 0 z).2) :
    ga M F V g r m s K₀ b (tr3 h₀ i) (pJ P Λ h₀ X) = 0 := by
  obtain ⟨z1, z2, z3⟩ := hz i
  have S := St i
  unfold Jt.LJ at hl
  unfold side at S
  rw [ga]
  cases hb : b (tr3 h₀ i)
  · simp only [hb, Bool.cond_false, Nat.sub_zero] at S hl ⊢
    rw [(S.last z1 z2 z3 (hR i) hX (by simpa using hl)).2, neg_zero]
  · simp only [hb, Bool.cond_true] at S hl ⊢
    exact (S.first z1 z2 z3 (hR i) hX hl).2

/-- The last ruling of the side `i`. -/
lemma gb_corner (i : Fin 3) {X : ℝ²} (hX : ‖X‖ < Rc + 1)
    (hl : ⟪(Jt.LJ n (fun i ↦ b (tr3 h₀ i)) i (Jt.nM n i + 1) z).1, X⟫ =
    (Jt.LJ n (fun i ↦ b (tr3 h₀ i)) i (Jt.nM n i + 1) z).2) :
    gb M F V g r m s K₀ b (tr3 h₀ i) (pJ P Λ h₀ X) = 0 := by
  obtain ⟨z1, z2, z3⟩ := hz i
  have S := St i
  unfold Jt.LJ at hl
  unfold side at S
  rw [Jt.nM] at hl
  rw [gb]
  cases hb : b (tr3 h₀ i)
  · simp only [hb, Bool.cond_false, Nat.sub_self] at S hl ⊢
    rw [(S.first z1 z2 z3 (hR i) hX (by simpa using hl)).2, neg_zero]
  · simp only [hb, Bool.cond_true] at S hl ⊢
    exact (S.last z1 z2 z3 (hR i) hX hl).2

variable {ε : ℝ} {Q t : Dart N x Y → ℝ²} {L : Dart N x Y → ℝ}
  (H : Lines M ε Q t (ra M F V g r m s b) (rb M F V g r m s b) L) (hε : Small κ K ε)
  (Ha : ∀ h, la Q (ra M F V g r m s b) h = ga M F V g r m s K₀ b h)
  (Hb : ∀ h, lb Q (rb M F V g r m s b) h = gb M F V g r m s K₀ b h)
  (hC : Jt.Corners Rc (Jt.nM n) (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z)

include H hε Ha Hb hC

/-- **The corners of the junction.** -/
theorem corner_eq (i : Fin 3) :
    Q (tr3 h₀ i) = pJ P Λ h₀ (Jt.cQ (Jt.nM n) (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z i) := by
  obtain ⟨c1, c2, c3⟩ := hC i
  refine (H.corner_unique hε (h' := tr3 h₀ (i + 2)) ?_ ?_ ?_).symm
  · rw [← tr3_succ, (Jt.cyc i).1]
  · rw [Ha]
    exact ga_corner St hz hR i c1 c2
  · rw [Hb]
    exact gb_corner St hz hR (i + 2) c1 c3

/-- The sides of the junction. -/
theorem side_eq (hΛ : 0 < Λ) (i : Fin 3) :
    t (tr3 h₀ i) = Jt.ct (Jt.nM n) (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z i ∧
    L (tr3 h₀ i) = Λ * Jt.cl (Jt.nM n) (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z i := by
  have e1 := corner_eq St hz hR H hε Ha Hb hC i
  have e2 := corner_eq St hz hR H hε Ha Hb hC (i + 1)
  have e3 := H.corner (tr3 h₀ i)
  rw [← tr3_succ, e1, e2, pJ, pJ] at e3
  have l0 := H.L_pos (tr3 h₀ i)
  have hu := H.unit (tr3 h₀ i)
  obtain ⟨p, hp⟩ : ∃ p, p = Jt.cQ (Jt.nM n) (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z (i + 1) -
      Jt.cQ (Jt.nM n) (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z i := ⟨_, rfl⟩
  have e4 : Λ • p = L (tr3 h₀ i) • t (tr3 h₀ i) := by
    rw [add_assoc (h₀.z + P h₀), add_right_inj] at e3
    rw [hp, smul_sub, e3, add_sub_cancel_left]
  have e5 : L (tr3 h₀ i) = Λ * ‖p‖ := by
    have := congrArg norm e4
    rw [norm_smul, norm_smul, hu, mul_one, Real.norm_of_nonneg hΛ.le, Real.norm_of_nonneg l0.le]
      at this
    exact this.symm
  have hp0 : 0 < ‖p‖ := by
    rw [e5] at l0
    exact pos_of_mul_pos_right l0 hΛ.le
  refine ⟨?_, by rw [e5, Jt.cl, hp]⟩
  rw [Jt.ct, Jt.cl, ← hp]
  rw [e5, mul_smul] at e4
  have e6 := smul_right_injective ℝ² hΛ.ne' e4
  have e7 : ‖p‖⁻¹ • p = ‖p‖⁻¹ • ‖p‖ • t (tr3 h₀ i) := congrArg (‖p‖⁻¹ • ·) e6
  rw [e7, inv_smul_smul₀ hp0.ne']

/-- The distances to the sides. -/
theorem lh_eq (hΛ : 0 < Λ) (i : Fin 3) (X : ℝ²) :
    lh Q t (tr3 h₀ i) (pJ P Λ h₀ X) = Λ * Jt.ht (Jt.cQ (Jt.nM n) (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z)
    (Jt.ct (Jt.nM n) (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z) i X := by
  rw [lh, corner_eq St hz hR H hε Ha Hb hC i, (side_eq St hz hR H hε Ha Hb hC hΛ i).1, Jt.wd_J,
    Jt.ht, pJ, pJ, add_sub_add_left_eq_sub, ← smul_sub]
  simp only [Jt.wd, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **The junction is the closed triangle** of `mesh_junction`. -/
theorem mem_junction_iff (hΛ : 0 < Λ) {c : ℝ} {ℓ : Fin 3 → ℝ} (hT : Jt.TriG c (Jt.cQ (Jt.nM n)
    (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z) (Jt.ct (Jt.nM n) (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z) ℓ)
    (X : ℝ²) : pJ P Λ h₀ X ∈ junction Q t h₀ ↔ X ∈ closure (Jt.Om (Jt.cQ (Jt.nM n)
    (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z) (Jt.ct (Jt.nM n) (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z)) := by
  have e := fun i ↦ lh_eq St hz hR H hε Ha Hb hC hΛ i X
  have key : ∀ i, 0 ≤ lh Q t (tr3 h₀ i) (pJ P Λ h₀ X) ↔ 0 ≤ Jt.ht (Jt.cQ (Jt.nM n)
      (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z) (Jt.ct (Jt.nM n) (Jt.LJ n fun i ↦ b (tr3 h₀ i)) z) i X :=
    fun i ↦ by
    rw [e i]
    exact mul_nonneg_iff_of_pos_left hΛ
  rw [hT.closure_eq]
  change (0 ≤ lh Q t (tr3 h₀ 0) _ ∧ 0 ≤ lh Q t (tr3 h₀ 1) _ ∧ 0 ≤ lh Q t (tr3 h₀ 2) _) ↔ ∀ i, _
  rw [key, key, key, Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

end

end Dyadic.Dart

end Confinement
