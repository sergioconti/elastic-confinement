/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Strip

/-!
# The pieces of the strips

[CM], Lemma 6.4 and Lemma 7.1: the smooth pieces of the chain of teeth, in the junction frame, with
their rulings.
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Jn

variable (n : ℕ)

/-- The center of a piece. -/
noncomputable def bk (k : ℕ) : ℝ := k - (2 * n + 1)

lemma bk_le {k : ℕ} (hk : k ≤ 2 * (2 * n + 1)) : |bk n k| ≤ 2 * n + 1 := by
  have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : (k : ℝ) ≤ 2 * (2 * n + 1) := by exact_mod_cast hk
  rw [bk, abs_le]
  constructor <;> linarith

/-- The curvature is constant on each piece. -/
lemma same_piece {k : ℕ} (hk : k ≤ 2 * (2 * n + 1)) {v : ℝ} (hv : |v - bk n k| ≤ 1 / 2)
    (hv' : |v| ≤ 2 * n + 1) : Pc.Same (bk n k) (Jp.cc k) (chain n) v := by
  have hb := bk_le n hk
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨j, hj⟩ := id he
    have e : bk n k = 2 * (((j : ℤ) - n - 1 : ℤ) : ℝ) + 1 := by rw [bk, hj]; push_cast; ring
    rw [Jp.cc, ite_eq_left he]
    exact Pc.same_odd n (k := (j : ℤ) - n - 1) (by rw [e, sub_self, abs_zero]; norm_num)
        (by rw [← e]; exact hv) hb hv'
  · obtain ⟨j, hj⟩ := id ho
    have e : bk n k = 2 * (((j : ℤ) - n : ℤ) : ℝ) := by rw [bk, hj]; push_cast; ring
    rw [Jp.cc, ite_eq_right (Nat.not_even_iff_odd.2 ho)]
    exact Pc.same_even n (k := (j : ℤ) - n) (by omega) (by omega)
        (by rw [e, sub_self, abs_zero]; norm_num) (by rw [← e]; exact hv)

/-- The reference strip on a piece. -/
lemma ref_piece {k : ℕ} (hk : k ≤ 2 * (2 * n + 1)) (q : ℝ²) : Pc.gg (-(2 * n + 1)) (bk n k)
    (Jp.cc k) (chain n) 0 q = Jp.hh k + Jp.cc k / 2 * (q 0 - bk n k) ^ 2 ∧ Pc.vv (-(2 * n + 1))
    (bk n k) (Jp.cc k) (chain n) 0 q = !₂[k / 12 + (q 0 - bk n k) ^ 3 / 3, 0] := by
  have H := (chain_prof n).lb
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hk1 : (k : ℝ) ≤ 2 * (2 * n + 1) := by exact_mod_cast hk
  obtain ⟨h, s, r, hs, hq⟩ := Pc.ref_poly (a := -(2 * n + 1)) (b := bk n k) (c := Jp.cc k) H
  -- the values at the center of the piece
  have es : ∀ x : ℝ, ∑ j ∈ Finset.Icc (-(n : ℤ)) n, bb (x - 2 * j) = Jp.s n (x + (2 * n + 1)) :=
    fun x ↦ by
    rw [Jp.s, add_sub_cancel_right]
  obtain ⟨p1, p2⟩ := Jp.piece n hk (x := k) (by simp) hk0 hk1
  have s0 : s = 0 := by
    rw [hs, chain_slope, es, bk, sub_add_cancel, p1]
    ring
  obtain ⟨c1, c2, c3⟩ := hq !₂[bk n k, 0]
  obtain ⟨d1, d2, d3⟩ :=
    Pc.ref_same (a := -(2 * n + 1)) (b := bk n k) (c := Jp.cc k) (q := !₂[bk n k, 0]) H (by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    simp at ht)
  simp only [Matrix.cons_val_zero, sub_self] at c1 c2 d1 d2
  have h0 : h = Jp.hh k := by
    have h1 : chainΦ n (bk n k) = Jp.f n k := by rw [Jp.f, bk]
    rw [c1, chain_value, h1, p2] at d1
    simpa using d1
  have r0 : r = k / 12 := by
    have h1 : ∫ u in (-(2 * n + 1) : ℝ)..bk n k, (∫ t in (-(2 * n + 1) : ℝ)..u, chain n t) ^ 2 =
        Jp.R n k := by
      simp only [chain_slope, es]
      rw [intervalIntegral.integral_comp_add_right (f := fun u ↦ Jp.s n u ^ 2) (2 * n + 1 : ℝ),
          Jp.R, bk, neg_add_cancel, sub_add_cancel]
    rw [c2, h1, Jp.R_center n hk] at d2
    simpa using d2
  obtain ⟨e1, e2, e3⟩ := hq q
  have c0 := Jp.cc_sq k
  constructor
  · rw [Pc.gg]
    simp only [Prod.fst_zero, Prod.snd_zero, zero_div, zero_mul, add_zero]
    rw [e1, h0, s0]
    ring
  · rw [Pc.vv, Pc.v₁]
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
    rw [e2, e3, r0, s0, c0]
    ext i
    fin_cases i <;> simp
    ring

/-- The ruling between the pieces `k - 1` and `k`, in the junction frame: position and slope in the
units of the strip. -/
noncomputable def rx (k : ℕ) (θ : Pc.Th) : ℝ := Pc.pt₀ (-(2 * n + 1)) (bk n (k - 1)) (Jp.cc (k - 1))
    (chain n) θ !₂[Jt.kn (2 * (2 * n + 1)) k - (2 * n + 1), 0]
noncomputable def rz (k : ℕ) (θ : Pc.Th) : ℝ := Pc.pt₀ (-(2 * n + 1)) (bk n (k - 1)) (Jp.cc (k - 1))
    (chain n) θ !₂[Jt.kn (2 * (2 * n + 1)) k - (2 * n + 1), 1] - rx n k θ

/-- The ruling as a line. -/
noncomputable def rl (k : ℕ) (z : ZS) : ℝ² × ℝ := (z.2.1 - rz n k z.2.2.2.1 • J z.2.1,
    z.1 * (1 + z.2.2.2.2.1.1) * (rx n k z.2.2.2.1 - z.2.2.2.2.1.2.2))

variable {n}

lemma rl_spec {k : ℕ} {z : ZS} (hz : Reg z) {X : ℝ²} (h : ⟪(rl n k z).1, X⟫ = (rl n k z).2) :
    lJ (z, X) = Pc.pt (-(2 * n + 1)) (bk n (k - 1)) (Jp.cc (k - 1)) (chain n) z.2.2.2.1
    !₂[Jt.kn (2 * (2 * n + 1)) k - (2 * n + 1), lJ (z, X) 1] := by
  obtain ⟨h1, h2⟩ := hz
  have hp : z.1 * (1 + z.2.2.2.2.1.1) ≠ 0 := mul_ne_zero h1 h2
  obtain ⟨m, hm⟩ : ∃ m, m = (z.1 * (1 + z.2.2.2.2.1.1))⁻¹ := ⟨_, rfl⟩
  have e0 : lJ (z, X) 0 = m * ⟪z.2.1, X⟫ + z.2.2.2.2.1.2.2 := by simp [lJ, loc, fr, e, hm]
  have e1 : lJ (z, X) 1 = m * ⟪J z.2.1, X⟫ := by simp [lJ, loc, fr, e, hm]
  rw [rl] at h
  simp only [inner_sub_left, real_inner_smul_left] at h
  have h3 : m * (z.1 * (1 + z.2.2.2.2.1.1)) = 1 := by rw [hm]; exact inv_mul_cancel₀ hp
  have hl := (Pc.lines (a := -(2 * n + 1)) (b := bk n (k - 1)) (c := Jp.cc (k - 1)) (ψ₀ := chain n)
      z.2.2.2.1 (Jt.kn (2 * (2 * n + 1)) k - (2 * n + 1)) (lJ (z, X) 1)).1
  ext i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, by simp [Pc.pt]⟩
  have h4 := congrArg (fun y : ℝ² ↦ y 0) hl
  simp only [Pc.pt, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero] at h4
  simp only [Pc.pt, Matrix.cons_val_zero]
  rw [h4, e0, e1]
  change _ = rx n k _ + m * ⟪J z.2.1, X⟫ * rz n k _
  linear_combination m * h + (rx n k z.2.2.2.1 - z.2.2.2.2.1.2.2) * h3

lemma pt_cont {a b c : ℝ} {ψ₀ : ℝ → ℝ} (H : LB ψ₀)
    (q : ℝ²) : Continuous fun θ ↦ Pc.pt₀ a b c ψ₀ θ q := by
  have h2 : ContDiff ℝ ∞ fun θ : Pc.Th ↦ (θ, q) := contDiff_id.prodMk contDiff_const
  have h3 : ContDiff ℝ ∞ fun θ ↦ Pc.pt₀ a b c ψ₀ θ q :=
    ContDiff.comp (g := fun x : Pc.Th × ℝ² ↦ Pc.pt₀ a b c ψ₀ x.1 x.2) (f := fun θ : Pc.Th ↦ (θ, q))
      (Pc.smooth_pt₀ H) h2
  exact h3.continuous

/-- Partial differentiability in the point. -/
lemma part {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pc.Th × ℝ² → E}
    {S : Set (Pc.Th × ℝ²)} (oS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) {θ : Pc.Th} {y : ℝ²}
    (h : (θ, y) ∈ S) : DifferentiableAt ℝ (fun y ↦ f (θ, y)) y := by
  have h1 : DifferentiableAt ℝ f (θ, y) :=
    (hf.contDiffAt (oS.mem_nhds h)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y : ℝ² ↦ (θ, y)) y :=
    (hasFDerivAt_prodMk_right θ y).differentiableAt
  exact DifferentiableAt.comp (g := f) y h1 h2

lemma rl_cont (k : ℕ) : Continuous (rl n k) := by
  have H := (chain_prof n).lb
  have hc : ∀ y : ℝ, Continuous fun θ ↦ Pc.pt₀ (-(2 * n + 1)) (bk n (k - 1)) (Jp.cc (k - 1))
      (chain n) θ !₂[Jt.kn (2 * (2 * n + 1)) k - (2 * n + 1), y] := fun y ↦ pt_cont H _
  have h1 : Continuous (rx n k) := hc 0
  have h2 : Continuous (rz n k) := (hc 1).sub h1
  have cJ : Continuous fun z : ZS ↦ J z.2.1 := by
    have : (fun z : ZS ↦ J z.2.1) = fun z ↦ Jt.unL (J (e 0)) z.2.1 := funext fun y ↦ by
      rw [Jt.unL_apply]
      ext i
      fin_cases i <;> simp [un, J, e]
    rw [this]
    fun_prop
  have a1 : Continuous fun z : ZS ↦ rx n k z.2.2.2.1 := h1.comp (by fun_prop)
  have a2 : Continuous fun z : ZS ↦ rz n k z.2.2.2.1 := h2.comp (by fun_prop)
  refine Continuous.prodMk ?_ ?_
  · exact Continuous.sub (by fun_prop) (a2.smul cJ)
  · have a3 : Continuous fun z : ZS ↦ z.1 * (1 + z.2.2.2.2.1.1) := by fun_prop
    have a4 : Continuous fun z : ZS ↦ z.2.2.2.2.1.2.2 := by fun_prop
    exact a3.mul (a1.sub a4)

lemma rl_ref (k : ℕ) (a : ℝ) (τ A : ℝ²) :
    rl n k (a, τ, A, 0) = (τ, a * (Jt.kn (2 * (2 * n + 1)) k - (2 * n + 1))) := by
  have h : ∀ q, Pc.pt₀ (-(2 * n + 1)) (bk n (k - 1)) (Jp.cc (k - 1)) (chain n) 0 q = q 0 :=
    fun q ↦ by
    have := congrArg (fun y : ℝ² ↦ y 0)
        (Pc.pt_zero (a := -(2 * n + 1)) (b := bk n (k - 1)) (c := Jp.cc (k - 1)) (ψ₀ := chain n) q)
    simpa [Pc.pt] using this
  simp only [rl, rz, rx]
  ext1
  · change τ - (Pc.pt₀ _ _ _ _ 0 _ - Pc.pt₀ _ _ _ _ 0 _) • J τ = τ
    rw [h, h]
    simp
  · change a * (1 + 0) * (Pc.pt₀ _ _ _ _ 0 _ - 0) = _
    rw [h]
    simp

/-- **[CM], Lemma 6.4**, in the form needed in the junction. The pieces are those constructed in
Section 6. -/
theorem strip_fam {r Rk : ℝ} (hR : 2 * r + 2 * n + 4 ≤ Rk) {G' : ℕ → Pc.Th × ℝ² → ℝ}
    {W' : ℕ → Pc.Th × ℝ² → ℝ²} {ρ r' : ℕ → ℝ} (hP : ∀ k ≤ 2 * (2 * n + 1), Pc.IsPiece (-(2 * n + 1))
    (bk n k) (Jp.cc k) (chain n) (closedBall 0 Rk) (ρ k) (r' k) (G' k) (W' k))
    {a : ℝ} (ha : 1 / 2 ≤ a) {τ A : ℝ²} (hτ : ‖τ‖ = 1) :
    Jt.Fam n a τ A r ((a, τ, A, 0) : ZS) (fun k ↦ gJ (G' k)) (fun k ↦ wJ (G' k) (W' k)) (rl n) := by
  have H := (chain_prof n).lb
  have a0 : 0 < a := by linarith
  have hreg : Reg (a, τ, A, 0) := ⟨a0.ne', by simp⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have eloc : ∀ X, lJ ((a, τ, A, 0), X) = a⁻¹ • fr τ X := fun X ↦ by simp [lJ, loc]
  have nloc : ∀ X ∈ closedBall (0 : ℝ²) r, ‖lJ ((a, τ, A, 0), X)‖ ≤ 2 * r := fun X hX ↦ by
    rw [eloc, norm_smul, norm_fr hτ, norm_inv, Real.norm_of_nonneg a0.le]
    have h1 : a⁻¹ ≤ 2 := by rw [inv_le_comm₀ a0 (by norm_num)]; linarith
    have h2 := mem_closedBall_zero_iff.1 hX
    gcongr
  refine ⟨fun k hk ↦ ?_, fun k _ ↦ (rl_cont k).continuousAt, fun k _ ↦ rl_ref k a τ A,
    fun k hk ↦ ?_⟩
  · have F := hP k hk
    have oS : IsOpen (ball (0 : Pc.Th) (ρ k) ×ˢ thickening (r' k) (closedBall (0 : ℝ²) Rk)) :=
      isOpen_ball.prod isOpen_thickening
    obtain ⟨oU, sG, sW⟩ := smoothJ oS F.smooth_G F.smooth_V
    refine ⟨_, oU, fun X hX ↦ ⟨hreg, mem_ball_self F.hρ, self_subset_thickening F.hr _
      (mem_closedBall_zero_iff.2 ?_)⟩, sG, sW, fun z X hX d ↦ ?_, fun X hX ↦ ?_⟩
    · exact (nloc X hX).trans (by linarith)
    · obtain ⟨h1, h2, h3⟩ := hX
      exact exactJ h1 (part oS F.smooth_G ⟨h2, h3⟩) (part oS F.smooth_V ⟨h2, h3⟩)
        (F.exact _ h2 _ h3) d
    · obtain ⟨-, -, h3⟩ := hX
      obtain ⟨e1, e2⟩ := F.ref _ h3
      obtain ⟨e3, e4⟩ := ref_piece n hk (lJ ((a, τ, A, 0), X))
      simp only [e3, e4] at e1 e2
      obtain ⟨z1, z2⟩ := zero a 1 τ A (G' k) (W' k) X
      have hx : (lJ ((a, τ, A, 0), X)) 0 - bk n k = ⟪τ, X⟫ / a + (2 * n + 1) - k := by
        rw [eloc, bk]
        simp [fr]
        ring
      rw [eloc] at e1 e2 hx
      constructor
      · change G a 1 τ A (G' k) 0 X = _
        rw [z1, e1, hx]
        ring
      · change V a 1 τ A (G' k) (W' k) 0 X = _
        rw [z2, e2, hx]
        simp only [un, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero, smul_smul]
  · have F := hP k hk.le
    have F' := hP (k + 1) (by omega)
    -- small parameters and bounded points
    have e1 : ∀ᶠ z : ZS in 𝓝 (a, τ, A, 0),
        z.2.2.2.1 ∈ ball (0 : Pc.Th) (ρ k) ∧ z.2.2.2.1 ∈ ball (0 : Pc.Th) (ρ (k + 1)) := by
      have c : ContinuousAt (fun z : ZS ↦ z.2.2.2.1) (a, τ, A, 0) := by fun_prop
      exact (c.eventually (isOpen_ball.mem_nhds (mem_ball_self F.hρ))).and
        (c.eventually (isOpen_ball.mem_nhds (mem_ball_self F'.hρ)))
    have e2 := Stab.tube (z₀ := ((a, τ, A, 0) : ZS)) isOpen_reg
        (isCompact_closedBall (0 : ℝ²) r) (fun X _ ↦ hreg) (φ := fun x ↦ ‖lJ x‖)
        smooth_lJ.continuousOn.norm (c := 2 * r + 1) fun X hX ↦ (nloc X hX).trans_lt (by linarith)
    filter_upwards [e1, e2] with z ⟨h1, h1'⟩ h2 X hX hl
    obtain ⟨hz, h3⟩ := h2 X hX
    have hp := rl_spec hz hl
    rw [Nat.add_sub_cancel] at hp
    obtain ⟨k1, k2, k3, k4, k5⟩ := Jt.kn_spec (M := 2 * (2 * n + 1)) (k := k) (by omega) hk.le
    obtain ⟨k1', -, k3', k4', k5'⟩ :=
      Jt.kn_spec (M := 2 * (2 * n + 1)) (k := k + 1) (by omega) (by omega)
    push_cast at k5 k5' k1'
    obtain ⟨v, hv⟩ : ∃ v, v = Jt.kn (2 * (2 * n + 1)) (k + 1) - (2 * n + 1) := ⟨_, rfl⟩
    rw [← hv] at hp
    have v1 : |v| ≤ 2 * n + 1 := by rw [hv, abs_le]; constructor <;> linarith
    have v2 : |v - bk n k| ≤ 1 / 2 := by
      rw [hv, bk, show Jt.kn (2 * (2 * n + 1)) (k + 1) - (2 * n + 1) - (k - (2 * n + 1)) =
        Jt.kn (2 * (2 * n + 1)) (k + 1) - k by ring]; exact k2
    have v3 : |v - bk n (k + 1)| ≤ 1 / 2 := by
      rw [hv, bk]
      push_cast
      rw [show Jt.kn (2 * (2 * n + 1)) (k + 1) - (2 * n + 1) - (k + 1 - (2 * n + 1)) =
        Jt.kn (2 * (2 * n + 1)) (k + 1) - (k + 1) by ring]
      exact k1'
    have hq : (!₂[v, lJ (z, X) 1] : ℝ²) ∈ closedBall (0 : ℝ²) Rk := by
      rw [mem_closedBall_zero_iff]
      refine (vec_norm_le _).trans ?_
      have h5 := abs_coord_le (lJ (z, X)) 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    obtain ⟨c0, c1, c2, c3, c4⟩ :=
      Pc.contact H F F' h1 h1' hq (same_piece n hk.le v2 v1) (same_piece n (by omega) v3 v1)
    have m1 := F.mem _ h1 _ hq
    have m2 := F'.mem _ h1' _ hq
    rw [← c0] at m2
    rw [← hp] at c1 c2 c3 c4 m1 m2
    have o : ∀ ρ r' : ℝ, IsOpen (ball (0 : Pc.Th) ρ ×ˢ thickening r' (closedBall (0 : ℝ²) Rk)) :=
      fun ρ r' ↦ isOpen_ball.prod isOpen_thickening
    exact contactJ (part (o _ _) F.smooth_G ⟨h1, m1⟩) (part (o _ _) F.smooth_V ⟨h1, m1⟩)
      (part (o _ _) F'.smooth_G ⟨h1', m2⟩) (part (o _ _) F'.smooth_V ⟨h1', m2⟩) c1 c2 c3 c4

end Jn

end Confinement
