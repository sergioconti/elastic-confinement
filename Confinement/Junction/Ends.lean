/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.End
import Confinement.Junction.SitePair
import Confinement.Strips.Sided

/-!
# The strips of the mesh in the junction frame

[CM], Lemma 6.4 and Lemma 7.1. The strip of an edge is given in the junction frame by the pieces
`gJ`, `wJ`, and on its two outermost rulings it agrees to first order with the pairs of the two
sites.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

lemma Edge.loc_inj {w y m : ℝ} (hw : w ≠ 0) {x x' : ℝ²}
    (h : Edge.loc w y m x = Edge.loc w y m x') : x = x' := by
  have h0 := congrArg (fun z : ℝ² ↦ z 0) h
  have h1 := congrArg (fun z : ℝ² ↦ z 1) h
  simp only [Edge.loc, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [div_left_inj₀ hw] at h0 h1
  ext i
  fin_cases i
  · exact add_right_cancel h0
  · exact sub_left_injective h1

namespace Jt

/-- A half ball is a wedge at the points of its flat side. -/
lemma wedge_half {R : ℝ} {q : ℝ²} (hq : ‖q‖ < R) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : Wedge q {y | σ * q 0 < σ * y 0 ∧ ‖y‖ < R} := by
  have hc : Continuous fun y : ℝ² ↦ σ * y 0 := by fun_prop
  have ho : IsOpen {y : ℝ² | σ * q 0 < σ * y 0 ∧ ‖y‖ < R} :=
    (isOpen_lt continuous_const hc).inter (isOpen_lt continuous_norm continuous_const)
  have hcl : q ∈ closure {y : ℝ² | σ * q 0 < σ * y 0 ∧ ‖y‖ < R} := by
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨t, ht⟩ : ∃ t, t = min (ε / 2) ((R - ‖q‖) / 2) := ⟨_, rfl⟩
    have t0 : 0 < t := by rw [ht]; exact lt_min (by linarith) (by linarith)
    have t1 : t ≤ ε / 2 := ht ▸ min_le_left _ _
    have t2 : t ≤ (R - ‖q‖) / 2 := ht ▸ min_le_right _ _
    have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have n1 : ‖(t * σ) • (e 0 : ℝ²)‖ = t := by
      have : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [norm_smul, Real.norm_eq_abs, abs_mul, this, abs_of_pos t0]
      simp [e]
    refine ⟨q + (t * σ) • e 0, ⟨?_, ?_⟩, ?_⟩
    · have : (q + (t * σ) • (e 0 : ℝ²)) 0 = q 0 + t * σ := by simp [e]
      rw [this]
      nlinarith
    · refine (norm_add_le _ _).trans_lt ?_
      rw [n1]
      linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, n1]
      linarith
  refine ⟨?_, ?_, hcl⟩
  · have h1 : Convex ℝ {y : ℝ² | σ * q 0 < σ * y 0} := by
      have := (convex_Ioi (σ * q 0)).linear_preimage ((σ • co 0 : ℝ² →L[ℝ] ℝ)).toLinearMap
      convert this using 1
      ext y
      simp
    have h2 : Convex ℝ {y : ℝ² | ‖y‖ < R} := by
      have := convex_ball (0 : ℝ²) R
      convert this using 1
      ext y
      simp
    exact h1.inter h2
  · rw [ho.interior_eq]
    exact closure_nonempty_iff.1 ⟨q, hcl⟩

end Jt

/-! ### The agreement at the outermost rulings -/

namespace Dyadic.Dart

variable {a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-- The point `X` of the junction in the coordinates of the edge. -/
noncomputable def xE (P : Dart N x Y → ℝ²) (m : Dart N x Y → ℝ) (Λ : ℝ) (h₀ e : Dart N x Y)
    (X : ℝ²) : ℝ² := ‖e.vec‖⁻¹ • fr e.dir (h₀.z + P h₀ + Λ • X - e.cut m)

variable (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g) {r : ℝ} {P : Dart N x Y → ℝ²}
  {m s : Dart N x Y → ℝ}

/-- The pair `(g', v')` of the strip of `e` is given in the junction frame by the pair `(Jg, Jv)`,
at the point `X`. -/
def InFrame (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (r : ℝ) (P : Dart N x Y → ℝ²)
    (m s : Dart N x Y → ℝ) (Λ H U : ℝ) (h₀ e : Dart N x Y) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²)
    (X : ℝ²) (Jg : ℝ) (Jv : ℝ²) : Prop := phG (gam M F V g A r m s e) e.dir (e.cut m) ‖e.vec‖
    (R.β e.s₁) g' (h₀.z + P h₀ + Λ • X) = (pr K F V g A r P s h₀ h₀).G (H * Jg) (Λ • X) ∧
    phV (gam M F V g A r m s e) e.dir (e.cut m) ‖e.vec‖ (R.β e.s₁) g' v' (h₀.z + P h₀ + Λ • X) =
    (pr K F V g A r P s h₀ h₀).V (H * Jg) (U • Jv) (Λ • X)

/-- The values of the strip outside of the teeth, at the point `y`: on the left, and on the right.
-/
def OutL (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ) (e : Dart N x Y)
    (ν : ℝ) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²) (y : ℝ²) : Prop :=
  g' y = ν * dd M g r e * y 1 ∧ v' y = !₂[0, dd M g r e ^ 2 * y 1]
def OutR (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ) (m s : Dart N x Y → ℝ)
    (e : Dart N x Y) (ν : ℝ) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²) (y : ℝ²) : Prop :=
  let E := nums M F V g r m s e
  g' y = Lift.gR (dd M g r e) (E.p 0) (E.p 1) E.c (ν * y 1) (y 0) (y 1) ∧
    v' y = !₂[Lift.vR₁ (dd M g r e) (E.p 0) (E.p 1) E.ω (E.b 0) (ν * y 1) (y 0) (y 1),
      Lift.vR₂ (dd M g r e) (E.p 0) (E.p 1) E.ω (E.b 1) (ν * y 1) (y 0) (y 1)]

include S in
/-- **One end of a strip of the mesh.** The set `U` is in the coordinates on the rulings. -/
theorem end_mesh (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
    (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) {h₀ e h h' : Dart N x Y} {ν : ℝ} (hS : Side M e h ν)
    (T : Tri h₀ h) (hD : 0 < R.β e.s₁) {Λ H U : ℝ} (hΛ : 0 < Λ) (hH : 0 < H) (hU : 0 < U)
    (hu : H ^ 2 = Λ * U) {w l y mν : ℝ} (hw : w ≠ 0) {ϑ : Jn.P} {a : ℝ} {A₀ : ℝ²} (ha : a ≠ 0)
    (hϑ : ‖ϑ‖ < 1) (HL : ∀ X, Edge.loc w y mν (xE P m Λ h₀ e X) = Jn.loc a e.dir ϑ X)
    {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {S' b c b' : ℝ} {ψ₀ : ℝ → ℝ} {Kp : Set ℝ²}
    {ρ ρ' t t' : ℝ} {Gk Go : Pc.Th × ℝ² → ℝ} {Wk Wo : Pc.Th × ℝ² → ℝ²}
    (HE : ∀ X, Edge.At ν (dd M g r e) 1 w l y mν ϑ.1 (thickening t' Kp) Go Wo (xE P m Λ h₀ e X)
    (g' (xE P m Λ h₀ e X)) (v' (xE P m Λ h₀ e X)) → InFrame M F V g A r P m s Λ H U h₀
    e g' v' X (Jn.G a 1 e.dir A₀ Go ϑ X) (Jn.V a 1 e.dir A₀ Go Wo ϑ X)) (HH : LB ψ₀)
    (Fk : Pc.IsPiece S' b c ψ₀ Kp ρ t Gk Wk) (Fo : Pc.IsPiece S' b' 0 ψ₀ Kp ρ' t' Go Wo)
    (h1 : ‖ϑ.1‖ < ρ) (h2 : ‖ϑ.1‖ < ρ') {q : ℝ²} (hq : q ∈ Kp) (s1 : Pc.Same b c ψ₀ (q 0))
    (s2 : Pc.Same b' 0 ψ₀ (q 0)) {O : Set ℝ²} (hO : Jt.Wedge q O)
    (Hy : ∀ p ∈ O, ∃ x', Edge.loc w y mν x' = Pc.pt S' b' 0 ψ₀ ϑ.1 p ∧ Edge.At ν (dd M g r e) 1
    w l y mν ϑ.1 (thickening t' Kp) Go Wo x' (g' x') (v' x') ∧ (h'.ja K F V s = e.ja K F V s ∧
    OutL M g r e ν g' v' x' ∨ h'.ja K F V s = e.nxt.ja K F V s ∧ OutR M F V g r m s e ν g' v' x'))
    {X : ℝ²} (hX : Jn.lJ ((a, e.dir, A₀, ϑ), X) = Pc.pt S' b c ψ₀ ϑ.1 q) :
    Jt.First (fun y ↦ Jn.gJ Gk ((a, e.dir, A₀, ϑ), y)) (fun y ↦ Jn.wJ Gk Wk ((a, e.dir, A₀, ϑ), y))
    (sAff K F V g r P s Λ H U h₀ h').g (sAff K F V g r P s Λ H U h₀ h').v X := by
  have b1 : |ϑ.2.1.1| < 1 :=
    (((norm_fst_le ϑ.2.1).trans (norm_fst_le ϑ.2)).trans (norm_snd_le ϑ)).trans_lt hϑ
  have hz : Jn.Reg (a, e.dir, A₀, ϑ) := ⟨ha, by
    have := (abs_lt.1 b1).1
    change 1 + ϑ.2.1.1 ≠ 0
    linarith⟩
  refine Jn.end_first HH Fk Fo hz (e.dir_spec M).2.1 (mem_ball_zero_iff.2 h1)
    (mem_ball_zero_iff.2 h2) hq s1 s2 hO (fun p hp X' hX' ↦ ?_) hX
  obtain ⟨x', i1, i2, i3⟩ := Hy p hp
  have ex : x' = xE P m Λ h₀ e X' := Edge.loc_inj hw (by rw [i1, HL, ← hX']; rfl)
  rw [ex] at i2 i3
  obtain ⟨j1, j2⟩ := HE X' i2
  exact out_pair M S hZ hA hS T hD hΛ hH hU hu j1 j2 rfl i3

end Dyadic.Dart

end Confinement
