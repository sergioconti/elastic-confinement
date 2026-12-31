/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Cover
import Confinement.Junction.Ends
import Confinement.Strips.NearEdge
import Confinement.Strips.SidedLines

/-!
# The strips of the mesh at a junction, with uniform constants

[CM], Lemma 6.4 and Lemma 7.1. For small parameters the strip of an edge is given in the junction
frame by the pieces with small parameters, and at its ends it agrees to first order with the pairs
of the sites.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The conclusion of `SideStrip.near`, with a single constant `T`. -/
def NearT (n : ℕ) (S' b c r' : ℝ) (K : Set ℝ²) (G : Pc.Th × ℝ² → ℝ)
    (W : Pc.Th × ℝ² → ℝ²) (Y A C T : ℝ) : Prop :=
  ∀ (d ν w l α γ ζ C' : ℝ) (P : Six.Par) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (Φ : ℝ² ≃ₜ ℝ²) (g : ℝ² → ℝ)
    (v : ℝ² → ℝ²), SideStrip n Y d ν 1 w l α γ C' P F V Φ g v → |d| ≤ A → (ν = 1 ∨ ν = -1) →
    0 < w → w ≤ 1 → 0 < l → l ≤ 1 → 0 ≤ ζ → ζ ≤ T⁻¹ → ‖P‖ ≤ C * (ζ * w) → |α| ≤ ζ → |γ| ≤ 2 * ζ →
    ∀ y : ℝ, |y| ≤ Y → ‖Edge.par d ν 1 w l y α γ P‖ ≤ T * ζ ∧ (∀ x Y' : ℝ, |y + w * Y'| < Y →
    ∃ q : ℝ², q 1 = y + w * Y' ∧ (1 / 4 ≤ |x| → q 0 = w * x) ∧ Edge.rul w y P q = !₂[x, Y']) ∧
    ∀ q : ℝ², |q 1| < Y → Edge.rul w y P q ∈ K → Pc.Same b c (chain n) (Edge.rul w y P q 0) →
    Edge.At ν d 1 w l y (α - ν * γ * d) (Edge.par d ν 1 w l y α γ P) (thickening r' K)
    G W (Φ q) (g (Φ q)) (v (Φ q)) ∧ Edge.loc w y (α - ν * γ * d) (Φ q) =
    Pc.pt S' b c (chain n) (Edge.par d ν 1 w l y α γ P) (Edge.rul w y P q)

lemma nearT {n : ℕ} {S' b c ρ r' : ℝ} {K : Set ℝ²} {G : Pc.Th × ℝ² → ℝ} {W : Pc.Th × ℝ² → ℝ²}
    (H : Pc.IsPiece S' b c (chain n) K ρ r' G W) (hS : S' = -(2 * n + 1)) {Y A C : ℝ} (hY : 0 < Y)
    (hA : 0 ≤ A) (hC : 0 < C) : ∀ᶠ T : ℝ in atTop, NearT n S' b c r' K G W Y A C T := by
  obtain ⟨C₂, ζ₁, hC₂, hζ₁, h⟩ := SideStrip.near H hS hY hA hC
  filter_upwards [eventually_ge_atTop C₂, eventually_ge_atTop ζ₁⁻¹] with T h1 h2 d ν w l α γ ζ C' P
    F V Φ g v S a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 y hy
  have h3 : T⁻¹ ≤ ζ₁ := inv_le_of_inv_le₀ hζ₁ h2
  obtain ⟨e1, e2⟩ :=
    h d ν 1 w l α γ ζ C' P F V Φ g v S a1 a2 (.inl rfl) a3 a4 a5 a6 a7 (a8.trans h3) a9 b1 b2 y hy
  exact ⟨e1.trans (by gcongr), e2⟩

lemma Unit.w_le {K u q : ℝ} (hK : 1 ≤ K) (hu : 0 < u) (n : ℕ) (hq : 0 < q) (hq1 : q ≤ 1)
    (h : 6 * K * u ≤ q ^ 6) : Unit.l K u ≤ q ∧ Unit.w K n u ≤ q := by
  have hK0 : 0 < K := by linarith
  have h1 := Unit.l_le hK0 hu hq.le h
  have h0 := Unit.l_pos hK0 hu
  refine ⟨h1, ?_⟩
  have h2 : (1 : ℝ) ≤ K * (2 * n + 1) := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  rw [Unit.w]
  refine (div_le_self (by positivity) h2).trans ?_
  calc Unit.l K u ^ 4 ≤ q ^ 4 := by gcongr
    _ ≤ q := by simpa using pow_le_pow_of_le_one hq.le hq1 (show 1 ≤ 4 by norm_num)

namespace Dyadic.Dart

variable {a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-- The parameters of the strip of `e` in the junction frame of `h₀`. The size of a half tooth is
`c`, in units of the junction. -/
noncomputable def zM (K : ℝ) (n : ℕ) (c : ℝ) (h₀ e : Dart N x Y) (ϑ : Jn.P) : Jn.ZS := (‖e.vec‖ /
    ((2 * n + 1) * (K * h₀.len)) / c, e.dir, c⁻¹ • (6 * (K * h₀.len))⁻¹ • (e.s₁ - h₀.s₁), ϑ)

/-- **The strip `(g', v')` of `e` in the junction frame of `h₀`.** -/
structure StripAt (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (r : ℝ) (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ)
    (Λ H U : ℝ) (h₀ e : Dart N x Y) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²) (n : ℕ) (Rk : ℝ)
    (G' : ℕ → Pc.Th × ℝ² → ℝ) (W' : ℕ → Pc.Th × ℝ² → ℝ²) (z : Jn.ZS) : Prop where
  /-- between the rulings the strip is given by the pieces -/
  mid : ∀ k ≤ 2 * (2 * n + 1), ∀ p : ℝ², ‖p‖ < Rk → |p 0| ≤ 2 * n + 1 → |p 0 - Jn.bk n k| ≤ 1 / 2 →
    ∀ X, Jn.lJ (z, X) = Pc.pt (-(2 * n + 1)) (Jn.bk n k) (Jp.cc k) (chain n) z.2.2.2.1 p →
    InFrame M F V g A r P m s Λ H U h₀ e g' v' X (Jn.gJ (G' k) (z, X)) (Jn.wJ (G' k) (W' k) (z, X))
  /-- the first ruling -/
  left : ∀ p : ℝ², ‖p‖ < Rk → p 0 = -(2 * n + 1) → ∀ X, Jn.lJ (z, X) = Pc.pt (-(2 * n + 1))
    (Jn.bk n 0) (Jp.cc 0) (chain n) z.2.2.2.1 p → ∀ h' : Dart N x Y, h'.ja K F V s = e.ja K F V s →
    Jt.First (fun y ↦ Jn.gJ (G' 0) (z, y)) (fun y ↦ Jn.wJ (G' 0) (W' 0) (z, y))
    (sAff K F V g r P s Λ H U h₀ h').g (sAff K F V g r P s Λ H U h₀ h').v X
  /-- the last ruling -/
  right : ∀ p : ℝ², ‖p‖ < Rk → p 0 = 2 * n + 1 → ∀ X, ∀ k, k = 2 * (2 * n + 1) → Jn.lJ (z, X) =
    Pc.pt (-(2 * n + 1)) (Jn.bk n k) (Jp.cc k) (chain n) z.2.2.2.1 p → ∀ h' : Dart N x Y,
    h'.ja K F V s = e.nxt.ja K F V s → Jt.First (fun y ↦ Jn.gJ (G' k) (z, y)) (fun y ↦ Jn.wJ (G' k)
    (W' k) (z, y)) (sAff K F V g r P s Λ H U h₀ h').g (sAff K F V g r P s Λ H U h₀ h').v X

/-- **The position of the strip** in the junction frame. The points which are used at the junction
are in the domain of the strip, and the outermost rulings are straight lines in the coordinates of
the edge. The points between two consecutive rulings belong to the piece between them. -/
def StripPos (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ) (P : Dart N x Y → ℝ²) (m s : Dart N x Y → ℝ)
    (Λ : ℝ) (h₀ e : Dart N x Y) (ν w Yk : ℝ) (n : ℕ) (Rk : ℝ) (z : Jn.ZS) : Prop :=
  let E := nums M F V g r m s e
  (∀ k ≤ 2 * (2 * n + 1), ∀ X : ℝ², 2 * n + 1 + |Jn.lJ (z, X) 1| < Rk →
  (Jn.rl n k z).2 ≤ ⟪(Jn.rl n k z).1, X⟫ → ⟪(Jn.rl n (k + 1) z).1, X⟫ ≤ (Jn.rl n (k + 1) z).2 →
  ∃ p : ℝ², ‖p‖ < Rk ∧ |p 0| ≤ 2 * n + 1 ∧ |p 0 - Jn.bk n k| ≤ 1 / 2 ∧
  Jn.lJ (z, X) = Pc.pt (-(2 * n + 1)) (Jn.bk n k) (Jp.cc k) (chain n) z.2.2.2.1 p) ∧
  ∀ p : ℝ², ‖p‖ < Rk → ∀ k ≤ 2 * (2 * n + 1), |p 0| ≤ 2 * n + 1 → |p 0 - Jn.bk n k| ≤ 1 / 2 →
  ∀ X, Jn.lJ (z, X) = Pc.pt (-(2 * n + 1)) (Jn.bk n k) (Jp.cc k) (chain n) z.2.2.2.1 p →
  |xE P m Λ h₀ e X 1| < Yk ∧ (p 0 = -(2 * n + 1) → xE P m Λ h₀ e X 0 + (E.b 1 / E.b 0 - ν *
  Lift.cc (E.b 0) E.c * dd M g r e) * xE P m Λ h₀ e X 1 = -((2 * n + 1) * w)) ∧ (p 0 = 2 * n + 1 →
  Lift.T₀ (E.p 0) (E.b 0) E.c ^ 2 * xE P m Λ h₀ e X 0 + Lift.mR (dd M g r e) (E.p 0) (E.p 1) E.ω
  (E.b 0) (E.b 1) E.c ν * xE P m Λ h₀ e X 1 - Lift.D₀ (E.b 0) E.c = (2 * n + 1) * w)

/-- The conclusion of `NearT` for the strip `(Φ', g', v')`, with the parameters `θ`. -/
def NearP (d ν w l y μ : ℝ) (n : ℕ) (b c r' : ℝ) (K : Set ℝ²)
    (G : Pc.Th × ℝ² → ℝ) (W : Pc.Th × ℝ² → ℝ²) (Yk : ℝ) (θ : Pc.Th) (P : Six.Par)
    (Φ' : ℝ² ≃ₜ ℝ²) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²) : Prop :=
  ∀ q : ℝ², |q 1| < Yk → Edge.rul w y P q ∈ K → Pc.Same b c (chain n) (Edge.rul w y P q 0) →
    Edge.At ν d 1 w l y μ θ (thickening r' K) G W (Φ' q) (g' (Φ' q)) (v' (Φ' q)) ∧
    Edge.loc w y μ (Φ' q) = Pc.pt (-(2 * n + 1)) b c (chain n) θ (Edge.rul w y P q)

/-- The strip in the junction frame, with all assumptions on the parameters. -/
theorem strip_at (M : MeshOK κ K N x Y) (S : ScalarOK B a₀ F R Y G g) {r : ℝ} {P : Dart N x Y → ℝ²}
    {m s : Dart N x Y → ℝ} (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
    (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) {h₀ e h : Dart N x Y} {ν : ℝ} (hS : Side M e h ν)
    (hTri : Tri h₀ h) (hD : 0 < R.β e.s₁) {Λ H U : ℝ} (hΛ : 0 < Λ) (hH : 0 < H) (hU : 0 < U)
    (hu : H ^ 2 = Λ * U) {n : ℕ} {Rk Yk Cs ζ : ℝ} {ρ r' : ℕ → ℝ} {G' : ℕ → Pc.Th × ℝ² → ℝ}
    {W' : ℕ → Pc.Th × ℝ² → ℝ²} (hP : ∀ k ≤ 2 * (2 * n + 1), Pc.IsPiece (-(2 * n + 1))
    (Jn.bk n k) (Jp.cc k) (chain n) (closedBall 0 Rk) (ρ k) (r' k) (G' k) (W' k))
    {ρl rl ρr rr : ℝ} {Gl Gr : Pc.Th × ℝ² → ℝ} {Wl Wr : Pc.Th × ℝ² → ℝ²}
    (Hl : Pc.IsPiece (-(2 * n + 1)) (-(2 * n + 1)) 0 (chain n) (closedBall 0 Rk) ρl rl Gl Wl)
    (Hr : Pc.IsPiece (-(2 * n + 1)) (2 * n + 1) 0 (chain n) (closedBall 0 Rk) ρr rr Gr Wr)
    {P' : Six.Par} {F' : ℝ² → ℝ} {V' : ℝ² → ℝ²} {Φ' : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ}
    {v' : ℝ² → ℝ²} {w l y μ : ℝ} (w0 : 0 < w) (St : let E := nums M F V g r m s e
      Sided n Yk (dd M g r e) ν w l (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c ζ Cs P' F' V' Φ' g' v')
      (u0 : (nums M F V g r m s e).b 0 ≠ 0) (hT₀ : Lift.T₀ ((nums M F V g r m s e).p 0)
      ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c ≠ 0) {ϑ : Jn.P} {a : ℝ} {A₀ : ℝ²}
      (ha : a ≠ 0) (hϑ : ‖ϑ‖ < 1) (t1 : ∀ k ≤ 2 * (2 * n + 1), ‖ϑ.1‖ < ρ k) (t2 : ‖ϑ.1‖ < ρl)
      (t3 : ‖ϑ.1‖ < ρr) (HL : ∀ X, Edge.loc w y μ (xE P m Λ h₀ e X) = Jn.loc a e.dir ϑ X)
      (HE : ∀ (N' : Set ℝ²) (Gp : Pc.Th × ℝ² → ℝ) (Wp : Pc.Th × ℝ² → ℝ²) (X : ℝ²),
      Edge.At ν (dd M g r e) 1 w l y μ ϑ.1 N' Gp Wp (xE P m Λ h₀ e X) (g' (xE P m Λ h₀ e X))
      (v' (xE P m Λ h₀ e X)) → InFrame M F V g A r P m s Λ H U h₀ e g' v' X
      (Jn.G a 1 e.dir A₀ Gp ϑ X) (Jn.V a 1 e.dir A₀ Gp Wp ϑ X)) (pts : ∀ p : ℝ², ‖p‖ < Rk →
      ∃ q : ℝ², |q 1| < Yk ∧ (1 / 4 ≤ |p 0| → q 0 = w * p 0) ∧ Edge.rul w y P' q = p)
      (Nk : ∀ k ≤ 2 * (2 * n + 1), NearP (dd M g r e) ν w l y μ n (Jn.bk n k)
      (Jp.cc k) (r' k) (closedBall 0 Rk) (G' k) (W' k) Yk ϑ.1 P' Φ' g' v') (Nl :
      NearP (dd M g r e) ν w l y μ n (-(2 * n + 1)) 0 rl (closedBall 0 Rk) Gl Wl Yk ϑ.1 P' Φ' g' v')
      (Nr : NearP (dd M g r e) ν w l y μ n (2 * n + 1) 0 rr (closedBall 0 Rk) Gr Wr Yk ϑ.1 P' Φ' g'
      v') : StripAt M F V g A r P m s Λ H U h₀ e g' v' n Rk G' W' (a, e.dir, A₀, ϑ) := by
  have LB' := (chain_prof n).lb
  have w0' := w0.ne'
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨?_, ?_, ?_⟩
  · intro k hk p hp h1 h2 X hX
    obtain ⟨q, q1, -, q3⟩ := pts p hp
    obtain ⟨h4, h5⟩ := Nk k hk q q1 (by rw [q3]; exact mem_closedBall_zero_iff.2 hp.le)
        (by rw [q3]; exact Jn.same_piece n hk h2 h1)
    have h6 : Φ' q = xE P m Λ h₀ e X := by
      refine Edge.loc_inj (w := w) (y := y) (m := μ) w0' ?_
      rw [h5, q3, HL]
      exact hX.symm
    rw [h6] at h4
    exact HE _ _ _ X h4
  · intro p hp h1 X hX h' hh'
    refine end_mesh M S hZ hA hS hTri hD hΛ hH hU hu w0' ha hϑ HL (HE _ Gl Wl) LB'
      (hP 0 (Nat.zero_le _)) Hl (t1 0 (Nat.zero_le _)) t2 (mem_closedBall_zero_iff.2 hp.le)
      (Jn.same_piece n (Nat.zero_le _) (by rw [h1, Jn.bk]; norm_num)
      (by rw [h1, abs_neg, abs_of_nonneg (by positivity)]))
      (Pc.same_out n (.inr ⟨le_rfl, h1.le⟩)) (Jt.wedge_half hp (.inr rfl)) (fun p' ⟨a1, a2⟩ ↦ ?_) hX
    have a3 : p' 0 < -(2 * n + 1) := by rw [← h1]; linarith
    obtain ⟨q, q1, q2, q3⟩ := pts p' a2
    obtain ⟨h4, h5⟩ := Nl q q1 (by rw [q3]; exact mem_closedBall_zero_iff.2 a2.le)
        (by rw [q3]; exact Pc.same_out n (.inr ⟨le_rfl, a3.le⟩))
    refine ⟨Φ' q, by rw [h5, q3], h4, .inl ⟨hh', St.out_left q1 ?_⟩⟩
    rw [q2 (by rw [abs_of_neg (by linarith)]; linarith)]
    nlinarith
  · intro p hp h1 X k hk hX h' hh'
    have ek : Jn.bk n k = 2 * n + 1 := by rw [Jn.bk, hk]; push_cast; ring
    refine end_mesh M S hZ hA hS hTri hD hΛ hH hU hu w0' ha hϑ HL (HE _ Gr Wr) LB' (hP k hk.le) Hr
      (t1 k hk.le) t3 (mem_closedBall_zero_iff.2 hp.le)
      (Jn.same_piece n hk.le (by rw [h1, ek]; norm_num) (by rw [h1, abs_of_nonneg (by positivity)]))
      (Pc.same_out n (.inl ⟨le_rfl, h1.ge⟩)) (Jt.wedge_half hp (.inl rfl)) (fun p' ⟨a1, a2⟩ ↦ ?_) hX
    have a3 : 2 * n + 1 < p' 0 := by rw [← h1]; linarith
    obtain ⟨q, q1, q2, q3⟩ := pts p' a2
    obtain ⟨h4, h5⟩ := Nr q q1 (by rw [q3]; exact mem_closedBall_zero_iff.2 a2.le)
        (by rw [q3]; exact Pc.same_out n (.inl ⟨le_rfl, a3.le⟩))
    refine ⟨Φ' q, by rw [h5, q3], h4, .inr ⟨hh', St.out_right u0 hT₀ q1 ?_⟩⟩
    rw [q2 (by rw [abs_of_pos (by linarith)]; linarith)]
    nlinarith

/-- The position of the strip in the junction frame. -/
theorem strip_pos {M : MeshOK κ K N x Y} {r : ℝ} {P : Dart N x Y → ℝ²} {m s : Dart N x Y → ℝ}
    {h₀ e : Dart N x Y} {ν Λ : ℝ} {n : ℕ} {Rk Yk Cs ζ : ℝ} {ρ r' : ℕ → ℝ} {G' : ℕ → Pc.Th × ℝ² → ℝ}
    {W' : ℕ → Pc.Th × ℝ² → ℝ²} (hP : ∀ k ≤ 2 * (2 * n + 1), Pc.IsPiece (-(2 * n + 1))
    (Jn.bk n k) (Jp.cc k) (chain n) (closedBall 0 Rk) (ρ k) (r' k) (G' k) (W' k))
    {P' : Six.Par} {F' : ℝ² → ℝ} {V' : ℝ² → ℝ²} {Φ' : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²}
    {w l y μ : ℝ} (w0 : 0 < w) (St : let E := nums M F V g r m s e
      Sided n Yk (dd M g r e) ν w l (E.p 0) (E.p 1) E.ω (E.b 0) (E.b 1) E.c ζ Cs P' F' V' Φ' g' v')
      (u0 : (nums M F V g r m s e).b 0 ≠ 0) (hT₀ : Lift.T₀ ((nums M F V g r m s e).p 0)
      ((nums M F V g r m s e).b 0) (nums M F V g r m s e).c ≠ 0) {ϑ : Jn.P} {a : ℝ}
      {A₀ : ℝ²} (ha₀ : 0 < a) (hϑ : ‖ϑ‖ < 1) (t1 : ∀ k ≤ 2 * (2 * n + 1), ‖ϑ.1‖ < ρ k)
      (HL : ∀ X, Edge.loc w y μ (xE P m Λ h₀ e X) = Jn.loc a e.dir ϑ X) (pts : ∀ p : ℝ², ‖p‖ < Rk →
      ∃ q : ℝ², |q 1| < Yk ∧ (1 / 4 ≤ |p 0| → q 0 = w * p 0) ∧ Edge.rul w y P' q = p)
      (Nk : ∀ k ≤ 2 * (2 * n + 1), NearP (dd M g r e) ν w l y μ n (Jn.bk n k)
      (Jp.cc k) (r' k) (closedBall 0 Rk) (G' k) (W' k) Yk ϑ.1 P' Φ' g' v') :
      StripPos M F V g r P m s Λ h₀ e ν w Yk n Rk (a, e.dir, A₀, ϑ) := by
  have LB' := (chain_prof n).lb
  have w0' := w0.ne'
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have b1 : |ϑ.2.1.1| < 1 :=
    (((norm_fst_le ϑ.2.1).trans (norm_fst_le ϑ.2)).trans (norm_snd_le ϑ)).trans_lt hϑ
  have b3 : 0 < a * (1 + ϑ.2.1.1) := mul_pos ha₀ (by linarith [(abs_lt.1 b1).1])
  refine ⟨fun k hk X hX h1 h2 ↦ Jn.exists_piece_point (z := (a, e.dir, A₀, ϑ)) LB' hP b3 t1 hk hX h1
      h2, fun p hp k hk h1 h2 X hX ↦ ?_⟩
  obtain ⟨q, q1, q2, q3⟩ := pts p hp
  obtain ⟨-, h5⟩ := Nk k hk q q1 (by rw [q3]; exact mem_closedBall_zero_iff.2 hp.le)
      (by rw [q3]; exact Jn.same_piece n hk h2 h1)
  have h6 : Φ' q = xE P m Λ h₀ e X := by
    refine Edge.loc_inj (w := w) (y := y) (m := μ) w0' ?_
    rw [h5, q3, HL]
    exact hX.symm
  rw [← h6]
  refine ⟨by rw [St.side.map q]; simpa [Chg.map, Confinement.e] using q1, fun h7 ↦ ?_, fun h7 ↦ ?_⟩
  · have h8 : q 0 = -((2 * n + 1) * w) := by
      rw [q2 (by rw [h7, abs_neg, abs_of_nonneg (by positivity)]; linarith), h7]
      ring
    rw [St.left_line q1 h8.le, h8]
  · have h8 : q 0 = (2 * n + 1) * w := by
      rw [q2 (by rw [h7, abs_of_nonneg (by positivity)]; linarith), h7]
      ring
    rw [St.right_line u0 hT₀ q1 h8.ge, h8]

/-- The change of the unit of length in the junction. -/
theorem frame_unit {M : MeshOK κ K N x Y} {r : ℝ} {P : Dart N x Y → ℝ²} {m s : Dart N x Y → ℝ}
    {Λ H U : ℝ} {h₀ e : Dart N x Y} {ν w l y μ a c : ℝ} {ϑ : Jn.P} {A₀ : ℝ²} {g' : ℝ² → ℝ}
    {v' : ℝ² → ℝ²} (hc : 0 < c) (HL : ∀ X, Edge.loc w y μ (xE P m Λ h₀ e X) = Jn.loc a e.dir ϑ X)
    (HE : ∀ (N' : Set ℝ²) (Gp : Pc.Th × ℝ² → ℝ) (Wp : Pc.Th × ℝ² → ℝ²) (X : ℝ²),
    Edge.At ν (dd M g r e) 1 w l y μ ϑ.1 N' Gp Wp (xE P m Λ h₀ e X)
    (g' (xE P m Λ h₀ e X)) (v' (xE P m Λ h₀ e X)) → InFrame M F V g A r P m s Λ
    H U h₀ e g' v' X (Jn.G a 1 e.dir A₀ Gp ϑ X) (Jn.V a 1 e.dir A₀ Gp Wp ϑ X)) :
    (∀ X, Edge.loc w y μ (xE P m (Λ * c) h₀ e X) = Jn.loc (a / c) e.dir (Jn.sc c ϑ) X) ∧
    ∀ (N' : Set ℝ²) (Gp : Pc.Th × ℝ² → ℝ) (Wp : Pc.Th × ℝ² → ℝ²) (X : ℝ²),
    Edge.At ν (dd M g r e) 1 w l y μ (Jn.sc c ϑ).1 N' Gp Wp (xE P m (Λ * c) h₀ e X)
    (g' (xE P m (Λ * c) h₀ e X)) (v' (xE P m (Λ * c) h₀ e X)) → InFrame M F V g A r P m s
    (Λ * c) (H * c) (U * c) h₀ e g' v' X (Jn.G (a / c) 1 e.dir (c⁻¹ • A₀) Gp (Jn.sc c ϑ) X)
    (Jn.V (a / c) 1 e.dir (c⁻¹ • A₀) Gp Wp (Jn.sc c ϑ) X) := by
  have ex : ∀ X, xE P m (Λ * c) h₀ e X = xE P m Λ h₀ e (c • X) := fun X ↦ by rw [xE, xE, mul_smul]
  refine ⟨fun X ↦ ?_, fun N' Gp Wp X hX ↦ ?_⟩
  · rw [ex, HL, (Jn.sc_eq hc a 1 e.dir 0 (fun _ ↦ 0) (fun _ ↦ 0) ϑ X).1]
  · rw [ex] at hX
    obtain ⟨h2, h3⟩ := HE N' Gp Wp (c • X) hX
    obtain ⟨-, h4, h5⟩ := Jn.sc_eq hc a 1 e.dir A₀ Gp Wp ϑ X
    rw [h4] at h2 h3
    rw [h5] at h3
    refine ⟨?_, ?_⟩
    · rw [mul_smul, h2, mul_assoc]
    · rw [mul_smul, h3, mul_assoc, mul_smul]

/-- The sizes of the strip. -/
lemma sizes_small {K₀ τ b T qk η : ℝ} (n : ℕ) (K1 : 1 ≤ K₀) (hτ : 0 < τ) (u0 : 0 < b)
    (n1 : |b - τ| ≤ η * τ) (hη : η ≤ 1 / 4) (qk0 : 0 < qk) (qk1 : qk ≤ 1)
    (T0 : 0 < T) (e8 : 2 / qk ^ 6 ≤ T) (hK₀ : T * (6 * K₀ * τ) ≤ 1) :
    0 < Unit.l K₀ b ∧ Unit.l K₀ b ≤ qk ∧ 0 < Unit.w K₀ n b ∧ Unit.w K₀ n b ≤ qk := by
  have b0 : b ≤ 2 * τ := by
    have h1 := (abs_le.1 n1).2
    have h2 : η * τ ≤ 1 / 4 * τ := by gcongr
    linarith
  have hsix : 6 * K₀ * b ≤ qk ^ 6 := by
    have h1 := (div_le_iff₀ (by positivity)).1 e8
    have h3 : 6 * K₀ * b ≤ 2 * (6 * K₀ * τ) := by
      have := mul_le_mul_of_nonneg_left b0 (by positivity : 0 ≤ 6 * K₀)
      linarith
    have h4 : T * (6 * K₀ * τ) ≤ T * (qk ^ 6 / 2) := by linarith
    have h5 := le_of_mul_le_mul_left h4 T0
    linarith
  obtain ⟨l1, w1⟩ := Unit.w_le K1 u0 n qk0 qk1 hsix
  obtain ⟨-, w0, -⟩ := Unit.spec (by linarith : 0 < K₀) u0 n
  exact ⟨Unit.l_pos (by linarith) u0, l1, w0, w1⟩

/-- The numbers of the edge satisfy the conditions for the strip, with `ζ = 2 η`. -/
lemma nums_strand {b b₁ p c τ η ζ r : ℝ} (hr : τ = 1 - r ^ 2) (hτ : 0 < τ) (h0 : 0 < η)
    (hη : η ≤ 1 / 4) (hζ : ζ = 2 * η) (n7 : τ / 2 < b) (n2 : |b₁| ≤ η * τ) (n3 : |p| ≤ η * τ)
    (n5 : |c| ≤ η * τ) : 0 < ζ ∧ |b₁ / b| ≤ ζ ∧ |Lift.cc b c| ≤ 2 * ζ ∧ Lift.T₀ p b c ≠ 0 := by
  have u0 : 0 < b := by linarith
  have hb : η * τ ≤ ζ * b := by rw [hζ]; nlinarith
  obtain ⟨α1, γ1⟩ := coef_small u0 (n2.trans hb) (n5.trans hb)
  refine ⟨by linarith, α1, γ1, ?_⟩
  have hτ1 : τ ≤ 1 := by rw [hr]; linarith [sq_nonneg r]
  have h1 : |p| ≤ 1 := n3.trans (by nlinarith)
  have h2 : |Lift.cc b c * p| ≤ 1 * 1 := by
    rw [abs_mul]
    exact mul_le_mul (γ1.trans (by linarith)) h1 (abs_nonneg _) zero_le_one
  have h3 := (abs_le.1 h2).2
  rw [Lift.T₀]
  linarith

lemma lt_of_big {Q T ρ ε x : ℝ} (h : x ≤ Q * ε) (h1 : Q < T * ρ) (h2 : T * ε ≤ 1) (hε : 0 < ε)
    (hT : 0 < T) (hQ : 0 < Q) : x < ρ := by
  have h3 : 0 < ρ := pos_of_mul_pos_right (hQ.trans h1) hT.le
  calc x ≤ Q * ε := h
    _ < T * ρ * ε := by gcongr
    _ = T * ε * ρ := by ring
    _ ≤ 1 * ρ := by gcongr
    _ = ρ := one_mul ρ

lemma abs_lt_of_big {y w p qk Rk C' Yk : ℝ} (hy : |y| ≤ C') (hw : 0 < w) (hwq : w ≤ qk)
    (hq : qk * Rk < 1) (hp : |p| < Rk) (hY : C' + 1 ≤ Yk) : |y + w * p| < Yk := by
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_pos hw]
  have h1 : w * |p| ≤ qk * Rk := mul_le_mul hwq hp.le (abs_nonneg _) (hw.le.trans hwq)
  linarith

/-- The statement of Lemma 6.4 for the strips of the mesh, with a constant `T`. -/
def StripT (κ K B C : ℝ) (n : ℕ) (Yk Cs Rk S₁ : ℝ)
    (G' : ℕ → Pc.Th × ℝ² → ℝ) (W' : ℕ → Pc.Th × ℝ² → ℝ²) (T : ℝ) : Prop :=
  ∀ (δ Cδ a₀ K₀ r Λ H U : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) (N : ℕ) (x : Key × ℕ → ℝ)
    (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (M : MeshOK κ K N x Y) (P : Dart N x Y → ℝ²)
    (m s : Dart N x Y → ℝ), Good δ Cδ a₀ F V R → ScalarOK B a₀ F R Y G g → (∀ q, ∀ z ∈ tri (Y.S q),
    Z z = V (Y.S q 0) + A q (z - Y.S q 0)) → (∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) → 0 ≤ r → r < 1 →
    Junctions M F V G g r (C * (δ + a₀)) P m s → T * (δ + a₀) ≤ 1 → T * (6 * K₀ * (1 - r ^ 2)) ≤ 1 →
    ∀ h₀ e h : Dart N x Y, ∀ ν : ℝ, Side M e h ν → Tri h₀ h → JUnits K₀ (1 - r ^ 2) (R.β h₀.s₁)
    (K * h₀.len) Λ H U → ∀ c : ℝ, 0 < c → max 1 c⁻¹ ≤ S₁ → let E := nums M F V g r m s e
    ∀ (P' : Six.Par) (F' : ℝ² → ℝ) (V' : ℝ² → ℝ²) (Φ' : ℝ² ≃ₜ ℝ²) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²),
    Sided n Yk (dd M g r e) ν (Unit.w K₀ n (E.b 0)) (Unit.l K₀ (E.b 0)) (E.p 0) (E.p 1)
    E.ω (E.b 0) (E.b 1) E.c (2 * (c₅ κ K B C * (δ + a₀))) Cs P' F' V' Φ' g' v' →
    ∃ ϑ : Jn.P, ‖ϑ‖ ≤ T * (δ + a₀) ∧
    StripAt M F V g A r P m s (Λ * c) (H * c) (U * c) h₀ e g' v' n Rk G' W' (zM K n c h₀ e ϑ) ∧
    StripPos M F V g r P m s (Λ * c) h₀ e ν (Unit.w K₀ n (E.b 0)) Yk n Rk (zM K n c h₀ e ϑ)

/-- The conclusion of `junction_frame`, with the constants `C'` and `η`. -/
def FrameT (κ K B C : ℝ) (n : ℕ) (C' η : ℝ) : Prop :=
  ∀ (δ Cδ a₀ K₀ r Λ H U : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) (N : ℕ) (x : Key × ℕ → ℝ)
    (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (M : MeshOK κ K N x Y) (P : Dart N x Y → ℝ²)
    (m s : Dart N x Y → ℝ), Good δ Cδ a₀ F V R → ScalarOK B a₀ F R Y G g → (∀ q,
    ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) → (∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) →
    0 ≤ r → r < 1 → Junctions M F V G g r (C * (δ + a₀)) P m s → δ + a₀ ≤ η → ∀ h₀ e h : Dart N x Y,
    ∀ ν : ℝ, Side M e h ν → Tri h₀ h → JUnits K₀ (1 - r ^ 2) (R.β h₀.s₁) (K * h₀.len) Λ H U →
    let E := nums M F V g r m s e
    let y := ctr P m e h 1
    0 < E.b 0 ∧ |y| ≤ C' ∧ ∀ θ : Pc.Th,
    ∃ ϑ : Jn.P, ϑ.1 = θ ∧ ‖ϑ‖ ≤ max (C' * (δ + a₀)) ‖θ‖ ∧ (∀ X : ℝ², Edge.loc (Unit.w K₀ n (E.b 0))
    y (mm M F V g r m s e ν) (‖e.vec‖⁻¹ • fr e.dir (h₀.z + P h₀ + Λ • X - e.cut m)) =
    Jn.loc (‖e.vec‖ / ((2 * n + 1) * (K * h₀.len))) e.dir ϑ X) ∧
    ∀ (N' : Set ℝ²) (G' : Pc.Th × ℝ² → ℝ) (W : Pc.Th × ℝ² → ℝ²) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²)
    (σ : ℝ) (X : ℝ²), Edge.At ν (dd M g r e) σ (Unit.w K₀ n (E.b 0)) (Unit.l K₀ (E.b 0)) y
    (mm M F V g r m s e ν) θ N' G' W (‖e.vec‖⁻¹ • fr e.dir (h₀.z + P h₀ + Λ • X - e.cut m))
    (g' (‖e.vec‖⁻¹ • fr e.dir (h₀.z + P h₀ + Λ • X - e.cut m)))
    (v' (‖e.vec‖⁻¹ • fr e.dir (h₀.z + P h₀ + Λ • X - e.cut m))) →
        let a := ‖e.vec‖ / ((2 * n + 1) * (K * h₀.len))
        let q := (6 * (K * h₀.len))⁻¹ • (e.s₁ - h₀.s₁)
        Jn.loc a e.dir ϑ X ∈ N' ∧ phG (gam M F V g A r m s e) e.dir (e.cut m) ‖e.vec‖ (R.β e.s₁) g'
        (h₀.z + P h₀ + Λ • X) = (pr K F V g A r P s h₀ h₀).G (H * Jn.G a σ e.dir q G' ϑ X) (Λ • X) ∧
        phV (gam M F V g A r m s e) e.dir (e.cut m) ‖e.vec‖ (R.β e.s₁) g' v' (h₀.z + P h₀ + Λ • X) =
        (pr K F V g A r P s h₀ h₀).V (H * Jn.G a σ e.dir q G' ϑ X) (U • Jn.V a σ e.dir q G' W ϑ X)
        (Λ • X)

/-- The conditions on the constant `T`. -/
structure BigT (c5 c1 η Q Q₁ qk : ℝ) (T : ℝ) : Prop where
  pos : 0 < T
  e4 : η⁻¹ ≤ T
  e5 : 4 * c5 ≤ T
  e5' : 4 * c1 ≤ T
  e6 : Q ≤ T
  e7 : Q₁ < T
  e8 : 2 / qk ^ 6 ≤ T

theorem stripT_of {κ K B C C' η : ℝ} {n : ℕ} (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hC : 0 < C) (hC' : 0 < C') (hη : 0 < η) (HF : FrameT κ K B C n C' η) {Yk Cs Rk S₁ : ℝ}
    (hYk : C' + 1 ≤ Yk) (hRk : 0 < Rk) (hS₁ : 1 ≤ S₁) {ρ r' : ℕ → ℝ} {G' : ℕ → Pc.Th × ℝ² → ℝ}
    {W' : ℕ → Pc.Th × ℝ² → ℝ²} (hP : ∀ k ≤ 2 * (2 * n + 1), Pc.IsPiece (-(2 * n + 1))
    (Jn.bk n k) (Jp.cc k) (chain n) (closedBall 0 Rk) (ρ k) (r' k) (G' k) (W' k))
    {ρl rl ρr rr : ℝ} {Gl Gr : Pc.Th × ℝ² → ℝ} {Wl Wr : Pc.Th × ℝ² → ℝ²}
    (Hl : Pc.IsPiece (-(2 * n + 1)) (-(2 * n + 1)) 0 (chain n) (closedBall 0 Rk) ρl rl Gl Wl)
    (Hr : Pc.IsPiece (-(2 * n + 1)) (2 * n + 1) 0 (chain n) (closedBall 0 Rk) ρr rr Gr Wr)
    {T₁ : ℝ} (hT₁ : 0 < T₁) (Nk : ∀ k ≤ 2 * (2 * n + 1), NearT n (-(2 * n + 1))
    (Jn.bk n k) (Jp.cc k) (r' k) (closedBall 0 Rk) (G' k) (W' k) Yk (5 * B) Cs T₁)
    (Nl : NearT n (-(2 * n + 1)) (-(2 * n + 1)) 0 rl (closedBall 0 Rk) Gl Wl Yk (5 * B) Cs T₁)
    (Nr : NearT n (-(2 * n + 1)) (2 * n + 1) 0 rr (closedBall 0 Rk) Gr Wr Yk (5 * B) Cs T₁)
    {T c5 Q Q₁ qk : ℝ} (hc5 : c5 = c₅ κ K B C)
    (hQ' : Q = T₁ * (2 * c5)) (hQ₁ : Q₁ = S₁ * (C' + Q)) (hqk : qk = 1 / (Rk + 1))
    (e1 : ∀ k ≤ 2 * (2 * n + 1), Q < T * ρ k) (e2 : Q < T * ρl) (e3 : Q < T * ρr)
    (hT : BigT c5 (c₁ κ K B C) η Q Q₁ qk T) : StripT κ K B C n Yk Cs Rk S₁ G' W' T := by
  obtain ⟨T0, e4, e5, e5', e6, e7, e8⟩ := hT
  have c50 : 0 < c5 := hc5 ▸ (const_pos hκ hK hB hC).2.2.2.2
  have Q0 : 0 < Q := by rw [hQ']; positivity
  have qk0 : 0 < qk := by rw [hqk]; positivity
  have qk1 : qk ≤ 1 := by rw [hqk, div_le_one (by positivity)]; linarith
  have qk2 : qk * Rk < 1 := by rw [hqk, div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  intro δ Cδ a₀ K₀ r Λ H U F V R N x Y G Z g A M P m s hG S hZ hA hr0 hr1 Ju hT hK₀ h₀ e h ν hS hTri
    hJ c hc hcS E P' F' V' Φ' g' v' St
  obtain ⟨p0, -⟩ := sum_pos hG S M
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ + a₀ := ⟨_, rfl⟩
  have ε0 : 0 < ε := hε ▸ p0
  rw [← hε] at hT
  have εT : ∀ q, q ≤ T → q * ε ≤ 1 := fun q hq ↦ (mul_le_mul_of_nonneg_right hq ε0.le).trans hT
  have hη' : δ + a₀ ≤ η := by
    have := εT _ e4
    rw [inv_mul_le_iff₀ hη, mul_one] at this
    rwa [← hε]
  have s5 : c₅ κ K B C * (δ + a₀) ≤ 1 / 4 := by rw [← hε, ← hc5]; linarith [εT _ e5]
  have s1 : c₁ κ K B C * (δ + a₀) ≤ 1 / 4 := by rw [← hε]; linarith [εT _ e5']
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := nums_small hG M S Ju hC hr0 hr1 s5 e
  obtain ⟨hD, -⟩ := close hG M S Ju hC s1 e
  obtain ⟨u0, hy, HJ⟩ :=
    HF δ Cδ a₀ K₀ r Λ H U F V R N x Y G Z g A M P m s hG S hZ hA hr0 hr1 Ju hη' h₀ e h ν hS hTri hJ
  rw [← hε, ← hc5] at n1 n2 n3 n4 n5 n6 s5 St
  change |E.b 0 - (1 - r ^ 2)| ≤ _ at n1
  change |E.b 1| ≤ _ at n2
  change |E.p 0| ≤ _ at n3
  change |E.c| ≤ _ at n5
  change (1 - r ^ 2) / 2 < E.b 0 at n7
  change 0 < E.b 0 at u0
  obtain ⟨y, hy'⟩ : ∃ y, y = ctr P m e h 1 := ⟨_, rfl⟩
  rw [← hy'] at hy
  -- the sizes
  have K1 := hJ.one_le
  obtain ⟨l0, l1, w0, w1⟩ := sizes_small n K1 hτ u0 n1 s5 qk0 qk1 T0 e8 hK₀
  obtain ⟨w, hw⟩ : ∃ w, w = Unit.w K₀ n (E.b 0) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Unit.l K₀ (E.b 0) := ⟨_, rfl⟩
  have St₀ := St
  rw [← hw, ← hl] at St₀
  have St1 := St.side
  have St2 := St.small
  rw [← hw] at St2
  rw [← hw, ← hl] at St1
  rw [← hw] at w0 w1
  rw [← hl] at l0 l1
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = 2 * (c5 * ε) := ⟨_, rfl⟩
  obtain ⟨ζ0, α1, γ1, hT₀⟩ := nums_strand rfl hτ (mul_pos c50 ε0) s5 hζ n7 n2 n3 n5
  have ζT : ζ ≤ T₁⁻¹ := by
    rw [← mul_le_mul_iff_right₀ hT₁, mul_inv_cancel₀ hT₁.ne', hζ]
    have := εT _ e6
    rw [hQ'] at this
    linarith
  rw [← hζ] at St2
  have hν : ν = 1 ∨ ν = -1 := by
    rcases hS with ⟨h, -⟩ | ⟨h, -⟩
    exacts [.inl h, .inr h]
  have hyY : |y| ≤ Yk := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = dd M g r e := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = E.b 1 / E.b 0 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = Lift.cc (E.b 0) E.c := ⟨_, rfl⟩
  rw [← hd, ← hα, ← hγ] at St1
  rw [← hα] at α1
  rw [← hγ] at γ1
  rw [← hd] at n8
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Edge.par d ν 1 w l y α γ P' := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = α - ν * γ * d := ⟨_, rfl⟩
  have near :
      ∀ {b c r'' : ℝ} {Gp : Pc.Th × ℝ² → ℝ} {Wp : Pc.Th × ℝ² → ℝ²}, NearT n (-(2 * n + 1)) b c r''
      (closedBall 0 Rk) Gp Wp Yk (5 * B) Cs T₁ → ‖θ‖ ≤ T₁ * ζ ∧ (∀ x Y' : ℝ, |y + w * Y'| < Yk →
      ∃ q : ℝ², q 1 = y + w * Y' ∧ (1 / 4 ≤ |x| → q 0 = w * x) ∧ Edge.rul w y P' q = !₂[x, Y']) ∧
      NearP d ν w l y μ n b c r'' (closedBall 0 Rk) Gp Wp Yk θ P' Φ' g' v' := fun h ↦ by
    rw [hθ, hμ]
    exact h d ν w l α γ ζ Cs P' F' V' Φ' g' v' St1 n8 hν w0 (w1.trans qk1) l0 (l1.trans qk1) ζ0.le
      ζT St2 α1 γ1 y hyY
  obtain ⟨t1, t2, -⟩ := near Nl
  have t1' : ‖θ‖ ≤ Q * ε := t1.trans (by rw [hζ, hQ']; exact le_of_eq (by ring))
  have t3 : ∀ {ρ}, Q < T * ρ → ‖θ‖ < ρ := fun {ρ} h ↦ lt_of_big t1' h hT ε0 T0 Q0
  obtain ⟨ϑ, j1, j2, HL, HE⟩ := HJ θ
  rw [← hε] at j2
  have hmm : mm M F V g r m s e ν = μ := by rw [hμ, hα, hγ, hd]; rfl
  have hQe : S₁ * (C' + Q) * ε < 1 := by
    rw [← hQ₁]
    exact (mul_lt_mul_of_pos_right e7 ε0).trans_le hT
  have n0 : ‖ϑ‖ ≤ (C' + Q) * ε :=
    j2.trans (max_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right Q0.le) ε0.le)
      (t1'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC'.le) ε0.le)))
  have n0' : ‖Jn.sc c ϑ‖ ≤ S₁ * (C' + Q) * ε := by
    refine (Jn.sc_le hc ϑ).trans ?_
    rw [mul_assoc]
    exact mul_le_mul hcS n0 (norm_nonneg _) (by linarith)
  obtain ⟨ℓe, hℓe⟩ : ∃ ℓe, ℓe = ‖e.vec‖ / ((2 * n + 1) * (K * h₀.len)) := ⟨_, rfl⟩
  have a0 : 0 < ℓe := by
    have := (e.dir_spec M).1
    have := h₀.len_pos
    rw [hℓe]
    positivity
  obtain ⟨Λ0, H0, U0, hu⟩ := hJ.pos
  have hθ' : (Jn.sc c ϑ).1 = θ := j1
  have HL₀ : ∀ X, Edge.loc w y μ (xE P m Λ h₀ e X) = Jn.loc ℓe e.dir ϑ X := by
    rw [hw, ← hmm, hy', hℓe]
    exact HL
  obtain ⟨HL', HE'⟩ := frame_unit (M := M) (F := F) (V := V) (g := g) (A := A) (r := r)
      (s := s) (H := H) (U := U) (ν := ν) (l := l) (g' := g') (v' := v') (A₀ :=
      (6 * (K * h₀.len))⁻¹ • (e.s₁ - h₀.s₁)) hc HL₀ fun N' Gp Wp X hX ↦ by
      rw [j1, hw, ← hmm, hy', hl] at hX
      rw [hℓe]
      exact (HE N' Gp Wp g' v' 1 X hX).2
  have hz : zM K n c h₀ e (Jn.sc c ϑ) =
      (ℓe / c, e.dir, c⁻¹ • (6 * (K * h₀.len))⁻¹ • (e.s₁ - h₀.s₁), Jn.sc c ϑ) := by rw [zM, ← hℓe]
  -- the points with given coordinates on the rulings
  have pts : ∀ p : ℝ², ‖p‖ < Rk → ∃ q : ℝ²,
      |q 1| < Yk ∧ (1 / 4 ≤ |p 0| → q 0 = w * p 0) ∧ Edge.rul w y P' q = p := fun p hp ↦ by
    have h1 : |p 1| < Rk := (by simpa using PiLp.norm_apply_le p 1 : |p 1| ≤ ‖p‖).trans_lt hp
    have h2 : |y + w * p 1| < Yk := abs_lt_of_big hy w0 w1 qk2 h1 hYk
    obtain ⟨q, q1, q2, q3⟩ := t2 (p 0) (p 1) h2
    refine ⟨q, by rw [q1]; exact h2, q2, ?_⟩
    rw [q3]
    ext i
    fin_cases i <;> rfl
  have ha' : 0 < ℓe / c := by positivity
  have hϑ1 : ‖Jn.sc c ϑ‖ < 1 := n0'.trans_lt hQe
  have hu' : (H * c) ^ 2 = Λ * c * (U * c) := by linear_combination c ^ 2 * hu
  refine ⟨Jn.sc c ϑ, ?_, ?_⟩
  · rw [← hε]
    refine n0'.trans ?_
    rw [← hQ₁]
    gcongr
  have t1' : ∀ k ≤ 2 * (2 * n + 1), ‖(Jn.sc c ϑ).1‖ < ρ k :=
    fun k hk ↦ by rw [hθ']; exact t3 (e1 k hk)
  have Nk' : ∀ k ≤ 2 * (2 * n + 1), NearP (dd M g r e) ν w l y μ n (Jn.bk n k) (Jp.cc k) (r' k)
      (closedBall 0 Rk) (G' k) (W' k) Yk (Jn.sc c ϑ).1 P' Φ' g' v' := fun k hk ↦ by
      rw [hθ', ← hd]
      exact (near (Nk k hk)).2.2
  rw [hz, ← hw]
  refine ⟨?_, strip_pos hP w0 St₀ u0.ne' hT₀ ha' hϑ1 t1' HL' pts Nk'⟩
  refine strip_at M S hZ hA hS hTri hD (by positivity) (by positivity)
    (by positivity) hu' hP Hl Hr w0 St₀ u0.ne' hT₀ ha'.ne' hϑ1
    t1' (by rw [hθ']; exact t3 e2) (by rw [hθ']; exact t3 e3) HL' HE' pts Nk' ?_ ?_
  · rw [hθ', ← hd]
    exact (near Nl).2.2
  · rw [hθ', ← hd]
    exact (near Nr).2.2

/-- **[CM], Lemma 6.4, for the strips of the mesh.** -/
theorem strip_mesh {κ K B C : ℝ} (n : ℕ) (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hC : 0 < C) : ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ (Yk Cs Rk S₁ : ℝ), Y₀ ≤ Yk → 0 < Cs → 0 < Rk → 1 ≤ S₁ →
    ∀ (ρ r' : ℕ → ℝ) (G' : ℕ → Pc.Th × ℝ² → ℝ) (W' : ℕ → Pc.Th × ℝ² → ℝ²), (∀ k ≤ 2 * (2 * n + 1),
    Pc.IsPiece (-(2 * n + 1)) (Jn.bk n k) (Jp.cc k) (chain n) (closedBall 0 Rk) (ρ k) (r' k) (G' k)
    (W' k)) → ∀ᶠ T : ℝ in atTop, StripT κ K B C n Yk Cs Rk S₁ G' W' T := by
  obtain ⟨C', η, hC', hη, HF⟩ := junction_frame κ K B C n hκ hK hB hC
  refine ⟨C' + 1, by linarith, fun Yk Cs Rk S₁ hYk hCs hRk hS₁ ρ r' G' W' hP ↦ ?_⟩
  have LB' := (chain_prof n).lb
  have hYk0 : 0 < Yk := by linarith
  have h5B : 0 ≤ 5 * B := by linarith
  -- the pieces outside of the teeth
  obtain ⟨ρl, rl, Gl, Wl, Hl⟩ := Pc.exists_piece (a := -(2 * n + 1)) (b := -(2 * n + 1)) (c := 0)
      LB' (isCompact_closedBall (0 : ℝ²) Rk)
  obtain ⟨ρr, rr, Gr, Wr, Hr⟩ := Pc.exists_piece (a := -(2 * n + 1)) (b := 2 * n + 1) (c := 0) LB'
      (isCompact_closedBall (0 : ℝ²) Rk)
  have ev : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Iic (2 * (2 * n + 1)), NearT n (-(2 * n + 1))
      (Jn.bk n k) (Jp.cc k) (r' k) (closedBall 0 Rk) (G' k) (W' k) Yk (5 * B) Cs T :=
    (eventually_all_finite (finite_Iic _)).2 fun k hk ↦ nearT (hP k hk) rfl hYk0 h5B hCs
  obtain ⟨T₁, ⟨⟨Nk, Nl⟩, Nr⟩, hT₁⟩ :=
    (((ev.and (nearT Hl rfl hYk0 h5B hCs)).and (nearT Hr rfl hYk0 h5B hCs)).and
      (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = T₁ * (2 * c₅ κ K B C) := ⟨_, rfl⟩
  have big : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ T : ℝ in atTop, Q < T * ρ := fun ρ hρ ↦ by
    filter_upwards [eventually_gt_atTop (Q / ρ)] with T hT using (div_lt_iff₀ hρ).1 hT
  have ev2 : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Iic (2 * (2 * n + 1)), Q < T * ρ k :=
    (eventually_all_finite (finite_Iic _)).2 fun k hk ↦ big _ (hP k hk).hρ
  filter_upwards [ev2, big _ Hl.hρ, big _ Hr.hρ, eventually_gt_atTop 0, eventually_ge_atTop η⁻¹,
    eventually_ge_atTop (4 * c₅ κ K B C), eventually_ge_atTop (4 * c₁ κ K B C),
    eventually_ge_atTop Q, eventually_gt_atTop (S₁ * (C' + Q)),
    eventually_ge_atTop (2 / (1 / (Rk + 1)) ^ 6)] with T e1 e2 e3 T0 e4 e5 e5' e6 e7 e8
  exact stripT_of hκ hK hB hC hC' hη HF hYk hRk hS₁ hP Hl Hr hT₁ Nk Nl Nr rfl hQ' rfl rfl e1 e2 e3
    ⟨T0, e4, e5, e5', e6, e7, e8⟩

end Dyadic.Dart

end Confinement
