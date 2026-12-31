/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.SideStrip

/-!
# Creases of both signs

[CM], Sections 6.2 and 6.4. If the slope `d` of the crease is negative we use the
construction for `-d` with `σ = -1`, and reverse the scalar. The change of coordinates, the vector,
the region and the defect do not change. In the result `σ = 1` for both signs of `d`.
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Reversal of the scalar -/

lemma fderiv_rev (g : ℝ² → ℝ) (x : ℝ²) : fderiv ℝ (fun y ↦ -g y) x = -fderiv ℝ g x := fderiv_fun_neg

lemma qs_rev (g : ℝ² → ℝ) (Z : Fin 2 → ℝ² → ℝ)
    (x d : ℝ²) : qs (fun y ↦ -g y) Z x d = qs g Z x d := by
  rw [qs, qs, fderiv_rev, neg_apply, neg_sq]

lemma defect_rev (g : ℝ² → ℝ) (v : ℝ² → ℝ²) : defect (fun y ↦ -g y) v = defect g v := by
  funext x i j
  rw [defect, defect, fderiv_rev, neg_apply, neg_apply, neg_mul_neg]

lemma hess_rev (g : ℝ² → ℝ) (x : ℝ²) (i j : Fin 2) : hess (fun y ↦ -g y) x i j = -hess g x i j := by
  have e : (fun x ↦ fderiv ℝ (fun y ↦ -g y) x (Confinement.e i)) =
      fun x ↦ -fderiv ℝ g x (Confinement.e i) := by
    funext x
    rw [fderiv_rev, neg_apply]
  rw [hess, hess, e, fderiv_rev, neg_apply]

/-- The reversed pair is admissible, with the same constants. -/
theorem Admissible.rev {δ Cδ : ℝ} {g : ℝ² → ℝ} {v : ℝ² → ℝ²} {R : Region}
    (H : Admissible δ Cδ g v R) : Admissible δ Cδ (fun y ↦ -g y) v R := by
  refine ⟨H.isOpen, H.smooth_F.neg, H.smooth_V, H.A_pos, H.β_pos, H.β_zero,
    H.β_lip, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq i j ↦ ?_⟩
  · have e : frob (hess (fun y ↦ -g y) q) = frob (hess g q) := by simp only [frob, hess_rev, neg_sq]
    rw [e]
    exact H.hess_le q hq
  · rw [defect_rev]
    exact H.defect_le q hq
  · rw [defect_rev]
    exact H.fderiv_defect_le q hq i j

lemma hess_ev_rev {K : ℝ} {g : ℝ² → ℝ} {x : ℝ²}
    (H : (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y) ∧ Lp K (fderiv ℝ g) x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun y ↦ -g y) y) ∧ Lp K (fderiv ℝ fun y ↦ -g y) x := by
  refine ⟨H.1.mono fun y hy ↦ hy.neg, Filter.Eventually.mono H.2 fun y hy ↦ ?_⟩
  rw [fderiv_rev, fderiv_rev, neg_sub_neg, norm_sub_rev]
  exact hy

namespace Lift

lemma gR_rev (d p₁ p₂ h t x y : ℝ) : gR (-d) (-p₁) (-p₂) (-h) t x y = -gR d p₁ p₂ h t x y := by
  simp only [gR]; ring
lemma vR₁_rev (d p₁ p₂ ω u t x y : ℝ) : vR₁ (-d) (-p₁) (-p₂) ω u t x y = vR₁ d p₁ p₂ ω u t x y := by
  simp only [vR₁]; ring
lemma vR₂_rev (d p₁ p₂ ω u₂ t x y : ℝ) :
    vR₂ (-d) (-p₁) (-p₂) ω u₂ t x y = vR₂ d p₁ p₂ ω u₂ t x y := by simp only [vR₂]; ring
lemma cc_rev (u h : ℝ) : cc u (-h) = -cc u h := by simp only [cc]; ring
lemma X_rev (a c x y g v₁ : ℝ) : X a (-c) x y (-g) v₁ = X a c x y g v₁ := by simp only [X]; ring

end Lift

open Lift

section

variable {k : Cst} {T : Th k} {d p₁ p₂ ω u u₂ h : ℝ}

/-- The wings of the reversed crease. -/
lemma Th.w_rev (q : ℝ²) : T.wG (-d) (-p₁) (-p₂) ω u u₂ (-h) q = -T.wG d p₁ p₂ ω u u₂ h q ∧
    T.wV (-d) (-p₁) (-p₂) ω u u₂ (-h) q = T.wV d p₁ p₂ ω u u₂ h q := by
  have t0 : T₀ (-p₁) u (-h) = T₀ p₁ u h := by simp only [T₀, cc_rev]; ring
  have t1 : P₁ (-p₁) u (-h) = -P₁ p₁ u h := by simp only [P₁, t0]; ring
  have t2 : a' (-p₁) (-p₂) ω u u₂ (-h) = a' p₁ p₂ ω u u₂ h := by simp only [a', cc_rev]; ring
  have t3 : P₂ (-p₁) (-p₂) ω u u₂ (-h) = -P₂ p₁ p₂ ω u u₂ h := by
    simp only [P₂, cc_rev, t1, t2]; ring
  have t4 : D₀ u (-h) = D₀ u h := by simp only [D₀]; ring
  have t5 : ω' (-p₁) (-p₂) ω u u₂ (-h) = ω' p₁ p₂ ω u u₂ h := by simp only [ω', t1, t2, t3]; ring
  have t6 : Ap (-p₁) u (-h) = -Ap p₁ u h := by simp only [Ap, t1, t4]; ring
  have t7 : ∀ j, ga (-p₁) (-p₂) ω u u₂ (-h) j = -ga p₁ p₂ ω u u₂ h j :=
    fun j ↦ by simp only [ga, t1, t3]; split_ifs <;> rfl
  have t8 : ∀ j, gm (-d) (-p₁) (-p₂) ω u u₂ (-h) j q = gm d p₁ p₂ ω u u₂ h j q := fun j ↦ by
    simp only [gm, t1, t3, t5, t6, Cp₁, Cp₂, t4, t0]
    split_ifs <;> ring
  have t9 : ∀ j, T.kZ (-d) j q = T.kZ d j q := fun j ↦ by simp only [kZ, neg_sq]
  have t : ∀ j, T.wZ (-d) (-p₁) (-p₂) ω u u₂ (-h) j q = T.wZ d p₁ p₂ ω u u₂ h j q := fun j ↦ by
    simp only [wZ, t7, t8, t9]
    split_ifs <;> ring
  refine ⟨?_, by rw [wV, wV, t, t]⟩
  simp only [wG, t7, t6]
  split_ifs <;> ring

end

/-- The reversed cap. -/
theorem Th.Returned.rev {k : Cst} {T : Th k} {n : ℕ} {d p₁ p₂ ω u u₂ h δ C Cδ : ℝ}
    {G : ℝ² → ℝ} {V : Fin 2 → ℝ² → ℝ} {Φ : ℝ² ≃ₜ ℝ²} {g : ℝ² → ℝ}
    {v : ℝ² → ℝ²} {R : Region} (H : Returned T d n p₁ p₂ ω u u₂ h δ C Cδ G V Φ g v R) :
    Returned T (-d) n (-p₁) (-p₂) ω u u₂ (-h) δ C Cδ (fun q ↦ -G q) V Φ (fun x ↦ -g x) v R where
  bilip := H.bilip
  snd := H.snd
  cut := H.cut
  map q hq hq' := by
    obtain ⟨h1, h2, h3⟩ := H.map q hq hq'
    refine ⟨?_, ?_, h3⟩
    · rw [h1, cc_rev]
      congr 2
      ring_nf
    · rw [h2, cc_rev]
      ring
  wide q hq hq' := by
    obtain ⟨h1, h2, h3⟩ := H.wide q hq hq'
    simp only [Chg.map, Chg.s, Chg.sc, Chg.ve, (T.w_rev q).1, (T.w_rev q).2, cc_rev] at h1 h2 h3 ⊢
    refine ⟨?_, ?_, h3⟩
    · rw [h1]
      congr 2
      ring
    · rw [h2]
      ring
  wing q hq h0 hξ := by
    obtain ⟨h1, h2, h3⟩ := H.wing q hq h0 hξ
    obtain ⟨h4, h5⟩ := hess_ev_rev ⟨h1, h2⟩
    exact ⟨h4, h5, fun d ↦ by rw [qs_rev]; exact h3 d⟩
  region := H.region
  bdd := H.bdd
  adm := H.adm.rev
  A_le := H.A_le
  β_le := H.β_le
  lip_g := H.lip_g.neg
  lip_v := H.lip_v
  hess q hq := hess_ev_rev (H.hess q hq)
  exact := by
    filter_upwards [H.exact] with x h h1 h2 d
    rw [qs_rev]
    exact h h1 h2 d
  volume_le := H.volume_le
  left ν hν q hq h1 h2 := by
    obtain ⟨e1, e2⟩ := H.left ν hν q hq h1 h2
    exact ⟨by rw [e1]; ring, by rw [e2, neg_sq]⟩
  right ν hν x y h1 q hq h2 h3 h4 := by
    rw [cc_rev, gR_rev, vR₁_rev, X_rev] at h4
    obtain ⟨e1, e2, e3⟩ := H.right ν hν x y h1 q hq h2 h3 h4
    exact ⟨e1, by rw [e2, gR_rev], by rw [e3, vR₁_rev, vR₂_rev]⟩

namespace Edge

lemma F_rev (n : ℕ) (σ w l : ℝ) (P : Six.Par) (q : ℝ²) : F n (-σ) w l P q = -F n σ w l P q := by
  simp only [F]; ring

lemma G_rev (n : ℕ) (d ν σ w l : ℝ) (P : Six.Par)
    (q : ℝ²) : G n (-d) ν (-σ) w l P q = -G n d ν σ w l P q := by
  simp only [G, F_rev]
  ring

lemma Z_rev (n : ℕ) (d ν σ w l : ℝ) (P : Six.Par) (j : Fin 2)
    (q : ℝ²) : Z n (-d) ν (-σ) w l P j q = Z n d ν σ w l P j q := by
  simp only [Z, F_rev]
  split_ifs <;> ring

end Edge

/-- The reversed strip. -/
theorem SideStrip.rev {n : ℕ} {Y d ν σ w l α γ C : ℝ} {P : Six.Par} {F : ℝ² → ℝ} {V : ℝ² → ℝ²}
    {Φ : ℝ² ≃ₜ ℝ²} {g : ℝ² → ℝ} {v : ℝ² → ℝ²} (S : SideStrip n Y d ν σ w l α γ C P F V Φ g v) :
    SideStrip n Y (-d) ν (-σ) w l α (-γ) C P (fun q ↦ -F q) V Φ (fun x ↦ -g x) v where
  strip q hq := by
    obtain ⟨h1, h2⟩ := S.strip q hq
    exact ⟨by rw [h1, Edge.G_rev], fun j ↦ by rw [h2, Edge.Z_rev]⟩
  bilip := S.bilip
  map q := by
    rw [S.map q, Chg.map, Chg.map, Chg.s, Chg.s]
    congr 2
    ring
  pair q := by
    obtain ⟨h1, h2⟩ := S.pair q
    refine ⟨?_, h2⟩
    rw [h1, Chg.sc, Chg.sc]
    ring
  lip_g := S.lip_g.neg
  lip_v := S.lip_v
  hess q hq := hess_ev_rev (S.hess q hq)
  exact q hq d := by
    rw [qs_rev]
    exact S.exact q hq d

/-! ### The edges -/

namespace Th

variable {k : Cst}

/-- The strip on the side `ν` of a crease. It is the pair of the first site on the left, the one of
the second site on the right, and it agrees with the pair `(Φ, g, v)` of the cap close to the teeth.
-/
structure Strand (T : Th k) (n : ℕ) (Y d ν σ p₁ p₂ ω u u₂ h ζ C : ℝ)
    (Φ : ℝ² ≃ₜ ℝ²) (g : ℝ² → ℝ) (v : ℝ² → ℝ²) (P : Six.Par) (F : ℝ² → ℝ)
    (V : ℝ² → ℝ²) (Φ' : ℝ² ≃ₜ ℝ²) (g' : ℝ² → ℝ) (v' : ℝ² → ℝ²) : Prop where
  small : ‖P‖ ≤ C * (ζ * T.w₀)
  side : SideStrip n Y d ν σ T.w₀ T.l (u₂ / u) (Lift.cc u h) C P F V Φ' g' v'
  left : ∀ q : ℝ², |q 1| < Y → q 0 ≤ -((2 * n + 1) * T.w₀) →
    g' (Φ' q) = ν * d * q 1 ∧ v' (Φ' q) = !₂[0, d ^ 2 * q 1]
  right : ∀ q : ℝ², |q 1| < Y → ∀ x, (2 * n + 1) * T.w₀ ≤ q 0 → q 0 = Lift.X (u₂ / u)
    (Lift.cc u h) x (q 1) (gR d p₁ p₂ h (ν * q 1) x (q 1)) (vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1)) →
    Φ' q = !₂[x, q 1] ∧ g' !₂[x, q 1] = gR d p₁ p₂ h (ν * q 1) x (q 1) ∧
    v' !₂[x, q 1] = !₂[vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1), vR₂ d p₁ p₂ ω u₂ (ν * q 1) x (q 1)]
  agree :
    ∀ q ∈ T.bx, 2 * T.ε ≤ ν * q 1 → |q 1| < Y → Φ' q = Φ q ∧ g' (Φ q) = g (Φ q) ∧ v' (Φ q) = v (Φ q)

theorem Strand.rev {T : Th k} {n : ℕ} {Y d ν σ p₁ p₂ ω u u₂ h ζ C : ℝ} {Φ : ℝ² ≃ₜ ℝ²} {g : ℝ² → ℝ}
    {v : ℝ² → ℝ²} {P : Six.Par} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {Φ' : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ}
    {v' : ℝ² → ℝ²} (S : Strand T n Y d ν σ p₁ p₂ ω u u₂ h ζ C Φ g v P F V Φ' g' v') :
    Strand T n Y (-d) ν (-σ) (-p₁) (-p₂) ω u u₂ (-h) ζ C Φ (fun x ↦ -g x) v P (fun q ↦ -F q) V Φ'
    (fun x ↦ -g' x) v' where
  small := S.small
  side := by
    rw [Lift.cc_rev]
    exact S.side.rev
  left q hq h1 := by
    obtain ⟨e1, e2⟩ := S.left q hq h1
    exact ⟨by rw [e1]; ring, by rw [e2, neg_sq]⟩
  right q hq x h1 h2 := by
    rw [Lift.cc_rev, gR_rev, vR₁_rev, X_rev] at h2
    obtain ⟨e1, e2, e3⟩ := S.right q hq x h1 h2
    exact ⟨e1, by rw [e2, gR_rev], by rw [e3, vR₁_rev, vR₂_rev]⟩
  agree q hq h1 h2 := by
    obtain ⟨e1, e2, e3⟩ := S.agree q hq h1 h2
    exact ⟨e1, by rw [e2], e3⟩

/-- The construction for positive slope. -/
theorem exists_crease_pos (k : Cst) (n : ℕ) {Y : ℝ} (hY : 0 < Y) : ∃ δ₀ ζ₀ C : ℝ,
    0 < δ₀ ∧ 0 < ζ₀ ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ T : Th k, T.z = 0 → T.l ≤ δ₀ →
    T.ε / T.l ^ 3 ≤ δ₀ → ∀ p₁ p₂ ω u u₂ h ζ : ℝ, u = (2 * n + 1) / 6 * (T.w₀ * T.l ^ 2) → u ≤ 1 →
    0 ≤ ζ → ζ ≤ ζ₀ → |p₁| ≤ ζ * u → |p₂| ≤ ζ * u → |ω| ≤ ζ * u → |u₂| ≤ ζ * u → |h| ≤ ζ * u →
    ∃ G V Φ g v R, Returned T T.d n p₁ p₂ ω u u₂ h δ C Cδ G V Φ g v R ∧ ∀ ν : ℝ, ν = 1 ∨ ν = -1 →
    ∃ P F W Φ' g' v', Strand T n Y T.d ν T.σ p₁ p₂ ω u u₂ h ζ C Φ g v P F W Φ' g' v' := by
  obtain ⟨δ₀, ζ₁, C₁, hδ₀, hζ₁, hC₁, H₁⟩ := exists_cap k n hY
  have hD : 0 ≤ k.D := by linarith [k.hD]
  obtain ⟨C₂, ζ₂, hC₂, hζ₂, H₂⟩ := exists_side n hD hY hC₁
  refine ⟨min δ₀ 1, min ζ₁ ζ₂, C₁ + C₂, by positivity, by positivity, by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨Cδ, hCδ, H₁⟩ := H₁ δ hδ
  refine ⟨Cδ, hCδ, fun T hz hl hε p₁ p₂ ω u u₂ h ζ hu hu1 hζ hζ0 h1 h2 h3 h4 h5 ↦ ?_⟩
  obtain ⟨l1, -⟩ := le_min_iff.1 hl
  obtain ⟨e1, e2⟩ := le_min_iff.1 hε
  obtain ⟨z1, z2⟩ := le_min_iff.1 hζ0
  have hl0 := T.hl
  have hl1 := T.hl1
  have hε0 := T.hε
  have hw := T.w₀_pos
  have hw1 : T.w₀ ≤ 1 := by
    have h6 : T.ε ≤ T.ε / T.l ^ 3 := le_div_self hε0.le (by positivity) (pow_le_one₀ hl0.le hl1)
    have h7 : T.ε * T.l ≤ 1 * 1 := mul_le_mul (h6.trans e2) hl1 hl0.le zero_le_one
    simpa [w₀] using h7
  have hu0 : 0 < u := by rw [hu]; positivity
  have hd : |T.d| ≤ k.D := by rw [abs_of_pos T.d_pos]; exact T.hd1
  obtain ⟨a1, a2⟩ := coef_small hu0 h4 h5
  have k1 : C₁ ≤ C₁ + C₂ := by linarith
  have k2 : C₂ ≤ C₁ + C₂ := by linarith
  obtain ⟨P, HP, G, V, ⟨c, C', K, HT⟩, Φ, g, v, R, HR⟩ :=
    H₁ T hz l1 e1 p₁ p₂ ω u u₂ h ζ hu hu1 hζ z1 h1 h2 h3 h4 h5
  refine ⟨G, V, Φ, g, v, R, { HR with
    wing := fun q hq h6 h7 ↦ ⟨(HR.wing q hq h6 h7).1, (HR.wing q hq h6 h7).2.1.mono (by gcongr),
        (HR.wing q hq h6 h7).2.2⟩
    β_le := fun q ↦ (HR.β_le q).trans (by gcongr)
    lip_g := HR.lip_g.weaken (Real.toNNReal_le_toNNReal k1)
    lip_v := HR.lip_v.weaken (Real.toNNReal_le_toNNReal k1)
    volume_le := HR.volume_le.trans (ENNReal.ofReal_le_ofReal (by gcongr)) }, fun ν hν ↦ ?_⟩
  obtain ⟨P1, P2, P3, P4⟩ := HP ν hν
  obtain ⟨F, W, Φ', g', v', S⟩ :=
    H₂ T.d ν T.σ T.w₀ T.l (u₂ / u) (Lift.cc u h) ζ (P ν) hd hν T.hσ hw hw1 hl0 hl1 hζ z2 P1 a1 a2 P2
  refine ⟨P ν, F, W, Φ', g', v', P1.trans (by gcongr), { S with
    lip_g := S.lip_g.weaken (Real.toNNReal_le_toNNReal k2)
    lip_v := S.lip_v.weaken (Real.toNNReal_le_toNNReal k2)
    hess := fun q hq ↦ ⟨(S.hess q hq).1, (S.hess q hq).2.mono (by gcongr)⟩ },
        fun q hq h0 ↦ S.left hq (P3 q hq h0), fun q hq x h0 hx ↦ S.right hq hx (P4 q x hq h0 hx),
        fun q hq h6 h7 ↦ HR.agree HT hν S hq h6 h7⟩

/-- **[CM], Section 6, for creases of both signs.** Here `d = T.σ * T.d`. In all cases the strips
have `σ = 1`, as assumed in the junctions. -/
theorem exists_crease (k : Cst) (n : ℕ) {Y : ℝ} (hY : 0 < Y) : ∃ δ₀ ζ₀ C : ℝ, 0 < δ₀ ∧ 0 < ζ₀ ∧
    0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ Cδ : ℝ, 0 < Cδ ∧ ∀ T : Th k, T.z = 0 → T.l ≤ δ₀ → T.ε / T.l ^ 3 ≤
    δ₀ → ∀ d p₁ p₂ ω u u₂ h ζ : ℝ, d = T.σ * T.d → u = (2 * n + 1) / 6 * (T.w₀ * T.l ^ 2) → u ≤ 1 →
    0 ≤ ζ → ζ ≤ ζ₀ → |p₁| ≤ ζ * u → |p₂| ≤ ζ * u → |ω| ≤ ζ * u → |u₂| ≤ ζ * u → |h| ≤ ζ * u →
    ∃ G V Φ g v R, Returned T d n p₁ p₂ ω u u₂ h δ C Cδ G V Φ g v R ∧ ∀ ν : ℝ, ν = 1 ∨ ν = -1 →
    ∃ P F W Φ' g' v', Strand T n Y d ν 1 p₁ p₂ ω u u₂ h ζ C Φ g v P F W Φ' g' v' := by
  obtain ⟨δ₀, ζ₀, C, hδ₀, hζ₀, hC, H⟩ := exists_crease_pos k n hY
  refine ⟨δ₀, ζ₀, C, hδ₀, hζ₀, hC, fun δ hδ ↦ ?_⟩
  obtain ⟨Cδ, hCδ, H⟩ := H δ hδ
  refine ⟨Cδ, hCδ, fun T hz hl hε d p₁ p₂ ω u u₂ h ζ hd hu hu1 hζ hζ0 h1 h2 h3 h4 h5 ↦ ?_⟩
  rcases T.hσ with hσ | hσ
  · obtain ⟨G, V, Φ, g, v, R, HR, HS⟩ := H T hz hl hε p₁ p₂ ω u u₂ h ζ hu hu1 hζ hζ0 h1 h2 h3 h4 h5
    rw [hσ, one_mul] at hd
    rw [hσ] at HS
    subst hd
    exact ⟨G, V, Φ, g, v, R, HR, HS⟩
  · obtain ⟨G, V, Φ, g, v, R, HR, HS⟩ := H T hz hl hε (-p₁) (-p₂) ω u u₂ (-h) ζ hu hu1 hζ hζ0
        (by rwa [abs_neg]) (by rwa [abs_neg]) h3 h4 (by rwa [abs_neg])
    rw [hσ, neg_one_mul] at hd
    subst hd
    have HR' := HR.rev
    rw [neg_neg, neg_neg, neg_neg] at HR'
    refine ⟨_, V, Φ, _, v, R, HR', fun ν hν ↦ ?_⟩
    obtain ⟨P, F, W, Φ', g', v', S⟩ := HS ν hν
    have S' := S.rev
    rw [hσ, neg_neg, neg_neg, neg_neg, neg_neg] at S'
    exact ⟨P, _, W, Φ', _, v', S'⟩

end Th

/-- The data of a tooth for slopes of both signs. -/
theorem exists_th_signed {D Λ : ℝ} (hD : 1 ≤ D)
    (hΛ : 1 ≤ Λ) : ∃ k : Cst, k.D = D ∧ k.Λ = Λ ∧ ∀ d l ε sl sr z : ℝ, 1 / D ≤ |d| → |d| ≤ D →
    0 < l → l ≤ 1 → 0 < ε → |sl| ≤ Λ → |sr| ≤ Λ → |z| ≤ Λ * (ε * l) → ∃ T : Th k,
    d = T.σ * T.d ∧ T.d = |d| ∧ T.l = l ∧ T.ε = ε ∧ T.sl = sl ∧ T.sr = sr ∧ T.z = z := by
  obtain ⟨k, h1, h2, H⟩ := exists_th hD hΛ
  refine ⟨k, h1, h2, fun d l ε sl sr z hd hd1 hl hl1 hε a1 a2 a3 ↦ ?_⟩
  rcases le_total 0 d with h | h
  · obtain ⟨T, t1, t2, t⟩ := H |d| 1 l ε sl sr z hd hd1 (.inl rfl) hl hl1 hε a1 a2 a3
    exact ⟨T, by rw [t1, t2, one_mul, abs_of_nonneg h], t1, t⟩
  · obtain ⟨T, t1, t2, t⟩ := H |d| (-1) l ε sl sr z hd hd1 (.inr rfl) hl hl1 hε a1 a2 a3
    exact ⟨T, by rw [t1, t2, abs_of_nonpos h]; ring, t1, t⟩

end Confinement
