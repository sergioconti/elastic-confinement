/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Closure
import Confinement.Regions.Corners
import Confinement.Regions.Unit

/-!
# The pair of a junction in the domain

[CM], Section 7.2, "Coverage and traces". We write the pair of `mesh_junction` in the coordinates of
the domain. It is defined in the closed region `junction`, where the scalar has a Lipschitz gradient
up to the boundary. On each side it agrees to first order with the strip of the corresponding edge,
also at the corners (`Dyadic.Dart.junction_field`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {g : Fc R.β R.A a₀ → ℝ²} {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}
  {M : MeshOK κ K N x Y} {r : ℝ} {P : Dart N x Y → ℝ²} {m s : Dart N x Y → ℝ}

/-- The derivative of a scalar in other units. -/
lemma _root_.Confinement.Aff.comp_cont (γ : Aff) (C : ℝ²) (c : ℝ) (E : ℝ² →L[ℝ] ℝ²)
    {w : ℝ² → ℝ²} (hw : ∀ y, HasFDerivAt w E y) {f : ℝ² → ℝ} {z : ℝ²}
    (h : ∀ᶠ y in 𝓝 (w z), DifferentiableAt ℝ f y) (hc : ContinuousAt (fderiv ℝ f) (w z)) :
    (∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (fun y ↦ γ.G (c * f (w y)) (y - C)) y) ∧
    ContinuousAt (fderiv ℝ fun y ↦ γ.G (c * f (w y)) (y - C)) z := by
  obtain ⟨T, hT⟩ :
      ∃ T : (ℝ² →L[ℝ] ℝ) → ℝ² →L[ℝ] ℝ, T = fun D ↦ c • D.comp E + innerSL ℝ γ.p := ⟨_, rfl⟩
  have cT : Continuous T := by
    have h1 : Continuous fun D : ℝ² →L[ℝ] ℝ ↦ D.comp E :=
      ((ContinuousLinearMap.compL ℝ ℝ² ℝ² ℝ).flip E).continuous
    have h2 : Continuous fun D : ℝ² →L[ℝ] ℝ ↦ c • D.comp E := h1.const_smul c
    rw [hT]
    exact h2.add continuous_const
  have d2 : ∀ y, DifferentiableAt ℝ f (w y) →
      HasFDerivAt (fun y ↦ γ.G (c * f (w y)) (y - C)) (T (fderiv ℝ f (w y))) y := fun y hy ↦ by
    have h1 : HasFDerivAt (fun y ↦ f (w y)) ((fderiv ℝ f (w y)).comp E) y :=
      hy.hasFDerivAt.comp y (hw y)
    have h2 : HasFDerivAt (fun y ↦ c * f (w y)) (c • (fderiv ℝ f (w y)).comp E) y := h1.const_mul c
    rw [hT]
    exact h2.add (Aff.g_deriv γ C y)
  have ce := (hw z).continuousAt
  have h1 := ce.eventually h
  refine ⟨h1.mono fun y hy ↦ (d2 y hy).differentiableAt, ?_⟩
  have h2 : fderiv ℝ (fun y ↦ γ.G (c * f (w y)) (y - C)) =ᶠ[𝓝 z] fun y ↦ T (fderiv ℝ f (w y)) :=
    h1.mono fun y hy ↦ (d2 y hy).fderiv
  have h3 : ContinuousAt (fun y ↦ fderiv ℝ f (w y)) z := ContinuousAt.comp (f := w) hc ce
  have h4 : ContinuousAt (fun y ↦ T (fderiv ℝ f (w y))) z :=
    ContinuousAt.comp (f := fun y ↦ fderiv ℝ f (w y)) cT.continuousAt h3
  exact h4.congr h2.symm

lemma eu_deriv (e : Dart N x Y) (y : ℝ²) : HasFDerivAt (eu m e) (‖e.vec‖⁻¹ • Jn.frL e.dir) y := by
  have h1 : HasFDerivAt (fun z : ℝ² ↦ z - e.cut m) (ContinuousLinearMap.id ℝ ℝ²) y :=
    (hasFDerivAt_id y).sub_const _
  have h2 := (((Jn.frL e.dir).hasFDerivAt (x := y - e.cut m)).comp y h1).const_smul ‖e.vec‖⁻¹
  refine h2.congr_fderiv ?_
  rw [ContinuousLinearMap.comp_id]

/-- The derivative of the scalar of a strip is continuous. -/
lemma e_cont {e : Dart N x Y} {g' : ℝ² → ℝ} {z : ℝ²}
    (h : ∀ᶠ y in 𝓝 (eu m e z), DifferentiableAt ℝ g' y)
    (hc : ContinuousAt (fderiv ℝ g') (eu m e z)) :
    (∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (eG M F V g A r m s e g') y) ∧
    ContinuousAt (fderiv ℝ (eG M F V g A r m s e g')) z :=
  Aff.comp_cont (gam M F V g A r m s e) (e.cut m) (R.β e.s₁ * ‖e.vec‖) _ (eu_deriv e) h hc

lemma HasSided.cont {K₀ ζ Yk Cs ν : ℝ} {n : ℕ} {e : Dart N x Y} {g' : ℝ² → ℝ}
    {v' : ℝ² → ℝ²} (H : HasSided M F V g r m s K₀ ζ n Yk Cs e ν g' v') {z : ℝ²}
    (h1 : |eu m e z 1| < Yk) : (∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (eG M F V g A r m s e g') y) ∧
    ContinuousAt (fderiv ℝ (eG M F V g A r m s e g')) z := by
  obtain ⟨P', F', V', Φ', St⟩ := H
  obtain ⟨q, hq⟩ := Φ'.surjective (eu m e z)
  rw [← hq, St.snd] at h1
  obtain ⟨h2, h3⟩ := St.side.hess q h1
  rw [hq] at h2 h3
  exact e_cont h2 h3.continuousAt

/-- **The strip in the junction frame**, between two consecutive rulings. -/
lemma strip_piece {Λ H U K₀ ζ Yk Cs ν Rk Rc : ℝ} (hH : 0 < H) (hU : 0 < U) {h₀ e : Dart N x Y}
    {n : ℕ} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {G' : ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → Pc.Th × ℝ² → ℝ²}
    {z : Jn.ZS} (St : StripAt M F V g A r P m s Λ H U h₀ e g' v' n Rk G' W' z) {w : ℝ}
    (Sp : StripPos M F V g r P m s Λ h₀ e ν w Yk n Rk z)
    (HS : HasSided M F V g r m s K₀ ζ n Yk Cs e ν g' v')
    (hz : 1 / 2 ≤ z.1 ∧ ‖z.2.1‖ = 1 ∧ ‖z.2.2.2‖ ≤ 1 / 2) (hR : 2 * n + 1 + 4 * (Rc + 1) < Rk)
    {k : ℕ} (hk : k ≤ 2 * (2 * n + 1)) {X : ℝ²} (hX : ‖X‖ < Rc + 1)
    (h1 : (Jn.rl n k z).2 ≤ ⟪(Jn.rl n k z).1, X⟫)
    (h2 : ⟪(Jn.rl n (k + 1) z).1, X⟫ ≤ (Jn.rl n (k + 1) z).2) :
    |eu m e (pJ P Λ h₀ X) 1| < Yk ∧ ((pr K F V g A r P s h₀ h₀).kG (h₀.z + P h₀) Λ H
    (eG M F V g A r m s e g') X = Jn.gJ (G' k) (z, X) ∧ (pr K F V g A r P s h₀ h₀).kV (h₀.z + P h₀)
    Λ H U (eG M F V g A r m s e g') (eV M F V g A r m s e g' v') X = Jn.wJ (G' k) (W' k) (z, X)) ∧
    DifferentiableAt ℝ ((pr K F V g A r P s h₀ h₀).kG (h₀.z + P h₀) Λ H (eG M F V g A r m s e g'))
    X ∧ ContinuousAt (fderiv ℝ
    ((pr K F V g A r P s h₀ h₀).kG (h₀.z + P h₀) Λ H (eG M F V g A r m s e g'))) X := by
  obtain ⟨z1, z2, z3⟩ := hz
  obtain ⟨-, b1⟩ := Jn.lJ_one_le z1 z2 z3 X
  obtain ⟨p, p1, p2, p3, p4⟩ := Sp.1 k hk X (by linarith) h1 h2
  have q1 : |eu m e (pJ P Λ h₀ X) 1| < Yk := (Sp.2 p p1 k hk p2 p3 X p4).1
  obtain ⟨i1, i2⟩ := St.mid k hk p p1 p2 p3 X p4
  obtain ⟨c1, c2⟩ := HS.cont (A := A) q1
  exact ⟨q1, Aff.k_val hH.ne' hU.ne' i1 i2, Aff.kG_cont c1 c2⟩

section

variable {Λ H U K₀ ζ Yk Rk Rc : ℝ} {h₀ : Dart N x Y} {b : Fin 3 → Bool}
  {n : Fin 3 → ℕ} {g' : Fin 3 → ℝ² → ℝ} {v' : Fin 3 → ℝ² → ℝ²} {Cs : Fin 3 → ℝ}
  {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {z : Fin 3 → Jn.ZS}
  {c₀ s₁ c₁ C₁ K₁ : ℝ} {L₁ : ℝ≥0} {Gf : ℝ² → ℝ} {Vf : ℝ² → ℝ²}

/-- **The pair of the junction**: the derivative `D` up to the boundary, and the contact with the
strips on the three sides. -/
theorem junction_field (hΛ : 0 < Λ) (hH : 0 < H) (hU : 0 < U) (St : ∀ i, StripAt M F V g
    A r P m s Λ H U h₀ (side M h₀ b i) (g' i) (v' i) (n i) Rk (G' (n i)) (W' (n i)) (z i))
    (Sp : ∀ i, StripPos M F V g r P m s Λ h₀ (side M h₀ b i) (bif b i then 1 else -1)
    (Unit.w K₀ (n i) ((nums M F V g r m s (side M h₀ b i)).b 0)) Yk (n i) Rk (z i))
    (HS : ∀ i, HasSided M F V g r m s K₀ ζ (n i) Yk (Cs i) (side M h₀ b i) (bif b i then 1 else -1)
    (g' i) (v' i)) (hz : ∀ i, 1 / 2 ≤ (z i).1 ∧ ‖(z i).2.1‖ = 1 ∧ ‖(z i).2.2.2‖ ≤ 1 / 2)
    (hR : ∀ i, 2 * n i + 1 + 4 * (Rc + 1) < Rk) (hC : Jt.Corners Rc (Jt.nM n) (Jt.LJ n b) z)
    (hS : Jt.Shape c₀ (Jt.nM n) (Jt.LJ n b) z) (hs : 0 < s₁) (hK : 0 ≤ K₁)
    (Fi : Jt.Filled s₁ c₁ C₁ K₁ L₁ (Jt.nM n) (Jt.cQ (Jt.nM n) (Jt.LJ n b) z)
    (Jt.ct (Jt.nM n) (Jt.LJ n b) z) (Jt.cσ (Jt.nM n) (Jt.LJ n b) z)
    (fun i k X ↦ Jt.GJ n b G' i k (z, X)) (fun i k X ↦ Jt.WJ n b G' W' i k (z, X)) Gf Vf) :
    ∃ D : ℝ² → ℝ² →L[ℝ] ℝ,
      let γ := pr K F V g A r P s h₀ h₀
      let O := h₀.z + P h₀
      let S := Jt.Om (Jt.cQ (Jt.nM n) (Jt.LJ n b) z) (Jt.ct (Jt.nM n) (Jt.LJ n b) z)
      Continuous D ∧ (∀ X ∈ S, D X = fderiv ℝ Gf X) ∧
      (∀ X ∈ closure S, HasFDerivWithinAt Gf (D X) (closure S) X) ∧
      (∀ X ∈ closure S, ∀ X' ∈ closure S, ‖D X - D X'‖ ≤ K₁ * ‖X - X'‖) ∧
      ∀ i, ∀ X ∈ closure S,
        Jt.ht (Jt.cQ (Jt.nM n) (Jt.LJ n b) z) (Jt.ct (Jt.nM n) (Jt.LJ n b) z) i X = 0 →
        let e := side M h₀ b i
        let p := pJ P Λ h₀ X
        |eu m e p 1| < Yk ∧ γ.jG O Λ H Gf p = eG M F V g A r m s e (g' i) p ∧
        γ.jV O Λ H U Gf Vf p = eV M F V g A r m s e (g' i) (v' i) p ∧
        γ.jD O Λ H D p = fderiv ℝ (eG M F V g A r m s e (g' i)) p := by
  obtain ⟨hT, hCu, hl⟩ := hS
  obtain ⟨D, d1, d2, d3, d4⟩ := closure_deriv Jt.convex_Om Fi.lipG.continuous Fi.diff hK Fi.grad
  refine ⟨D, d1, d2, d3, d4, fun i X hX h0 ↦ ?_⟩
  -- the pieces of the strip
  have pc : ∀ k ≤ Jt.nM n i, ∀ X : ℝ², ‖X‖ < Rc + 1 → (Jt.LJ n b i k z).2 ≤
      ⟪(Jt.LJ n b i k z).1, X⟫ → ⟪(Jt.LJ n b i (k + 1) z).1, X⟫ ≤ (Jt.LJ n b i (k + 1) z).2 →
      |eu m (side M h₀ b i) (pJ P Λ h₀ X) 1| < Yk ∧ ((pr K F V g A r P s h₀ h₀).kG (h₀.z + P h₀)
      Λ H (eG M F V g A r m s (side M h₀ b i) (g' i)) X = Jt.GJ n b G' i k (z, X) ∧
      (pr K F V g A r P s h₀ h₀).kV (h₀.z + P h₀) Λ H U (eG M F V g A r m s (side M h₀ b i) (g' i))
      (eV M F V g A r m s (side M h₀ b i) (g' i) (v' i)) X = Jt.WJ n b G' W' i k (z, X)) ∧
      DifferentiableAt ℝ ((pr K F V g A r P s h₀ h₀).kG (h₀.z + P h₀) Λ H (eG M F V g A r m
      s (side M h₀ b i) (g' i))) X ∧ ContinuousAt (fderiv ℝ ((pr K F V g A r P s h₀ h₀).kG
      (h₀.z + P h₀) Λ H (eG M F V g A r m s (side M h₀ b i) (g' i)))) X := fun k hk X hX h1 h2 ↦ by
    rw [Jt.nM] at hk
    have key := fun k' (hk' : k' ≤ 2 * (2 * n i + 1)) ↦
        strip_piece hH hU (St i) (Sp i) (HS i) (hz i) (hR i) hk' hX
    unfold Jt.LJ at h1 h2
    unfold Jt.GJ Jt.WJ
    rcases Bool.eq_false_or_eq_true (b i) with hb | hb
    · simp only [hb, Bool.cond_true] at h1 h2 ⊢
      exact key k hk h1 h2
    · simp only [hb, Bool.cond_false] at h1 h2 ⊢
      have e1 : 2 * (2 * n i + 1) + 1 - (k + 1) = 2 * (2 * n i + 1) - k := by omega
      have e2 : 2 * (2 * n i + 1) + 1 - k = 2 * (2 * n i + 1) - k + 1 := by omega
      rw [e1] at h2
      rw [e2] at h1
      simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_left, neg_le_neg_iff] at h1 h2
      exact key _ (Nat.sub_le _ _) h2 h1
  -- the point on the side
  have hX' := hX
  rw [hT.closure_eq] at hX'
  obtain ⟨p1, p2, p3⟩ := hT.mem_side hX' h0
  obtain ⟨y, hy⟩ :
      ∃ y, y = Jt.al (Jt.cQ (Jt.nM n) (Jt.LJ n b) z) (Jt.ct (Jt.nM n) (Jt.LJ n b) z) i X := ⟨_, rfl⟩
  rw [← hy] at p1 p2 p3
  have hσ : ∀ k ≤ Jt.nM n i + 1, ⟪(Jt.LJ n b i k z).1, Jt.cQ (Jt.nM n) (Jt.LJ n b) z i⟫ +
      Jt.cσ (Jt.nM n) (Jt.LJ n b) z i k * ⟪(Jt.LJ n b i k z).1, Jt.ct (Jt.nM n) (Jt.LJ n b) z i⟫ =
      (Jt.LJ n b i k z).2 := fun k hk ↦ by
    rw [Jt.cσ, div_mul_cancel₀ _ (hl i k hk).ne', add_sub_cancel]
  -- the side is in the ball
  have hr : ∀ u, 0 ≤ u → u ≤ Jt.cl (Jt.nM n) (Jt.LJ n b) z i → ‖Jt.cQ (Jt.nM n) (Jt.LJ n b) z i +
      u • Jt.ct (Jt.nM n) (Jt.LJ n b) z i‖ < Rc + 1 := fun u u0 u1 ↦ by
    have l0 := hT.pos i
    have a1 := (convex_ball (0 : ℝ²) (Rc + 1)).add_smul_sub_mem (mem_ball_zero_iff.2 (hC i).1)
        (mem_ball_zero_iff.2 (hC (i + 1)).1)
        (t := u / Jt.cl (Jt.nM n) (Jt.LJ n b) z i) ⟨by positivity, (div_le_one l0).2 u1⟩
    rw [hT.step i, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ l0.ne', mem_ball_zero_iff]
      at a1
    exact a1
  obtain ⟨k, hk, -, -, k1, k2⟩ := hCu.between (hl i) hσ p2 p3
  obtain ⟨q1, q2, q3⟩ :=
    Fi.side hT hCu hs d1 d3 (hl i) hσ (fun k hk X hX h1 h2 ↦ (pc k hk X hX h1 h2).2) hr p2 p3
  have q4 := pc k hk _ (hr y p2 p3) k1 k2
  rw [← p1] at q1 q2 q3 q4
  obtain ⟨w1, w2⟩ := (HS i).cont (A := A) q4.1
  have cX : Aff.cX (h₀.z + P h₀) Λ (pJ P Λ h₀ X) = X := (Aff.cX_pt hΛ.ne' X).1
  obtain ⟨j1, j2, j3⟩ := Aff.j_congr (γ := pr K F V g A r P s h₀ h₀) (H := H) (U := U)
      (O := h₀.z + P h₀) (Λ := Λ) (z := pJ P Λ h₀ X) (f := Gf) (w := Vf) (D := D) (f' :=
      (pr K F V g A r P s h₀ h₀).kG (h₀.z + P h₀) Λ H (eG M F V g A r m s (side M h₀ b i) (g' i)))
      (w' := (pr K F V g A r P s h₀ h₀).kV (h₀.z + P h₀) Λ H U (eG M F V g A r m s
      (side M h₀ b i) (g' i)) (eV M F V g A r m s (side M h₀ b i) (g' i) (v' i))) (D' := fderiv ℝ
      ((pr K F V g A r P s h₀ h₀).kG (h₀.z + P h₀) Λ H (eG M F V g A r m s (side M h₀ b i) (g' i))))
      (by rw [cX]; exact q1) (by rw [cX]; exact q2) (by rw [cX]; exact q3)
  obtain ⟨i1, i2⟩ := Aff.j_k (γ := pr K F V g A r P s h₀ h₀) (O := h₀.z + P h₀)
      hΛ.ne' hH.ne' hU.ne' (eG M F V g A r m s (side M h₀ b i) (g' i))
      (eV M F V g A r m s (side M h₀ b i) (g' i) (v' i)) (pJ P Λ h₀ X)
  exact ⟨q4.1, j1.trans i1, j2.trans i2, j3.trans (Aff.jD_k hΛ.ne' hH.ne' w1.self_of_nhds)⟩

end

end Dyadic.Dart

end Confinement
