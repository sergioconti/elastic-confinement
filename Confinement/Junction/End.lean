/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Corner

/-!
# The ends of a strip

[CM], Lemma 7.1, (H1): on the outermost ruling a strip agrees to first order with the affine pair of
the site. The strip is continued by the piece with density zero. This piece touches the strip to
first order, and it is equal to the affine pair on an open set.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Jt

/-- Two pairs agree to first order. -/
def First (g : ℝ² → ℝ) (w : ℝ² → ℝ²) (p : ℝ² → ℝ) (u : ℝ² → ℝ²) (X : ℝ²) : Prop :=
  g X = p X ∧ w X = u X ∧ fderiv ℝ g X = fderiv ℝ p X ∧ fderiv ℝ w X = fderiv ℝ u X

lemma First.trans {g p f : ℝ² → ℝ} {w u v : ℝ² → ℝ²} {X : ℝ²}
    (h : First g w p u X) (h' : First p u f v X) : First g w f v X :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

lemma First.symm {g p : ℝ² → ℝ} {w u : ℝ² → ℝ²} {X : ℝ²} (h : First g w p u X) : First p u g w X :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Agreement in other coordinates `ξ` is enough. -/
lemma agree_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ² → E}
    {ξ : ℝ² → ℝ²} {ξ' : ℝ² →L[ℝ] ℝ²} {U : Set ℝ²} {q : ℝ²} (hU : Wedge q U)
    (h : ∀ y ∈ U, f (ξ y) = f' (ξ y)) (hξ : HasFDerivAt ξ ξ' q) (hs : Function.Surjective ξ')
    (hf : DifferentiableAt ℝ f (ξ q)) (hf' : DifferentiableAt ℝ f' (ξ q)) :
    f (ξ q) = f' (ξ q) ∧ fderiv ℝ f (ξ q) = fderiv ℝ f' (ξ q) := by
  have d1 : HasFDerivAt (fun y ↦ f (ξ y)) ((fderiv ℝ f (ξ q)).comp ξ') q := hf.hasFDerivAt.comp q hξ
  have d2 : HasFDerivAt (fun y ↦ f' (ξ y)) ((fderiv ℝ f' (ξ q)).comp ξ') q :=
    hf'.hasFDerivAt.comp q hξ
  obtain ⟨h1, h2⟩ := agree hU.1 hU.2.1 hU.2.2 h d1.differentiableAt d2.differentiableAt
  refine ⟨h1, ?_⟩
  rw [d1.fderiv, d2.fderiv] at h2
  ext d
  obtain ⟨d', rfl⟩ := hs d
  exact congrArg (fun A : ℝ² →L[ℝ] E ↦ A d') h2

end Jt

lemma Aff.diff (γ : Aff) : Differentiable ℝ γ.g ∧ Differentiable ℝ γ.v := by
  have hi : Differentiable ℝ fun y ↦ ⟪γ.p, y⟫ := (innerSL ℝ γ.p).differentiable
  have hJ : Differentiable ℝ fun y ↦ J y := by
    have : (fun y ↦ J y) = fun y ↦ Jt.unL (J (e 0)) y := funext fun y ↦ by
      rw [Jt.unL_apply]
      ext i
      fin_cases i <;> simp [un, J, e]
    rw [this]
    exact (Jt.unL (J (e 0))).differentiable
  have hJ' : Differentiable ℝ fun y ↦ γ.ω • J y := hJ.const_smul γ.ω
  exact ⟨hi.const_add _, ((hi.smul_const _).const_add _).add hJ'⟩

namespace Jn

/-- The inverse of `lJ`. -/
noncomputable def ptX (z : ZS) (p : ℝ²) : ℝ² :=
  un z.2.1 ((z.1 * (1 + z.2.2.2.2.1.1)) • (p - z.2.2.2.2.1.2.2 • e 0))

lemma ptX_lJ {z : ZS} (hz : Reg z) (ht : ‖z.2.1‖ = 1) (X : ℝ²) : ptX z (lJ (z, X)) = X := by
  have h : z.1 * (1 + z.2.2.2.2.1.1) ≠ 0 := mul_ne_zero hz.1 hz.2
  rw [ptX, lJ, loc, add_sub_cancel_right, smul_inv_smul₀ h, un_fr ht]

lemma lJ_ptX {z : ZS} (hz : Reg z) (ht : ‖z.2.1‖ = 1) (p : ℝ²) : lJ (z, ptX z p) = p := by
  have h : z.1 * (1 + z.2.2.2.2.1.1) ≠ 0 := mul_ne_zero hz.1 hz.2
  rw [ptX, lJ, loc, fr_un ht, inv_smul_smul₀ h, sub_add_cancel]

lemma ptX_deriv (z : ZS) (p : ℝ²) : HasFDerivAt (ptX z)
    ((Jt.unL z.2.1).comp ((z.1 * (1 + z.2.2.2.2.1.1)) • ContinuousLinearMap.id ℝ ℝ²)) p := by
  have h1 : HasFDerivAt (fun p ↦ (z.1 * (1 + z.2.2.2.2.1.1)) • (p - z.2.2.2.2.1.2.2 • e 0))
      ((z.1 * (1 + z.2.2.2.2.1.1)) • ContinuousLinearMap.id ℝ ℝ²) p :=
    (((hasFDerivAt_id p).sub_const (z.2.2.2.2.1.2.2 • e 0)).const_smul
      (z.1 * (1 + z.2.2.2.2.1.1))).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  refine ((Jt.unL z.2.1).hasFDerivAt.comp p h1).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  simp only [Function.comp_apply, Jt.unL_apply, ptX]

variable {S' b c b' : ℝ} {ψ₀ : ℝ → ℝ} {K : Set ℝ²} {ρ r ρ' r' : ℝ} {Gk Go : Pc.Th × ℝ² → ℝ}
  {Wk Wo : Pc.Th × ℝ² → ℝ²}

/-- **The end of a strip.** Here `(Gk, Wk)` is the last piece, and `(Go, Wo)` the piece outside,
with density zero. The set `U` is outside of the strip, in the coordinates on the rulings. -/
theorem end_first (H : LB ψ₀) (F : Pc.IsPiece S' b c ψ₀ K ρ r Gk Wk)
    (Fo : Pc.IsPiece S' b' 0 ψ₀ K ρ' r' Go Wo) {z : ZS} (hz : Reg z)
    (ht : ‖z.2.1‖ = 1) (h1 : z.2.2.2.1 ∈ ball (0 : Pc.Th) ρ)
    (h2 : z.2.2.2.1 ∈ ball (0 : Pc.Th) ρ') {q : ℝ²} (hq : q ∈ K) (s1 : Pc.Same b c ψ₀ (q 0))
    (s2 : Pc.Same b' 0 ψ₀ (q 0)) {U : Set ℝ²} (hU : Jt.Wedge q U) {γ : Aff} (h : ∀ y ∈ U,
    ∀ X, lJ (z, X) = Pc.pt S' b' 0 ψ₀ z.2.2.2.1 y → gJ Go (z, X) = γ.g X ∧ wJ Go Wo (z, X) = γ.v X)
    {X : ℝ²} (hX : lJ (z, X) = Pc.pt S' b c ψ₀ z.2.2.2.1 q) :
    Jt.First (fun y ↦ gJ Gk (z, y)) (fun y ↦ wJ Gk Wk (z, y)) γ.g γ.v X := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := Pc.contact H F Fo h1 h2 hq s1 s2
  have m1 := F.mem _ h1 _ hq
  have m2 := Fo.mem _ h2 _ hq
  simp only at m1 m2
  rw [← c0] at m2
  rw [← hX] at c1 c2 c3 c4 m1 m2
  have o : ∀ ρ r : ℝ, IsOpen (ball (0 : Pc.Th) ρ ×ˢ thickening r K) :=
    fun ρ r ↦ isOpen_ball.prod isOpen_thickening
  have dG := part (o _ _) Fo.smooth_G ⟨h2, m2⟩
  have dW := part (o _ _) Fo.smooth_V ⟨h2, m2⟩
  have k1 : Jt.First (fun y ↦ gJ Gk (z, y)) (fun y ↦ wJ Gk Wk (z, y))
      (fun y ↦ gJ Go (z, y)) (fun y ↦ wJ Go Wo (z, y)) X :=
    contactJ (part (o _ _) F.smooth_G ⟨h1, m1⟩) (part (o _ _) F.smooth_V ⟨h1, m1⟩) dG dW c1 c2 c3 c4
  refine k1.trans ?_
  -- the coordinates on the rulings
  obtain ⟨a1, a2⟩ := derivJ dG.hasFDerivAt dW.hasFDerivAt
  obtain ⟨b1, b2⟩ := γ.diff
  have hp : z.1 * (1 + z.2.2.2.2.1.1) ≠ 0 := mul_ne_zero hz.1 hz.2
  have dp : DifferentiableAt ℝ (fun y ↦ Pc.pt S' b' 0 ψ₀ z.2.2.2.1 y) q :=
    (((Pc.smooth_pt (a := S') (b := b') (c := 0) H).comp
      (contDiff_prodMk_right z.2.2.2.1)).differentiable (by simp)).differentiableAt
  have hξ := (ptX_deriv z (Pc.pt S' b' 0 ψ₀ z.2.2.2.1 q)).comp q dp.hasFDerivAt
  have e : ptX z (Pc.pt S' b' 0 ψ₀ z.2.2.2.1 q) = X := by rw [← c0, ← hX, ptX_lJ hz ht]
  have hs : Function.Surjective (((Jt.unL z.2.1).comp ((z.1 * (1 + z.2.2.2.2.1.1)) •
      ContinuousLinearMap.id ℝ ℝ²)).comp (fderiv ℝ (fun y ↦ Pc.pt S' b' 0 ψ₀ z.2.2.2.1 y) q)) :=
    fun d ↦ by
    obtain ⟨d', hd'⟩ := (Fo.der _ h2 _ hq).1 ((z.1 * (1 + z.2.2.2.2.1.1))⁻¹ • fr z.2.1 d)
    refine ⟨d', ?_⟩
    simp only at hd'
    rw [ContinuousLinearMap.comp_apply, hd', ContinuousLinearMap.comp_apply, Jt.unL_apply]
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    rw [smul_inv_smul₀ hp, un_fr ht]
  have val : ∀ y ∈ U, gJ Go (z, ptX z (Pc.pt S' b' 0 ψ₀ z.2.2.2.1 y)) =
      γ.g (ptX z (Pc.pt S' b' 0 ψ₀ z.2.2.2.1 y)) ∧ wJ Go Wo
      (z, ptX z (Pc.pt S' b' 0 ψ₀ z.2.2.2.1 y)) = γ.v (ptX z (Pc.pt S' b' 0 ψ₀ z.2.2.2.1 y)) :=
    fun y hy ↦ h y hy _ (lJ_ptX hz ht _)
  obtain ⟨g1, g2⟩ := Jt.agree_comp (f := fun y ↦ gJ Go (z, y)) (f' := γ.g) (ξ :=
      ptX z ∘ fun y ↦ Pc.pt S' b' 0 ψ₀ z.2.2.2.1 y) hU (fun y hy ↦ (val y hy).1) hξ hs
      (by rw [Function.comp_apply, e]; exact a1.differentiableAt) (b1 _)
  obtain ⟨g3, g4⟩ := Jt.agree_comp (f := fun y ↦ wJ Go Wo (z, y)) (f' := γ.v) (ξ :=
      ptX z ∘ fun y ↦ Pc.pt S' b' 0 ψ₀ z.2.2.2.1 y) hU (fun y hy ↦ (val y hy).2) hξ hs
      (by rw [Function.comp_apply, e]; exact a2.differentiableAt) (b2 _)
  rw [Function.comp_apply, e] at g1 g2 g3 g4
  exact ⟨g1, g3, g2, g4⟩

end Jn

end Confinement
