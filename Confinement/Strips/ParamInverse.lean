/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The inverse of a smooth family of maps

If `Ψ (θ, q)` is smooth and `Ψ (0, q) = q`, then for small `θ` the maps `Ψ (θ, ·)` are invertible
close to a given compact set, and the inverse is a smooth function of both variables.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace Confinement

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace U] [CompleteSpace X] in
/-- The derivative with respect to the point. -/
lemma fderiv_right {Ψ : U × X → X} (hΨ : ContDiff ℝ ∞ Ψ) (θ : U) (q d : X) :
    fderiv ℝ (fun y ↦ Ψ (θ, y)) q d = fderiv ℝ Ψ (θ, q) (0, d) := by
  have h1 : HasFDerivAt (fun y : X ↦ (θ, y)) (ContinuousLinearMap.inr ℝ U X) q :=
    hasFDerivAt_prodMk_right θ q
  have h2 := ((hΨ.differentiable (by simp)) (θ, q)).hasFDerivAt.comp q h1
  rw [show (fun y ↦ Ψ (θ, y)) = Ψ ∘ fun y ↦ (θ, y) from rfl, h2.fderiv]
  simp

theorem param_inverse {Ψ : U × X → X} (hΨ : ContDiff ℝ ∞ Ψ) (h0 : ∀ q, Ψ (0, q) = q)
    {K : Set X} (hK : IsCompact K) : ∃ (r : ℝ) (χ : U × X → X), 0 < r ∧
    ContDiffOn ℝ ∞ χ (ball 0 r ×ˢ thickening r K) ∧ (∀ θ ∈ ball (0 : U) r, ∀ p ∈ thickening r K,
    Ψ (θ, χ (θ, p)) = p ∧ Function.Surjective (fderiv ℝ (fun y ↦ Ψ (θ, y)) (χ (θ, p)))) ∧
    (∀ p ∈ thickening r K, χ (0, p) = p) ∧
    ∀ θ ∈ ball (0 : U) r, ∀ q ∈ thickening r K, χ (θ, Ψ (θ, q)) = q := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : U × X → U × X, Φ = fun x ↦ (x.1, Ψ x) := ⟨_, rfl⟩
  have sΦ : ContDiff ℝ ∞ Φ := by rw [hΦ]; exact contDiff_fst.prodMk hΨ
  have dΦ : ∀ x d, fderiv ℝ Φ x d = (d.1, fderiv ℝ Ψ x d) := fun x d ↦ by
    have : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ U X).prod (fderiv ℝ Ψ x)) x := by
      rw [hΦ]
      exact hasFDerivAt_fst.prodMk ((hΨ.differentiable (by simp)) x).hasFDerivAt
    rw [this.fderiv]
    rfl
  obtain ⟨G, hG⟩ : ∃ G : Set (U × X),
      G = {x | fderiv ℝ Φ x ∈ range (ContinuousLinearEquiv.toContinuousLinearMap (σ₁₂ :=
      RingHom.id ℝ) (M₁ := U × X) (M₂ := U × X))} := ⟨_, rfl⟩
  have oG : IsOpen G := by
    rw [hG]
    exact (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := U × X) (F := U × X)).preimage
        (sΦ.continuous_fderiv (by simp))
  obtain ⟨S, hS⟩ : ∃ S : Set (U × X), S = {0} ×ˢ K := ⟨_, rfl⟩
  have cS : IsCompact S := hS ▸ isCompact_singleton.prod hK
  have SG : S ⊆ G := by
    rintro ⟨θ, q⟩ hx
    rw [hS] at hx
    obtain ⟨rfl : θ = 0, -⟩ := hx
    have e1 : ∀ d : X, fderiv ℝ Ψ (0, q) (0, d) = d := fun d ↦ by
      rw [← fderiv_right hΨ, show (fun y : X ↦ Ψ (0, y)) = id from funext h0, fderiv_id]
      rfl
    have e2 : ∀ d : U × X, fderiv ℝ Ψ (0, q) d = fderiv ℝ Ψ (0, q) (d.1, 0) + d.2 := fun d ↦ by
      conv_lhs => rw [show d = (d.1, 0) + (0, d.2) by simp, map_add, e1]
    rw [hG]
    refine ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ Φ (0, q))
      ((ContinuousLinearMap.fst ℝ U X).prod (ContinuousLinearMap.snd ℝ U X - (fderiv ℝ Ψ
      (0, q)).comp ((ContinuousLinearMap.inl ℝ U X).comp (ContinuousLinearMap.fst ℝ U X))))
      (fun d ↦ ?_) (fun d ↦ ?_), rfl⟩
    · rw [dΦ, e2 d]
      ext <;> simp
    · rw [dΦ]
      refine Prod.ext rfl ?_
      rw [e2]
      simp
  have loc : ∀ x ∈ G, ∃ e : (U × X) ≃L[ℝ] (U × X), HasFDerivAt Φ (e : (U × X) →L[ℝ] (U × X)) x :=
    fun x hx ↦ by
    rw [hG] at hx
    obtain ⟨e, he⟩ := hx
    exact ⟨e, he ▸ ((sΦ.differentiable (by simp)) x).hasFDerivAt⟩
  have iS : InjOn Φ S := by
    rintro ⟨θ, q⟩ hx ⟨θ', q'⟩ hx' h
    rw [hS] at hx hx'
    obtain ⟨rfl : θ = 0, -⟩ := hx
    obtain ⟨rfl : θ' = 0, -⟩ := hx'
    rw [hΦ] at h
    simpa [h0] using h
  obtain ⟨t, ht, it⟩ :=
    iS.exists_mem_nhdsSet cS (fun x _ ↦ sΦ.continuous.continuousAt) fun x hx ↦ by
    obtain ⟨e, he⟩ := loc x (SG hx)
    have := sΦ.contDiffAt.hasStrictFDerivAt he (by simp)
    exact ⟨_,
      (this.toOpenPartialHomeomorph Φ).open_source.mem_nhds this.mem_toOpenPartialHomeomorph_source,
      (this.toOpenPartialHomeomorph Φ).injOn⟩
  obtain ⟨V, oV, SV, Vt⟩ := mem_nhdsSet_iff_exists.1 (Filter.inter_mem ht (oG.mem_nhdsSet.2 SG))
  have iV : InjOn Φ V := it.mono fun x hx ↦ (Vt hx).1
  have inv : ∀ x ∈ V, ∃ g : U × X → U × X,
      ContDiffAt ℝ ∞ g (Φ x) ∧ (∀ᶠ y in 𝓝 (Φ x), g y ∈ V ∧ Φ (g y) = y) := fun x hx ↦ by
    obtain ⟨e, he⟩ := loc x (Vt hx).2
    have hs := sΦ.contDiffAt.hasStrictFDerivAt he (by simp)
    refine ⟨(sΦ.contDiffAt (x := x)).localInverse he (by simp),
        (sΦ.contDiffAt (x := x)).to_localInverse he (by simp), ?_⟩
    refine Filter.Eventually.and ?_ hs.eventually_right_inverse
    have h1 : ContinuousAt (hs.localInverse Φ e x) (Φ x) := hs.localInverse_continuousAt
    have h2 : hs.localInverse Φ e x (Φ x) = x := hs.localInverse_apply_image
    exact h1.eventually (by rw [h2]; exact oV.mem_nhds hx)
  obtain ⟨W, hW⟩ : ∃ W, W = Φ '' V := ⟨_, rfl⟩
  have oW : IsOpen W := by
    rw [hW, isOpen_iff_mem_nhds]
    rintro - ⟨x, hx, rfl⟩
    obtain ⟨g, -, hg⟩ := inv x hx
    filter_upwards [hg] with y hy
    exact ⟨g y, hy.1, hy.2⟩
  have Φ0 : ∀ q, Φ (0, q) = (0, q) := fun q ↦ by rw [hΦ]; simp only [h0]
  have SW : S ⊆ W := by
    rintro ⟨θ, q⟩ hx
    have hx' := hx
    rw [hS] at hx
    obtain ⟨rfl : θ = 0, -⟩ := hx
    rw [hW]
    exact ⟨(0, q), SV hx', Φ0 q⟩
  obtain ⟨ρ, hρ, hρ'⟩ := cS.exists_thickening_subset_open (oW.inter oV) (subset_inter SW SV)
  have sub : ∀ θ ∈ ball (0 : U) ρ, ∀ q ∈ thickening ρ K, (θ, q) ∈ W ∩ V := fun θ hθ q hq ↦ by
    refine hρ' ?_
    obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 hq
    rw [hS]
    exact mem_thickening_iff.2 ⟨(0, z), ⟨rfl, hz⟩, max_lt hθ hd⟩
  obtain ⟨g, hg⟩ : ∃ g : U × X → U × X, ∀ y ∈ W, g y ∈ V ∧ Φ (g y) = y := by
    classical
    have : ∀ y, ∃ x, y ∈ W → x ∈ V ∧ Φ x = y := fun y ↦ by
      by_cases hy : y ∈ W
      · rw [hW] at hy
        obtain ⟨x, hx⟩ := hy
        exact ⟨x, fun _ ↦ hx⟩
      · exact ⟨y, fun h ↦ absurd h hy⟩
    choose g hg using this
    exact ⟨g, hg⟩
  have g1 : ∀ y ∈ W, (g y).1 = y.1 ∧ Ψ (g y) = y.2 := fun y hy ↦ by
    have := (hg y hy).2
    rw [hΦ] at this
    exact Prod.ext_iff.1 this
  have g2 : ∀ y ∈ W, (y.1, (g y).2) = g y := fun y hy ↦ Prod.ext (g1 y hy).1.symm rfl
  have g3 : ∀ x ∈ V, g (Φ x) = x := fun x hx ↦ by
    have hy : Φ x ∈ W := hW ▸ ⟨x, hx, rfl⟩
    exact iV (hg _ hy).1 hx (hg _ hy).2
  refine ⟨ρ, fun y ↦ (g y).2, hρ, fun y hy ↦ ?_, fun θ hθ p hp ↦ ?_, fun p hp ↦ ?_,
    fun θ hθ q hq ↦ ?_⟩
  · have hyW := (sub y.1 hy.1 y.2 hy.2).1
    have hyW' := hyW
    rw [hW] at hyW
    obtain ⟨x, hx, hxy : Φ x = y⟩ := hyW
    obtain ⟨f, f1, f2⟩ := inv x hx
    rw [hxy] at f1 f2
    refine (contDiffAt_snd.comp y (f1.congr_of_eventuallyEq ?_)).contDiffWithinAt
    filter_upwards [f2, oW.mem_nhds hyW'] with w hw hw'
    exact iV (hg w hw').1 hw.1 ((hg w hw').2.trans hw.2.symm)
  · have hy := (sub θ hθ p hp).1
    have e := g2 _ hy
    change (θ, (g (θ, p)).2) = g (θ, p) at e
    refine ⟨by rw [e]; exact (g1 _ hy).2, fun d ↦ ?_⟩
    obtain ⟨A, hA⟩ := loc _ (Vt (hg _ hy).1).2
    have hs := A.surjective (0, d)
    obtain ⟨w, hw⟩ := hs
    have hw' : fderiv ℝ Φ (g (θ, p)) w = (0, d) := by rw [hA.fderiv]; exact hw
    rw [dΦ] at hw'
    refine ⟨w.2, ?_⟩
    rw [fderiv_right hΨ, e]
    have h1 : w.1 = 0 := congrArg Prod.fst hw'
    rw [← h1]
    exact congrArg Prod.snd hw'
  · have := g3 (0, p) (sub 0 (mem_ball_self hρ) p hp).2
    rw [Φ0] at this
    exact congrArg Prod.snd this
  · have := g3 (θ, q) (sub θ hθ q hq).2
    rw [hΦ] at this
    exact congrArg Prod.snd this

end Confinement
