/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Local
import Confinement.Strips.ParamInverse
import Confinement.Strips.Jet

/-!
# Smooth families of exact pairs

A pair is given in parametric form: the point `Ψ (θ, q)`, the scalar `g (θ, q)` and the vector
`v (θ, q)` are smooth functions of the parameters `θ` and of `q ∈ ℝ²`, and `Ψ (0, ·)` is the
identity. Then for small `θ` the scalar and the vector are smooth functions of `θ` and of the point,
close to a given compact set.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar `G` and the vector `V` as functions of the parameters and of the point, for the
parameters in a ball and for points close to `K`. -/
structure Field (Ψ : E × ℝ² → ℝ²) (g : E × ℝ² → ℝ) (v : E × ℝ² → ℝ²) (K : Set ℝ²) (ρ r : ℝ)
    (G : E × ℝ² → ℝ) (V : E × ℝ² → ℝ²) : Prop where
  hρ : 0 < ρ
  hr : 0 < r
  /-- smooth dependence on the parameters and on the point -/
  smooth_G : ContDiffOn ℝ ∞ G (ball 0 ρ ×ˢ thickening r K)
  smooth_V : ContDiffOn ℝ ∞ V (ball 0 ρ ×ˢ thickening r K)
  exact : ∀ θ ∈ ball (0 : E) ρ, ∀ p ∈ thickening r K,
    ∀ d, qs (fun x ↦ G (θ, x)) (comps fun x ↦ V (θ, x)) p d = 0
  ref : ∀ p ∈ thickening r K, G (0, p) = g (0, p) ∧ V (0, p) = v (0, p)
  mem : ∀ θ ∈ ball (0 : E) ρ, ∀ q ∈ K, Ψ (θ, q) ∈ thickening r K
  val : ∀ θ ∈ ball (0 : E) ρ, ∀ q ∈ K, G (θ, Ψ (θ, q)) = g (θ, q) ∧ V (θ, Ψ (θ, q)) = v (θ, q)
  /-- the gradients -/
  der : ∀ θ ∈ ball (0 : E) ρ, ∀ q ∈ K, Function.Surjective (fderiv ℝ (fun y ↦ Ψ (θ, y)) q) ∧
    ∀ d, fderiv ℝ (fun x ↦ G (θ, x)) (Ψ (θ, q)) (fderiv ℝ (fun y ↦ Ψ (θ, y)) q d) =
    fderiv ℝ (fun y ↦ g (θ, y)) q d ∧ fderiv ℝ (fun x ↦ V (θ, x)) (Ψ (θ, q))
    (fderiv ℝ (fun y ↦ Ψ (θ, y)) q d) = fderiv ℝ (fun y ↦ v (θ, y)) q d
  /-- the first coordinate of the point is increasing in the first variable -/
  mono : ∀ θ ∈ ball (0 : E) ρ, ∀ q ∈ K, 0 < fderiv ℝ (fun y ↦ Ψ (θ, y)) q (e 0) 0

/-- The radius for the parameters. -/
lemma field_radius {Ψ : E × ℝ² → ℝ²} (hΨ : ContDiff ℝ ∞ Ψ) (h0 : ∀ q, Ψ (0, q) = q) {K : Set ℝ²}
    (hK : IsCompact K) {r : ℝ} (hr : 0 < r) : ∃ s, 0 < s ∧ ∀ θ ∈ ball (0 : E) s, ∀ q ∈ K,
    Ψ (θ, q) ∈ thickening r K ∧ 0 < fderiv ℝ (fun y ↦ Ψ (θ, y)) q (e 0) 0 := by
  obtain ⟨f, hf⟩ : ∃ f : E × ℝ² → ℝ, f = fun x ↦ fderiv ℝ Ψ x (0, e 0) 0 := ⟨_, rfl⟩
  have cf : Continuous f := by
    rw [hf]
    exact (co 0).continuous.comp ((hΨ.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨W, hW⟩ : ∃ W : Set (E × ℝ²), W = Ψ ⁻¹' thickening r K ∩ f ⁻¹' Ioi 0 := ⟨_, rfl⟩
  have oW : IsOpen W :=
    hW ▸ (isOpen_thickening.preimage hΨ.continuous).inter (isOpen_Ioi.preimage cf)
  have ef : ∀ θ q, f (θ, q) = fderiv ℝ (fun y ↦ Ψ (θ, y)) q (e 0) 0 :=
    fun θ q ↦ by rw [hf, fderiv_right hΨ]
  have sW : ({0} : Set E) ×ˢ K ⊆ W := by
    rintro ⟨θ, q⟩ ⟨h, hq⟩
    obtain rfl : θ = 0 := h
    rw [hW]
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, h0]
      exact self_subset_thickening hr K hq
    · rw [mem_preimage, ef, show (fun y ↦ Ψ (0, y)) = id from funext h0, fderiv_id]
      simp [e]
  obtain ⟨s, hs, hs'⟩ := (isCompact_singleton.prod hK).exists_thickening_subset_open oW sW
  refine ⟨s, hs, fun θ hθ q hq ↦ ?_⟩
  have h : (θ, q) ∈ W :=
    hs' (mem_thickening_iff.2 ⟨(0, q), ⟨rfl, hq⟩, max_lt hθ (by simpa using hs)⟩)
  rw [hW] at h
  exact ⟨h.1, ef θ q ▸ h.2⟩

lemma diff_right {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × ℝ² → F}
    (hf : ContDiff ℝ ∞ f) (θ : E) (q : ℝ²) : DifferentiableAt ℝ (fun y ↦ f (θ, y)) q :=
  DifferentiableAt.comp (g := f) q ((hf.differentiable (by simp)) (θ, q))
    (hasFDerivAt_prodMk_right θ q).differentiableAt

lemma diff_right_on {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E × ℝ² → F} {ρ r : ℝ} {K : Set ℝ²}
    (hf : ContDiffOn ℝ ∞ f (ball 0 ρ ×ˢ thickening r K)) {θ : E} (hθ : θ ∈ ball (0 : E) ρ) {p : ℝ²}
    (hp : p ∈ thickening r K) : DifferentiableAt ℝ (fun x ↦ f (θ, x)) p := by
  have hm : ball (0 : E) ρ ×ˢ thickening r K ∈ 𝓝 (θ, p) :=
    prod_mem_nhds (isOpen_ball.mem_nhds hθ) (isOpen_thickening.mem_nhds hp)
  have h1 : DifferentiableAt ℝ f (θ, p) := (hf.contDiffAt hm).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun x : ℝ² ↦ (θ, x)) p :=
    (hasFDerivAt_prodMk_right θ p).differentiableAt
  exact DifferentiableAt.comp (g := f) p h1 h2

theorem exists_field [CompleteSpace E] {Ψ : E × ℝ² → ℝ²} {g : E × ℝ² → ℝ} {v : E × ℝ² → ℝ²}
    (hΨ : ContDiff ℝ ∞ Ψ) (hg : ContDiff ℝ ∞ g) (hv : ContDiff ℝ ∞ v) (h0 : ∀ q, Ψ (0, q) = q)
    (form : ∀ θ q d, fderiv ℝ (fun y ↦ v (θ, y)) q d 0 * fderiv ℝ (fun y ↦ Ψ (θ, y)) q d 0 +
    fderiv ℝ (fun y ↦ v (θ, y)) q d 1 * fderiv ℝ (fun y ↦ Ψ (θ, y)) q d 1 -
    fderiv ℝ (fun y ↦ g (θ, y)) q d ^ 2 = 0)
    {K : Set ℝ²} (hK : IsCompact K) : ∃ ρ r G V, Field Ψ g v K ρ r G V := by
  obtain ⟨r, χ, hr, h1, h2, h3, h4⟩ := param_inverse hΨ h0 hK
  obtain ⟨s, hs, hs'⟩ := field_radius hΨ h0 hK hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min r s := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min hr hs
  have hb : ball (0 : E) ρ ⊆ ball 0 r := ball_subset_ball (hρ ▸ min_le_left _ _)
  have hW : ∀ θ ∈ ball (0 : E) ρ, ∀ q ∈ K,
      Ψ (θ, q) ∈ thickening r K ∧ 0 < fderiv ℝ (fun y ↦ Ψ (θ, y)) q (e 0) 0 :=
    fun θ hθ ↦ hs' θ (ball_subset_ball (hρ ▸ min_le_right _ _) hθ)
  have sχ : ContDiffOn ℝ ∞ (fun x : E × ℝ² ↦ (x.1, χ x)) (ball 0 ρ ×ˢ thickening r K) :=
    contDiff_fst.contDiffOn.prodMk (h1.mono (prod_mono hb subset_rfl))
  have dsl : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × ℝ² → F},
      ContDiffOn ℝ ∞ f (ball 0 ρ ×ˢ thickening r K) → ∀ θ ∈ ball (0 : E) ρ, ∀ p ∈ thickening r K,
      DifferentiableAt ℝ (fun x ↦ f (θ, x)) p := fun hf θ hθ p hp ↦ diff_right_on hf hθ hp
  have KK := self_subset_thickening hr K
  -- the inverse has the inverse derivative
  have key : ∀ θ ∈ ball (0 : E) ρ, ∀ p ∈ thickening r K, ∀ {F : Type} [NormedAddCommGroup F]
      [NormedSpace ℝ F] {f : E × ℝ² → F}, ContDiff ℝ ∞ f → ∀ d, fderiv ℝ (fun x ↦ f (θ, χ (θ, x))) p
      (fderiv ℝ (fun y ↦ Ψ (θ, y)) (χ (θ, p)) d) = fderiv ℝ (fun y ↦ f (θ, y)) (χ (θ, p)) d := by
    intro θ hθ p hp F _ _ f hf d
    obtain ⟨-, e2⟩ := h2 θ (hb hθ) p hp
    have h6 : DifferentiableAt ℝ (fun x ↦ χ (θ, x)) p := (dsl sχ θ hθ p hp).snd
    have h7 : HasFDerivAt (fun x ↦ Ψ (θ, χ (θ, x)))
        ((fderiv ℝ (fun y ↦ Ψ (θ, y)) (χ (θ, p))).comp (fderiv ℝ (fun x ↦ χ (θ, x)) p)) p :=
      HasFDerivAt.comp (g := fun y ↦ Ψ (θ, y)) p (diff_right hΨ θ _).hasFDerivAt h6.hasFDerivAt
    have h8 : HasFDerivAt (fun x ↦ Ψ (θ, χ (θ, x))) (ContinuousLinearMap.id ℝ ℝ²) p := by
      refine (hasFDerivAt_id p).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_thickening.mem_nhds hp] with y hy
      exact (h2 θ (hb hθ) y hy).1
    have h9 : ∀ w, fderiv ℝ (fun y ↦ Ψ (θ, y)) (χ (θ, p)) (fderiv ℝ (fun x ↦ χ (θ, x)) p w) = w :=
      fun w ↦ congrArg (fun A : ℝ² →L[ℝ] ℝ² ↦ A w) (h7.unique h8)
    have inj : Function.Injective (fderiv ℝ (fun y ↦ Ψ (θ, y)) (χ (θ, p))) :=
      (LinearMap.injective_iff_surjective (f :=
        (fderiv ℝ (fun y ↦ Ψ (θ, y)) (χ (θ, p))).toLinearMap)).2 e2
    have h11 : HasFDerivAt (fun x ↦ f (θ, χ (θ, x)))
        ((fderiv ℝ (fun y ↦ f (θ, y)) (χ (θ, p))).comp (fderiv ℝ (fun x ↦ χ (θ, x)) p)) p :=
      HasFDerivAt.comp (g := fun y ↦ f (θ, y)) p (diff_right hf θ _).hasFDerivAt h6.hasFDerivAt
    rw [h11.fderiv]
    exact congrArg _ (inj (h9 _))
  have back : ∀ θ ∈ ball (0 : E) ρ, ∀ q ∈ K, χ (θ, Ψ (θ, q)) = q :=
    fun θ hθ q hq ↦ h4 θ (hb hθ) q (KK hq)
  refine ⟨ρ, r, fun x ↦ g (x.1, χ x), fun x ↦ v (x.1, χ x), hρ0, hr, hg.comp_contDiffOn sχ,
    hv.comp_contDiffOn sχ, fun θ hθ p hp d ↦ ?_, fun p hp ↦ ?_, fun θ hθ q hq ↦ (hW θ hθ q hq).1,
    fun θ hθ q hq ↦ ?_, fun θ hθ q hq ↦ ⟨?_, fun d ↦ ?_⟩, fun θ hθ q hq ↦ (hW θ hθ q hq).2⟩
  · obtain ⟨d', rfl⟩ := (h2 θ (hb hθ) p hp).2 d
    have e1 : HasFDerivAt (fun x ↦ Ψ (θ, χ (θ, x))) (ContinuousLinearMap.id ℝ ℝ²) p := by
      refine (hasFDerivAt_id p).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_thickening.mem_nhds hp] with y hy
      exact (h2 θ (hb hθ) y hy).1
    have k3 : ∀ j d, fderiv ℝ (comps (fun x ↦ v (θ, χ (θ, x))) j) p d =
        fderiv ℝ (fun x ↦ v (θ, χ (θ, x))) p d j := fun j d ↦ by
      have h := (dsl (hv.comp_contDiffOn sχ) θ hθ p hp).hasFDerivAt
      have : HasFDerivAt (comps (fun x ↦ v (θ, χ (θ, x))) j)
          ((co j).comp (fderiv ℝ (fun x ↦ v (θ, χ (θ, x))) p)) p := (co j).hasFDerivAt.comp p h
      rw [this.fderiv]
      rfl
    have := form θ (χ (θ, p)) d'
    rw [qs, k3, k3, key θ hθ p hp hv, key θ hθ p hp hg]
    exact this
  · have : χ (0, p) = p := h3 p hp
    simp only [this, and_self]
  · change g (θ, χ (θ, Ψ (θ, q))) = _ ∧ v (θ, χ (θ, Ψ (θ, q))) = _
    rw [back θ hθ q hq]
    exact ⟨rfl, rfl⟩
  · have := (h2 θ (hb hθ) _ (hW θ hθ q hq).1).2
    rwa [back θ hθ q hq] at this
  · have a1 := key θ hθ _ (hW θ hθ q hq).1 hg d
    have a2 := key θ hθ _ (hW θ hθ q hq).1 hv d
    rw [back θ hθ q hq] at a1 a2
    exact ⟨a1, a2⟩

end Confinement
