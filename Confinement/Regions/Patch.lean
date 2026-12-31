/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Germ

/-!
# Gluing functions on closed pieces

[CM], Section 7.2, "Coverage and traces". A function is given on each of the sets `S i`, which cover
a neighborhood of every point of `U`, finitely many of them suffice, and contain the point. If the
functions agree to first order on the intersections, there is a common function, and it is
differentiable in `U`. If the gradients of the pieces are Lipschitz at `x`, then the gradient of the
common function is Lipschitz at `x`, with the same constant. Only the values in the pieces are used,
and the derivatives relative to the pieces.
-/

open Set Metric Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pieces `S i` with the functions `g i`, which agree on the intersections. -/
structure Pieces (U : Set ℝ²) (S : ι → Set ℝ²) (g : ι → ℝ² → E) : Prop where
  near : ∀ x ∈ U, ∃ I : Finset ι, (∀ i ∈ I, x ∈ S i) ∧ ∀ᶠ y in 𝓝 x, ∃ i ∈ I, y ∈ S i
  agree : ∀ i j, ∀ x ∈ U, x ∈ S i → x ∈ S j → g i x = g j x

/-- The same with the derivatives `D i`. -/
structure Patch (U : Set ℝ²) (S : ι → Set ℝ²) (g : ι → ℝ² → E) (D : ι → ℝ² → ℝ² →L[ℝ] E) : Prop
    extends Pieces U S g where
  diff : ∀ i, ∀ x ∈ U, x ∈ S i → HasFDerivWithinAt (g i) (D i x) (S i) x
  agree_D : ∀ i j, ∀ x ∈ U, x ∈ S i → x ∈ S j → D i x = D j x

/-- A locally finite family of closed sets, which covers the open set `U`, has the property `near`.
-/
lemma near_of_closed {U : Set ℝ²} {S : ι → Set ℝ²} (hU : IsOpen U)
    (hS : LocallyFinite S) (hc : ∀ i, IsClosed (S i)) (hcov : ∀ x ∈ U, ∃ i, x ∈ S i) :
    ∀ x ∈ U, ∃ I : Finset ι, (∀ i ∈ I, x ∈ S i) ∧ ∀ᶠ y in 𝓝 x, ∃ i ∈ I, y ∈ S i := by
  intro x hx
  refine ⟨(hS.point_finite x).toFinset, fun i hi ↦ by simpa using hi, ?_⟩
  filter_upwards [hS.eventually_subset hc x, hU.mem_nhds hx] with y h1 h2
  obtain ⟨i, hi⟩ := hcov y h2
  exact ⟨i, by simpa using h1 hi, hi⟩

open Classical in
/-- The common function. It is `0` outside of the pieces. -/
noncomputable def patch (S : ι → Set ℝ²) (g : ι → ℝ² → E) (x : ℝ²) : E :=
  if h : ∃ i, x ∈ S i then g h.choose x else 0

variable {U : Set ℝ²} {S : ι → Set ℝ²} {g : ι → ℝ² → E} {D : ι → ℝ² → ℝ² →L[ℝ] E}

omit [NormedSpace ℝ E] in lemma patch_eq {i : ι} {x : ℝ²} (hx : x ∈ S i)
    (h : ∀ j, x ∈ S j → g j x = g i x) : patch S g x = g i x := by
  have hex : ∃ i, x ∈ S i := ⟨i, hx⟩
  rw [patch, dite_eq_left hex]
  exact h _ hex.choose_spec

omit [NormedSpace ℝ E] in
/-- **Lipschitz germs.** Here it suffices that the values agree. -/
lemma lp_of_pieces {F : ℝ² → E} {K : ℝ} {x : ℝ²} {I : Finset ι} (hx : ∀ i ∈ I, x ∈ S i)
    (hI : ∀ᶠ y in 𝓝 x, ∃ i ∈ I, y ∈ S i) (hF : ∀ i ∈ I, ∀ᶠ y in 𝓝 x, y ∈ S i → F y = g i y)
    (hL : ∀ i ∈ I, ∀ᶠ y in 𝓝 x, y ∈ S i → ‖g i y - g i x‖ ≤ K * ‖y - x‖) : Lp K F x := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, y ∈ S i → F y = g i y := (Finset.eventually_all I).2 hF
  have h2 : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, y ∈ S i → ‖g i y - g i x‖ ≤ K * ‖y - x‖ :=
    (Finset.eventually_all I).2 hL
  have h3 := h1.self_of_nhds
  filter_upwards [h1, h2, hI] with y a1 a2 ⟨i, hi, hy⟩
  rw [a1 i hi hy, h3 i hi (hx i hi)]
  exact a2 i hi hy

section

variable (P : Pieces U S g)

include P

omit [NormedSpace ℝ E] in
/-- The common function agrees with the pieces. -/
theorem Pieces.eq {i : ι} {x : ℝ²} (hU : x ∈ U) (hx : x ∈ S i) : patch S g x = g i x :=
  patch_eq hx fun j hj ↦ (P.agree j i x hU hj hx)

omit [NormedSpace ℝ E] in
/-- The common function is Lipschitz. -/
theorem Pieces.lp (hU : IsOpen U) {x : ℝ²} (hxU : x ∈ U) {K : ℝ} (hL :
    ∀ i, x ∈ S i → ∀ᶠ y in 𝓝 x, y ∈ S i → ‖g i y - g i x‖ ≤ K * ‖y - x‖) : Lp K (patch S g) x := by
  obtain ⟨I, hI, hev⟩ := P.near x hxU
  refine lp_of_pieces (g := g) hI hev (fun i _ ↦ ?_) fun i hi ↦ hL i (hI i hi)
  filter_upwards [hU.mem_nhds hxU] with y hyU hy
  exact P.eq hyU hy

end

variable (P : Patch U S g D)

include P

/-- **The derivative of the common function.** -/
theorem Patch.hasFDerivAt (hU : IsOpen U) {i : ι} {x : ℝ²} (hxU : x ∈ U)
    (hx : x ∈ S i) : HasFDerivAt (patch S g) (D i x) x := by
  obtain ⟨I, hI, hev⟩ := P.near x hxU
  have h1 : ∀ J : Finset ι,
      J ⊆ I → HasFDerivWithinAt (patch S g) (D i x) {y | y ∈ U ∧ ∃ j ∈ J, y ∈ S j} x := fun J ↦ by
    classical
    induction J using Finset.induction_on with
    | empty =>
      intro _
      have : {y : ℝ² | y ∈ U ∧ ∃ j ∈ (∅ : Finset ι), y ∈ S j} = ∅ := by
        ext y
        simp
      rw [this]
      exact HasFDerivWithinAt.empty
    | insert j J hj ih =>
      intro hJ
      have a1 := ih ((Finset.subset_insert _ _).trans hJ)
      have hxj := hI j (hJ (Finset.mem_insert_self _ _))
      have a2 : HasFDerivWithinAt (patch S g) (D i x) (U ∩ S j) x := by
        rw [P.agree_D i j x hxU hx hxj]
        exact ((P.diff j x hxU hxj).mono inter_subset_right).congr (fun y hy ↦ P.eq hy.1 hy.2)
          (P.eq hxU hxj)
      refine (a2.union a1).mono fun y hy ↦ ?_
      obtain ⟨hy1, k, hk, hy2⟩ := hy
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact .inl ⟨hy1, hy2⟩
      · exact .inr ⟨hy1, k, hk, hy2⟩
  refine (h1 I subset_rfl).hasFDerivAt ?_
  filter_upwards [hev, hU.mem_nhds hxU] with y hy hyU
  exact ⟨hyU, hy⟩

/-- **The gradient is Lipschitz.** -/
theorem Patch.lp_fderiv (hU : IsOpen U) {x : ℝ²} (hxU : x ∈ U) {K : ℝ}
    (hL : ∀ i, x ∈ S i → ∀ᶠ y in 𝓝 x, y ∈ S i → ‖D i y - D i x‖ ≤ K * ‖y - x‖) :
    Lp K (fderiv ℝ (patch S g)) x := by
  obtain ⟨I, hI, hev⟩ := P.near x hxU
  refine lp_of_pieces (g := D) hI hev (fun i _ ↦ ?_) fun i hi ↦ hL i (hI i hi)
  filter_upwards [hU.mem_nhds hxU] with y hyU hy
  exact (P.hasFDerivAt hU hyU hy).fderiv

end Confinement
