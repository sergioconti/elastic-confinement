/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.ExactRegions

/-!
# The new pair is exact outside of the new sets

[CM], Proposition 3.1. The new pair agrees with the pair of each closed region, so at almost every
point its derivatives are those of the pair of the region (`ae_fderiv_eq`), which is exact outside
of the new sets (`Build.exact_regions`). Hence the defect vanishes almost everywhere outside of the
new sets (`Build.Iso.exact_ae`).
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ}
  {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {M : MeshOK κ K N x Y} {r : ℝ} {m s : Dart N x Y → ℝ}

lemma countable_pc4 {D : Type*} [Countable D] : Countable (Pc4 D) := by
  let f : D ⊕ D ⊕ D ⊕ D → Pc4 D := Sum.elim .cell (Sum.elim .cor (Sum.elim .ten .jun))
  have hf : Function.Surjective f := fun i ↦ by
    rcases i with h | h | h | h
    exacts [⟨.inl h, rfl⟩, ⟨.inr (.inl h), rfl⟩, ⟨.inr (.inr (.inl h)), rfl⟩,
      ⟨.inr (.inr (.inr h)), rfl⟩]
  exact hf.countable

namespace Build

variable {P : Dart N x Y → ℝ²} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ}
  {k : Cst} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  {X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj} {δj Cj Cδj : ℝ}
  (I : X.Iso δj Cj Cδj)

/-- If `D` contains the domain, then all teeth and all junctions are among the new sets. -/
lemma Iso.NS_all {D : Set ℝ²} (hD : {z | 0 < R.β z} ⊆ D) {z : ℝ²} (h : ∀ i, z ∉ (I.NS D i).Ω) :
    (∀ h, (h.op M).q ≠ h.q → z ∉ (X.NT h).Ω) ∧ ∀ h, z ∉ (I.NJ h).Ω := by
  have hs : ∀ h : Dart N x Y, hsq h.q.1.1.1.1 ⊆ D := fun h ↦ (hsq_subset M.hA M.ha h.q.1.1).trans hD
  refine ⟨fun e he hz ↦ ?_, fun e hz ↦ ?_⟩
  · cases hb : X.b e
    · have e1 : X.NT (e.op M) = X.NT e := by rw [NT, NT, ed_op X.b_op e]
      have b1 : X.b (e.op M) = true := by rw [X.b_op, hb]; rfl
      have b2 : ((e.op M).op M).q ≠ (e.op M).q := by
        rw [op_op]
        exact he.symm
      exact h (.inl ⟨e.op M, ⟨b1, b2⟩, hs _⟩) (by change z ∈ (X.NT (e.op M)).Ω; rwa [e1])
    · exact h (.inl ⟨e, ⟨hb, he⟩, hs _⟩) hz
  · have hr : X.rep (X.rep e) = X.rep e := X.rep_eq _ _ (X.rep_tri e)
    have e1 : I.NJ (X.rep e) = I.NJ e := by simp only [NJ, O, hr]
    exact h (.inr ⟨X.rep e, hr, hs _⟩) (by change z ∈ (I.NJ (X.rep e)).Ω; rwa [e1])

/-- **[CM], Proposition 3.1: the new pair is exact** almost everywhere outside of the new sets. -/
theorem Iso.exact_ae (hβ : ∀ q, 0 < R.β q ↔ q ∈ R.Ω) (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2)
    (Un : Units M F V g r m s Yk) {Dj : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ} {θ' : ℝ}
    (Pa : Parts M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) θ'
    ⟨sG K F V g r s, sV K F V g A r s⟩ X.cF X.tF I.jF Dj X.TT X.CC) {F₂ : ℝ² → ℝ} {V₂ : ℝ² → ℝ²}
    (hD : ∀ z ∈ Parts.dom N x Y,
    ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i →
    HasFDerivAt F₂ (Parts.fD ⟨sG K F V g r s, sV K F V g A r s⟩ X.cF X.tF Dj i z) z)
    (hF : ∀ z ∈ R.Ω, ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b)
    X.TT X.CC i → F₂ z = Parts.fG ⟨sG K F V g r s, sV K F V g A r s⟩ X.cF X.tF I.jF i z ∧
    V₂ z = Parts.fV ⟨sG K F V g r s, sV K F V g A r s⟩ X.cF X.tF I.jF i z)
    (hV : ∀ᵐ z, z ∈ R.Ω → DifferentiableAt ℝ V₂ z) {D : Set ℝ²} (hDs : R.Ω ⊆ D) :
    ∀ᵐ z, z ∈ R.Ω → (∀ i, z ∉ (I.NS D i).Ω) → ∀ i j, defect F₂ V₂ z i j = 0 := by
  have hc : Countable (Dart N x Y) := countable_dart M
  have hc' : Countable (Pc4 (Dart N x Y)) := countable_pc4
  have hO : IsOpen R.Ω := by
    have h1 : Continuous R.β := by
      refine (LipschitzWith.of_dist_le_mul (K := R.A.toNNReal) fun z w ↦ ?_).continuous
      rw [Real.coe_toNNReal _ M.hA.le, Real.dist_eq, dist_eq_norm]
      exact M.hβ z w
    have : R.Ω = {z | 0 < R.β z} := by
      ext z
      exact (hβ z).symm
    rw [this]
    exact isOpen_lt continuous_const h1
  have a1 : ∀ᵐ z : ℝ², ∀ q : Fc R.β R.A a₀, z ∉ sites N (Y.S q) (qt N x q) := by
    have hd : ∀ᵐ z : ℝ², ∀ h : Dart N x Y, z ≠ h.s₁ :=
      ae_all_iff.2 fun h ↦ Measure.ae_ne volume h.s₁
    filter_upwards [hd] with z hz q hq
    obtain ⟨h, -, e⟩ := site_dart M hq
    exact hz h e.symm
  have a2 : ∀ᵐ z : ℝ², ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b)
      (rb M F V g r m s X.b) X.TT X.CC i ∩ R.Ω → DifferentiableAt ℝ V₂ z →
      DifferentiableAt ℝ (Parts.fV ⟨sG K F V g r s, sV K F V g A r s⟩ X.cF X.tF I.jF i) z →
      fderiv ℝ V₂ z = fderiv ℝ (Parts.fV ⟨sG K F V g r s, sV K F V g A r s⟩ X.cF X.tF I.jF i) z :=
    ae_all_iff.2 fun i ↦ ae_fderiv_eq ((Parts.closed Pa i).measurableSet.inter
      hO.measurableSet) fun y hy ↦ (hF y hy.2 i hy.1).2
  filter_upwards [a1, a2, hV, exact_regions hA Un I Dj] with z b1 b2 b3 b4 hz hn i j
  obtain ⟨n1, n2⟩ := I.NS_all (fun z hz ↦ hDs ((hβ z).1 hz)) hn
  obtain ⟨l, hl⟩ := Parts.cover X.lines X.small Pa ((hβ z).2 hz)
  obtain ⟨⟨c1, c2, c3⟩, c4⟩ := b4 n1 n2 l hl
  have e1 := b2 l ⟨hl, hz⟩ (b3 hz) c2
  have e2 := (hD z ⟨(hβ z).2 hz, b1⟩ l hl).fderiv.trans c4
  have := c3 i j
  unfold defect at this ⊢
  rwa [e1, e2]

end Build

end Dyadic.Dart

end Confinement
