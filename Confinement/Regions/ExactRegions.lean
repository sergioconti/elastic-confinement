/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Density
import Confinement.Regions.NewSum

/-!
# The pairs of the regions are exact

[CM], Proposition 3.1. At almost every point of each region, outside of the new sets, the pair of
the region is differentiable and its defect vanishes (`Build.exact_regions`). For the cells the pair
is affine, for the corridors and for the tents this follows from Section 6. The points of a junction
which are not in the new set are on its boundary, which is a null set.
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

/-- The pair is differentiable at `z`, and the defect vanishes. -/
def ExactAt (f : ℝ² → ℝ) (v : ℝ² → ℝ²) (z : ℝ²) : Prop :=
  DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ v z ∧ ∀ i j, defect f v z i j = 0

/-- The exactness does not depend on the frame. -/
lemma ExactAt.ph {t C : ℝ²} {ℓ D : ℝ} {γ : Aff} {g : ℝ² → ℝ} {v : ℝ² → ℝ²} {z : ℝ²} (hℓ : 0 < ℓ)
    (h : ExactAt g v (phx t C ℓ z)) : ExactAt (phG γ t C ℓ D g) (phV γ t C ℓ D g v) z := by
  obtain ⟨d1, d2, d3⟩ := h
  refine ⟨(phG_deriv hℓ d1).differentiableAt, (phV_deriv hℓ d1 d2).1, fun i j ↦ ?_⟩
  rw [ph_defect hℓ d1 d2]
  simp [rotM, d3]

/-- Affine pairs. -/
lemma Aff.exactAt (γ : Aff) (O z : ℝ²) : ExactAt (fun z ↦ γ.g (z - O)) (fun z ↦ γ.v (z - O)) z := by
  have h0 : ExactAt (fun _ ↦ 0) (fun _ ↦ 0) (phx (e 0) O 1 z) :=
    ⟨differentiableAt_const _, differentiableAt_const _, fun i j ↦ by simp [defect]⟩
  have h1 := h0.ph (γ := γ) (D := 1) one_pos
  have e1 : phG γ (e 0) O 1 1 (fun _ ↦ 0) = fun z ↦ γ.g (z - O) := by
    funext z
    simp [phG, Aff.G]
  have e2 : phV γ (e 0) O 1 1 (fun _ ↦ 0) (fun _ ↦ 0) = fun z ↦ γ.v (z - O) := by
    funext z
    have : un (e 0) (0 : ℝ²) = 0 := by rw [← Jt.unL_apply, map_zero]
    simp [phV, Aff.V, this]
  rwa [e1, e2] at h1

/-- The boundary of a junction is a null set. -/
lemma Jt.ae_Om (Q t : Fin 3 → ℝ²) : ∀ᵐ x : ℝ², x ∈ closure (Jt.Om Q t) → x ∈ Jt.Om Q t := by
  have hc : ∀ i, Continuous (Jt.ht Q t i) := fun i ↦ by
    unfold Jt.ht Jt.wd
    fun_prop
  have ho : IsOpen (Jt.Om Q t) := by
    have : Jt.Om Q t = ⋂ i, {z | 0 < Jt.ht Q t i z} := by ext; simp [Jt.Om]
    rw [this]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hc i)
  have hv : Convex ℝ (Jt.Om Q t) := fun x hx y hy a b ha hb hab i ↦ by
    have e1 : Jt.ht Q t i (a • x + b • y) = a * Jt.ht Q t i x + b * Jt.ht Q t i y := by
      unfold Jt.ht
      have : a • x + b • y - Q i = a • (x - Q i) + b • (y - Q i) := by
        have : Q i = (a + b) • Q i := by rw [hab, one_smul]
        nth_rewrite 1 [this]
        module
      rw [this]
      simp only [Jt.wd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e1]
    rcases ha.eq_or_lt with h | h
    · have hb1 : b = 1 := by linarith
      rw [← h, hb1]
      have := hy i
      linarith
    · have h1 := mul_pos h (hx i)
      have h2 := mul_nonneg hb (hy i).le
      linarith
  have h0 := hv.addHaar_frontier volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hc
  by_contra h
  exact hx ⟨hc, by rwa [ho.interior_eq]⟩

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ}
  {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {M : MeshOK κ K N x Y} {r : ℝ} {m s : Dart N x Y → ℝ}

/-- The pairs in the units of an edge. -/
lemma e_exact {e : Dart N x Y} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} {z : ℝ²}
    (d1 : DifferentiableAt ℝ g' (eu m e z)) (d2 : DifferentiableAt ℝ v' (eu m e z))
    (h : ∀ d, qs g' (comps v') (eu m e z) d = 0) :
    ExactAt (eG M F V g A r m s e g') (eV M F V g A r m s e g' v') z :=
  ExactAt.ph (e.dir_spec M).1 ⟨d1, d2, defect_zero_of_qs d2 h⟩

lemma ae_eu (M : MeshOK κ K N x Y) (e : Dart N x Y) {p : ℝ² → Prop}
    (h : ∀ᵐ x, p x) : ∀ᵐ z, p (eu m e z) := ae_phx (e.dir_spec M).2.1 (e.dir_spec M).1 h

/-- The pairs of the sites. -/
lemma site_exact (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) (h : Dart N x Y)
    (z : ℝ²) : ExactAt (sG K F V g r s h) (sV K F V g A r s h) z := by
  rw [show sG K F V g r s h = fun z ↦ _ from funext fun z ↦ (site_aff hA h 0 z).1,
    show sV K F V g A r s h = fun z ↦ _ from funext fun z ↦ (site_aff hA h 0 z).2]
  exact Aff.exactAt _ 0 z

/-- The pairs of the strips. -/
lemma strip_exact {K₀ ζ : ℝ} {n : ℕ} {Yk Cs : ℝ} {e : Dart N x Y} {ν : ℝ}
    {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²} (H : HasSided M F V g r m s K₀ ζ n Yk Cs e ν g' v') :
    ∀ᵐ z, |eu m e z 1| < Yk → ExactAt (eG M F V g A r m s e g') (eV M F V g A r m s e g' v') z := by
  obtain ⟨P', F', V', Φ', St⟩ := H
  filter_upwards [ae_eu M e (St.side.lip_v.ae_differentiableAt (μ := volume))] with z h1 h2
  obtain ⟨q, hq⟩ := Φ'.surjective (eu m e z)
  have h3 : |q 1| < Yk := by
    rw [← hq, St.snd] at h2
    exact h2
  exact e_exact (St.diff h2).1 h1 (hq ▸ St.side.exact q h3)

namespace Build

variable {P : Dart N x Y → ℝ²} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ}
  {k : Cst} {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}
  (X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj)

/-- **The tents** are exact outside of the teeth. -/
theorem tent_exact {h : Dart N x Y} (hq : (h.op M).q ≠ h.q) :
    ∀ᵐ z, z ∈ X.TT h → z ∉ (X.NT h).Ω → z ≠ h.s₁ → z ≠ h.s₂ → ExactAt (X.tF.G h) (X.tF.V h) z := by
  obtain ⟨G₀, V₀, H⟩ := X.ret h hq
  have hT := X.par h hq
  filter_upwards [ae_eu M (ed M X.b h) (H.lip_v.ae_differentiableAt (μ := volume)),
      ae_eu M (ed M X.b h) H.exact] with z d2 h1 hz hn n1 n2
  obtain ⟨m1, m2⟩ := X.not_sites n1 n2
  have d1 := (hT.regular H hz m1 m2).1.self_of_nhds
  refine e_exact d1 d2 ?_
  have hξ := hT.ξ_pos H hz m1 m2
  obtain ⟨q, hq⟩ : ∃ q, q = (X.Φ (ed M X.b h)).symm (eu m (ed M X.b h) z) := ⟨_, rfl⟩
  have hq' : X.Φ (ed M X.b h) q = eu m (ed M X.b h) z := by rw [hq, Homeomorph.apply_symm_apply]
  have hz : q ∈ (X.T (ed M X.b h)).tent (5 / 2) := by rw [hq]; exact hz
  obtain ⟨-, -, -, -, h3⟩ := H.tent_near hT.z hT.sl_pos hT.sr_pos (by norm_num) hz
  have hε := (X.T (ed M X.b h)).hε
  rw [← hq] at hξ
  rcases le_or_gt |q 0| ((2 * X.n h + 1) * (X.T (ed M X.b h)).w₀) with h4 | h4
  · have hΛ := k.hΛ
    have hb : q ∈ (X.T (ed M X.b h)).bx := ⟨(h4.trans H.cut).trans_lt
        (one_div_lt_one_div_of_lt (by positivity) (by linarith)), by linarith⟩
    exact h1 ⟨q, hb, hq'⟩ hn
  · rw [← hq']
    exact (H.wing q (by linarith) h4 hξ).2.2

variable {X} in
/-- **The junctions** are new sets, up to a null set. -/
theorem jun_ae {δj Cj Cδj : ℝ} (I : X.Iso δj Cj Cδj)
    (h : Dart N x Y) : ∀ᵐ z, z ∈ junction X.Q X.t h → z ∈ (I.NJ h).Ω := by
  have ht : ‖(e 0 : ℝ²)‖ = 1 := by simp [e]
  filter_upwards [ae_phx (C := X.O h) ht (X.jun h).Λ_pos (Jt.ae_Om _ _)] with z hz h1
  change phx (e 0) (X.O h) (X.Λ (X.rep h)) z ∈ (I.R (X.rep h)).Ω
  rw [(I.ok h).Ω]
  refine hz ?_
  rw [← X.pJ_c h z] at h1
  rw [phx_e0]
  exact (X.mem_junction h _).1 h1

variable {X} in
/-- **The regions are exact** outside of the new sets. -/
theorem exact_regions (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) (Un : Units M F V g r m s Yk)
  {δj Cj Cδj : ℝ} (I : X.Iso δj Cj Cδj) (D : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ) :
    let St : PairFam (Dart N x Y) := ⟨sG K F V g r s, sV K F V g A r s⟩
    ∀ᵐ z, (∀ h, (h.op M).q ≠ h.q → z ∉ (X.NT h).Ω) → (∀ h, z ∉ (I.NJ h).Ω) →
    ∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i →
    ExactAt (Parts.fG St X.cF X.tF I.jF i) (Parts.fV St X.cF X.tF I.jF i) z ∧
    Parts.fD St X.cF X.tF D i z = fderiv ℝ (Parts.fG St X.cF X.tF I.jF i) z := by
  intro St
  have hc : Countable (Dart N x Y) := countable_dart M
  have a1 : ∀ᵐ z : ℝ², ∀ h : Dart N x Y, z ≠ h.s₁ ∧ z ≠ h.s₂ :=
    ae_all_iff.2 fun h ↦ (Measure.ae_ne volume h.s₁).and (Measure.ae_ne volume h.s₂)
  have a2 :
      ∀ᵐ z : ℝ², ∀ h : Dart N x Y, |eu m (ed M X.b h) z 1| < Yk → ExactAt (X.cF.G h) (X.cF.V h) z :=
    ae_all_iff.2 fun h ↦ strip_exact (X.strip h)
  have a3 : ∀ᵐ z : ℝ², ∀ h : Dart N x Y, (h.op M).q ≠ h.q → z ∈ X.TT h → z ∉ (X.NT h).Ω → z ≠ h.s₁ →
      z ≠ h.s₂ → ExactAt (X.tF.G h) (X.tF.V h) z := ae_all_iff.2 fun h ↦ by
    by_cases hq : (h.op M).q ≠ h.q
    · exact (X.tent_exact hq).mono fun z hz _ ↦ hz
    · exact .of_forall fun z h ↦ absurd h hq
  have a4 : ∀ᵐ z : ℝ², ∀ h : Dart N x Y, z ∈ junction X.Q X.t h → z ∈ (I.NJ h).Ω :=
    ae_all_iff.2 fun h ↦ jun_ae I h
  filter_upwards [a1, a2, a3, a4] with z b1 b2 b3 b4 n1 n2 i hi
  rcases i with h | h | h | h
  · exact ⟨site_exact hA h z, rfl⟩
  · exact ⟨b2 h (X.eu_lt Un h hi.1.1 1), rfl⟩
  · exact ⟨b3 h hi.1 hi.2.1 (n1 h hi.1) (b1 h).1 (b1 h).2, rfl⟩
  · exact absurd (b4 h hi) (n2 h)

end Build

end Dyadic.Dart

end Confinement
