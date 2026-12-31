/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Exists
import Confinement.Regions.JunctionIso

/-!
# The construction with admissible pairs in the junctions

[CM], Section 7.1. The pairs in the junctions are replaced by the ones from Lemma 5.3 (`Build.Iso`).
The conditions for the gluing remain, since the values and the first derivatives at the boundary of
the junctions do not change (`Build.Iso.parts`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}

namespace Build

variable {M : MeshOK κ K N x Y} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {r : ℝ} {P : Dart N x Y → ℝ²}
  {m s : Dart N x Y → ℝ} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ} {k : Cst}
  {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} {Tj : ℝ≥0}

/-- The pair from Lemma 5.3 in the junction of `h`. -/
structure IsoOK (X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj)
    (δj Cj Cδj : ℝ) (h : Dart N x Y) (G : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) : Prop where
  adm : Admissible δj Cδj G V R
  Ω : R.Ω = X.dJ h
  A : R.A = Cδj * Tj
  β_le : ∀ q, R.β q ≤ Cj * infDist q (X.dJ h)ᶜ
  off : ∀ q ∉ X.dJ h, G q = X.Gf h q ∧ V q = X.Vf h q
  grad : ∀ q, DifferentiableAt ℝ (fun x ↦ G x - X.Gf h x)
    q ∧ ‖fderiv ℝ (fun x ↦ G x - X.Gf h x) q‖ ≤ Cj * infDist q (X.dJ h)ᶜ
  lip : LipschitzWith (Cδj * Tj).toNNReal (fderiv ℝ fun x ↦ G x - X.Gf h x)
  lip_V : ∀ B : ℝ, (∀ q, infDist q (X.dJ h)ᶜ ≤ B) →
    LipschitzWith (Cj * (Tj + B * (Tj + B))).toNNReal fun q ↦ V q - X.Vf h q

/-- The pairs from Lemma 5.3 in the junctions. -/
structure Iso (X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj)
    (δj Cj Cδj : ℝ) where
  G : Dart N x Y → ℝ² → ℝ
  V : Dart N x Y → ℝ² → ℝ²
  R : Dart N x Y → Region
  ok : ∀ h, X.IsoOK δj Cj Cδj (X.rep h) (G (X.rep h)) (V (X.rep h)) (R (X.rep h))

variable (X : Build M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj)

/-- The size of the junctions, in their units. -/
lemma dJ_diam (h : Dart N x Y) {z z' : ℝ²} (hz : z ∈ closure (X.dJ (X.rep h)))
    (hz' : z' ∈ closure (X.dJ (X.rep h))) : ‖z - z'‖ ≤ 16 * (Rc + 1) / gA κ K := by
  have O := X.jun h
  have hT := O.shape.1
  have h1 := hT.diam (L := 2 * (Rc + 1)) (fun i ↦ ?_) hz hz'
  · refine h1.trans (le_of_eq ?_)
    rw [div_div_eq_mul_div]
    ring
  · have l0 := hT.pos i
    have e := hT.step i
    have e1 := (O.corners i).1
    have e2 := (O.corners (i + 1)).1
    have e3 := congrArg norm (sub_eq_of_eq_add' e)
    rw [norm_smul, hT.nt, mul_one, Real.norm_of_nonneg l0.le] at e3
    rw [← e3]
    exact (norm_sub_le _ _).trans (by linarith)

lemma dJ_dist (h : Dart N x Y) (q : ℝ²) : infDist q (X.dJ (X.rep h))ᶜ ≤ 16 * (Rc + 1) / gA κ K := by
  have h0 : 0 ≤ 16 * (Rc + 1) / gA κ K := by
    have h1 := (norm_nonneg _).trans_lt ((X.jun h).corners 0).1
    have h2 := (gA_le M h).1
    positivity
  by_cases hq : q ∈ X.dJ (X.rep h)
  · by_cases hu : X.dJ (X.rep h) = univ
    · rw [hu, compl_univ, infDist_empty]
      exact h0
    · obtain ⟨y, hy, h1⟩ := exists_mem_frontier_infDist_compl_eq_dist hq hu
      rw [h1, dist_eq_norm]
      exact X.dJ_diam h (subset_closure hq) (frontier_subset_closure hy)
  · rw [infDist_zero_of_mem hq]
    exact h0

/-- **The pairs exist.** The constants depend on `Tj`, and `Cδj` also on `δj`. -/
theorem exists_iso (Tj : ℝ≥0) (hTj : 1 ≤ Tj) : ∃ Cj : ℝ, 1 ≤ Cj ∧ ∀ δj : ℝ, 0 < δj → ∃ Cδj : ℝ,
    1 ≤ Cδj ∧ ∀ {a₀ κ K : ℝ} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ} {Y : Coord R.β R.A a₀}
    {M : MeshOK κ K N x Y} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
    {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²} {r : ℝ} {P : Dart N x Y → ℝ²}
    {m s : Dart N x Y → ℝ} {K₀ ζ d₀ d₁ Yk Rk Rc θ δ' : ℝ} {N₀ : ℕ} {C₁ Cδ' Cs : ℕ → ℝ} {k : Cst}
    {G' : ℕ → ℕ → Pc.Th × ℝ² → ℝ} {W' : ℕ → ℕ → Pc.Th × ℝ² → ℝ²} (X : Build M F V g A r P m s K₀ ζ
    d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' Tj), ∃ I : X.Iso δj Cj Cδj, ∀ h h', X.dJ h = X.dJ h' →
    X.Gf h = X.Gf h' → X.Vf h = X.Vf h' → I.G h = I.G h' ∧ I.V h = I.V h' ∧ I.R h = I.R h' := by
  obtain ⟨Cj, hCj, H⟩ := Jt.junction_iso Tj hTj
  refine ⟨Cj, hCj, fun δj hδj ↦ ?_⟩
  obtain ⟨Cδj, hCδj, H⟩ := H δj hδj
  refine ⟨Cδj, hCδj, ?_⟩
  intro a₀ κ K R N x Y M F V g A r P m s K₀ ζ d₀ d₁ Yk Rk Rc θ δ' N₀ C₁ Cδ' Cs k G' W' X
  have hrep : ∀ h, X.rep (X.rep h) = X.rep h := fun h ↦ X.rep_eq _ _ (X.rep_tri h)
  have hb : ∀ h, Bornology.IsBounded (X.dJ (X.rep h)) := fun h ↦ isBounded_iff_forall_norm_le.2 (by
    by_cases hne : (X.dJ (X.rep h)).Nonempty
    · obtain ⟨w, hw⟩ := hne
      refine ⟨‖w‖ + 16 * (Rc + 1) / gA κ K, fun z hz ↦ ?_⟩
      have h1 := X.dJ_diam h (subset_closure hz) (subset_closure hw)
      have h2 := norm_add_le w (z - w)
      rw [add_sub_cancel] at h2
      linarith
    · exact ⟨0, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩)
  let q : Dart N x Y → Dart N x Y → Prop :=
    fun h h' ↦ X.dJ h = X.dJ h' ∧ X.Gf h = X.Gf h' ∧ X.Vf h = X.Vf h'
  have hq : Equivalence q := ⟨fun _ ↦ ⟨rfl, rfl, rfl⟩, fun h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
      fun h h' ↦ ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩⟩
  obtain ⟨E, hE, hi⟩ := choose_inv (β := (ℝ² → ℝ) × (ℝ² → ℝ²) × Region) hq (Q :=
      fun h y ↦ (∃ h', q (X.rep h') h) → X.IsoOK δj Cj Cδj h y.1 y.2.1 y.2.2) (fun h ↦ by
      by_cases hh : ∃ h', q (X.rep h') h
      · obtain ⟨h', e1, e2, e3⟩ := hh
        obtain ⟨G, V, R, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H (hb h') (X.jun h').filled
        refine ⟨(G, V, R), fun _ ↦ ⟨h1, ?_, h3, ?_, ?_, ?_, ?_, ?_⟩⟩
        all_goals first
          | rw [← e1, ← e2, ← e3]
          | rw [← e1, ← e2]
          | rw [← e1, ← e3]
          | rw [← e1]
          | rw [← e2]
        exacts [h2, h4, h5, h6, h7, h8]
      · exact ⟨(0, 0, Region.empty), fun h ↦ (hh h).elim⟩) (fun h h' e y hy ⟨h₁, e'⟩ ↦ by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hy ⟨h₁, hq.trans e' (hq.symm e)⟩
      obtain ⟨e1, e2, e3⟩ := e
      refine ⟨h1, ?_, h3, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | rw [← e1, ← e2, ← e3]
        | rw [← e1, ← e2]
        | rw [← e1, ← e3]
        | rw [← e1]
        | rw [← e2]
      exacts [h2, h4, h5, h6, h7, h8])
  refine ⟨⟨fun h ↦ (E h).1, fun h ↦ (E h).2.1, fun h ↦ (E h).2.2, fun h ↦ hE _ ⟨h, hq.refl _⟩⟩,
    fun h h' e1 e2 e3 ↦ ?_⟩
  have := hi h h' ⟨e1, e2, e3⟩
  exact ⟨congrArg (fun y ↦ y.1) this, congrArg (fun y ↦ y.2.1) this, congrArg (fun y ↦ y.2.2) this⟩

section

variable {X} {δj Cj Cδj : ℝ} (I : X.Iso δj Cj Cδj)

/-- The pairs of the junctions. -/
noncomputable def Iso.jF : PairFam (Dart N x Y) :=
  ⟨fun h ↦ (X.γ h).jG (X.O h) (X.Λ (X.rep h)) (X.H (X.rep h)) (I.G (X.rep h)), fun h ↦ (X.γ h).jV
    (X.O h) (X.Λ (X.rep h)) (X.H (X.rep h)) (X.U (X.rep h)) (I.G (X.rep h)) (I.V (X.rep h))⟩

/-- The derivatives, from the ones before the change. -/
noncomputable def Iso.dG (D₀ : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ) (h : Dart N x Y)
    (w : ℝ²) : ℝ² →L[ℝ] ℝ := D₀ h w + fderiv ℝ (fun x ↦ I.G h x - X.Gf h x) w

/-- **The conditions for the gluing** still hold. -/
theorem Iso.parts {D₀ : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ}
    (hD : ∀ h, JD Tj (X.Gf (X.rep h)) (X.dJ (X.rep h)) (D₀ (X.rep h))) {Sf : PairFam (Dart N x Y)}
    (Pa : Parts M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) θ Sf X.cF X.tF X.jF
    (X.jD D₀) X.TT X.CC) : Parts M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) θ Sf X.cF
    X.tF I.jF (X.jD (I.dG D₀)) X.TT X.CC := by
  have maps : ∀ h, MapsTo (Aff.cX (X.O h) (X.Λ (X.rep h))) (junction X.Q X.t h)
      (closure (X.dJ (X.rep h))) := fun h z hz ↦ by
    rw [← X.pJ_c h z] at hz
    exact (X.mem_junction h _).1 hz
  have eG : ∀ h, I.G (X.rep h) = fun x ↦ X.Gf (X.rep h) x + (I.G (X.rep h) x - X.Gf (X.rep h) x) :=
    fun h ↦ funext fun x ↦ by ring
  exact
    { Pa with
      jun_eq := fun h h' hT ↦ by
        have e := X.rep_eq h h' hT
        simp only [Iso.jF, jD, γ, O, e, and_self]
      jun_deriv := fun h z hz ↦ by
        have O := I.ok h
        have d1 :
            HasFDerivWithinAt (I.G (X.rep h)) (I.dG D₀ (X.rep h) (Aff.cX (X.O h) (X.Λ (X.rep h)) z))
            (closure (X.dJ (X.rep h))) (Aff.cX (X.O h) (X.Λ (X.rep h)) z) := by
          rw [eG h]
          have := ((hD h).2.2.1 _ (maps h hz)).add
              (O.grad (Aff.cX (X.O h) (X.Λ (X.rep h)) z)).1.hasFDerivAt.hasFDerivWithinAt
          refine this.congr_fderiv ?_
          rw [dG]
        refine ⟨Aff.jG_deriv d1 (maps h), ?_⟩
        have c1 : Continuous (I.G (X.rep h)) := by
          rw [eG h]
          exact (X.jun h).filled.lipG.continuous.add
            (continuous_iff_continuousAt.2 fun q ↦ (O.grad q).1.continuousAt)
        have c2 : Continuous (I.V (X.rep h)) := by
          have h2 := (O.lip_V _ (X.dJ_dist h)).continuous.add (X.jun h).filled.lipV.continuous
          exact h2.congr fun q ↦ by simp
        have c3 : Continuous (Aff.cX (X.O h) (X.Λ (X.rep h))) :=
          continuous_iff_continuousAt.2 fun z ↦ (Aff.cX_deriv z).continuousAt
        have c4 : Continuous fun z ↦ (X.γ h).v (z - X.O h) :=
          (Aff.diff (X.γ h)).2.continuous.comp (continuous_id.sub continuous_const)
        exact (((c2.comp c3).const_smul (X.U (X.rep h))).add
          ((continuous_const.mul (continuous_const.mul (c1.comp c3))).smul continuous_const)).add c4
          |>.continuousWithinAt
      jun_strip := fun h z hz h0 ↦ by
        obtain ⟨a1, a2, a3⟩ := Pa.jun_strip h z hz h0
        obtain ⟨i, hi⟩ := tri_tr3 (X.rep_tri h)
        have O := X.jun h
        have O' := I.ok h
        have h1 := lh_eq (n := fun i ↦ X.n (tr3 (X.rep h) i)) O.pos O.num O.rad X.lines X.small
            X.la_eq X.lb_eq O.corners O.Λ_pos i (Aff.cX (X.O h) (X.Λ (X.rep h)) z)
        rw [X.pJ_c, ← hi, h0] at h1
        have h2 := (mul_eq_zero.1 h1.symm).resolve_left O.Λ_pos.ne'
        have h3 : Aff.cX (X.O h) (X.Λ (X.rep h)) z ∉ X.dJ (X.rep h) := fun h4 ↦ (h4 i).ne' h2
        obtain ⟨b1, b2⟩ := O'.off _ h3
        have b3 : I.dG D₀ (X.rep h) (Aff.cX (X.O h) (X.Λ (X.rep h)) z) =
            D₀ (X.rep h) (Aff.cX (X.O h) (X.Λ (X.rep h)) z) := by
          have := (O'.grad (Aff.cX (X.O h) (X.Λ (X.rep h)) z)).2
          rw [infDist_zero_of_mem h3, mul_zero] at this
          rw [dG, norm_le_zero_iff.1 this, add_zero]
        obtain ⟨c1, c2, c3⟩ := Aff.j_congr (γ := X.γ h) (H := X.H (X.rep h)) (U := X.U (X.rep h))
            (O := X.O h) (Λ := X.Λ (X.rep h)) (z := z) (f := I.G (X.rep h)) (w := I.V (X.rep h))
            (D := I.dG D₀ (X.rep h)) (f' := X.Gf (X.rep h)) (w' := X.Vf (X.rep h))
            (D' := D₀ (X.rep h)) b1 b2 b3
        exact ⟨c1.trans a1, c2.trans a2, c3.trans a3⟩ }

/-- **The pair with admissible junctions** is well defined in the domain without the sites. -/
theorem Iso.glue {B : ℝ} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} (S : ScalarOK B a₀ F R Y G g)
    (hZ : ∀ q, ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0))
    (hA : ∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) (Un : Units M F V g r m s Yk)
    {ε' : ℝ} (Ju : Junctions M F V G g r ε' P m s) (hTj : 1 ≤ Tj)
    (hθ : ThinOK κ K θ) : ∃ D₀ : Dart N x Y → ℝ² → ℝ² →L[ℝ] ℝ, let St : PairFam (Dart N x Y) :=
  ⟨sG K F V g r s, sV K F V g A r s⟩
    (∀ h, JD Tj (X.Gf (X.rep h)) (X.dJ (X.rep h)) (D₀ (X.rep h))) ∧
    Parts M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) θ St X.cF X.tF I.jF
    (X.jD (I.dG D₀)) X.TT X.CC ∧ ∃ (F₁ : ℝ² → ℝ) (V₁ : ℝ² → ℝ²), ∀ z ∈ Parts.dom N x Y,
    (∃ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i) ∧
    (∀ i, z ∈ Parts.set M X.Q X.t (ra M F V g r m s X.b) (rb M F V g r m s X.b) X.TT X.CC i →
    F₁ z = Parts.fG St X.cF X.tF I.jF i z ∧ V₁ z = Parts.fV St X.cF X.tF I.jF i z ∧
    HasFDerivAt F₁ (Parts.fD St X.cF X.tF (X.jD (I.dG D₀)) i z) z) ∧ ContinuousAt V₁ z := by
  obtain ⟨D₀, h1, h2⟩ := X.parts S hZ hA Un Ju hTj
  have h3 := I.parts (fun h ↦ (h1 h)) h2
  exact ⟨D₀, h1, h3, Parts.glue X.lines X.small hθ h3⟩

end

end Build

end Dyadic.Dart

end Confinement
