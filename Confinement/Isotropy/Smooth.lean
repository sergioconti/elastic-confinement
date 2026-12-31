/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Smo
import Confinement.Isotropy.Gauge

/-!
# The smoothing lemma

[CM], Lemma 5.2. All constants are uniform over the pairs which satisfy `TwoSided c₁ C₁`. To express
this, `Dat c₁ C₁` is the type of all these pairs, and we work with families indexed by it.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The pairs which satisfy [CM], (5.4). -/
structure Dat (c₁ C₁ : ℝ) where
  /-- the scalar -/
  F : ℝ² → ℝ
  /-- the vector field -/
  V : ℝ² → ℝ²
  /-- the set, with `β` and `A` -/
  R : Region
  h : TwoSided c₁ C₁ F V R

/-- A pair, and a point of its domain. -/
abbrev Pnt (c₁ C₁ : ℝ) := {p : Dat c₁ C₁ × ℝ² // p.2 ∈ p.1.R.Ω}

variable {c₁ C₁ : ℝ}

/-- The scale `β / A`. -/
noncomputable def Dat.l (D : Dat c₁ C₁) (y : ℝ²) : ℝ := D.R.β y / D.R.A

namespace Pnt

/-- The point. -/
abbrev x (a : Pnt c₁ C₁) : ℝ² := a.1.2

/-- The value of `β`. -/
noncomputable abbrev b (a : Pnt c₁ C₁) : ℝ := a.1.1.R.β a.1.2

/-- The scale. -/
noncomputable abbrev l (a : Pnt c₁ C₁) : ℝ := a.1.1.l a.1.2

lemma b_pos (a : Pnt c₁ C₁) : 0 < a.b := a.1.1.h.β_pos _ a.2

lemma l_pos (a : Pnt c₁ C₁) : 0 < a.l := div_pos a.b_pos a.1.1.h.A_pos

lemma nhds (a : Pnt c₁ C₁) : ∀ᶠ y in 𝓝 a.x, y ∈ a.1.1.R.Ω := a.1.1.h.isOpen.mem_nhds a.2

end Pnt

/-- The estimates [CM], (5.5), for a family of pairs `(G,Z)`: at each point there is a gauge in
which all derivatives are bounded by the powers of the scale. -/
def Tame (G : Dat c₁ C₁ → ℝ² → ℝ) (Z : Dat c₁ C₁ → Fin 2 → ℝ² → ℝ) : Prop :=
  ∃ (p : Pnt c₁ C₁ → ℝ² →L[ℝ] ℝ) (r : Pnt c₁ C₁ → ℝ) (E : Pnt c₁ C₁ → Fin 2 → ℝ² →L[ℝ] ℝ)
    (s : Pnt c₁ C₁ → Fin 2 → ℝ), (∀ a (d : ℝ²), E a 0 d * d 0 + E a 1 d * d 1 = 0) ∧
    Sym Pnt.x Pnt.l (fun a ↦ a.b * a.l) (fun a ↦ gF (p a) (r a) (G a.1.1)) ∧
    ∀ j, Sym Pnt.x Pnt.l (fun a ↦ a.b ^ 2 * a.l)
      (fun a ↦ gV (p a) (p a (e j)) (E a j) (s a j) (G a.1.1) (Z a.1.1 j))

lemma smo_gF (D : Dat c₁ C₁) {θ : ℝ} (hθ : 0 < θ) {p : ℝ² →L[ℝ] ℝ} {r : ℝ} {G : ℝ² → ℝ}
    (hG : LocallyIntegrable G) {y : ℝ²} (hy : y ∈ D.R.Ω) :
    smo D.l θ (gF p r G) y = gF p r (smo D.l θ G) y := by
  have hl : ∀ x y, |D.l x - D.l y| ≤ ‖x - y‖ := D.h.scale_lip
  have hpos : 0 < D.l y := div_pos (D.h.β_pos y hy) D.h.A_pos
  have h1 : gF p r G = fun y ↦ G y + ((-p) y + -r) := by
    ext y; simp [gF]; ring
  have h2 : LocallyIntegrable fun y ↦ (-p) y + -r :=
    ((-p).continuous.add continuous_const).locallyIntegrable
  rw [h1, smo_add hl hθ hG h2, smo_affine hl hθ _ _ hpos]
  simp [gF]; ring

lemma smo_gV (D : Dat c₁ C₁) {θ : ℝ} (hθ : 0 < θ) {p E : ℝ² →L[ℝ] ℝ} {k s : ℝ} {G Z : ℝ² → ℝ}
    (hG : LocallyIntegrable G) (hZ : LocallyIntegrable Z) {y : ℝ²} (hy : y ∈ D.R.Ω) :
    smo D.l θ (gV p k E s G Z) y = gV p k E s (smo D.l θ G) (smo D.l θ Z) y := by
  have hl : ∀ x y, |D.l x - D.l y| ≤ ‖x - y‖ := D.h.scale_lip
  have hpos : 0 < D.l y := div_pos (D.h.β_pos y hy) D.h.A_pos
  have h2 : LocallyIntegrable fun y ↦ (k • p - E) y + -s :=
    ((k • p - E).continuous.add continuous_const).locallyIntegrable
  have h3 : LocallyIntegrable fun y ↦ Z y + -(2 * k) * G y := hZ.add (locInt_mul _ hG)
  change smo D.l θ (fun y ↦ (Z y + -(2 * k) * G y) + ((k • p - E) y + -s)) y = _
  rw [smo_add hl hθ h3 h2, smo_add hl hθ hZ (locInt_mul _ hG),
    smo_const_mul, smo_affine hl hθ _ _ hpos]
  rfl

lemma lower_aux {X0 X1 S0 S1 d0 d1 P e f c b n : ℝ}
    (h3 : c * (9 / 16) * (b * n) ≤ d0 * S0 + d1 * S1) (h4 : -e ≤ (X0 - S0) * d0)
    (h5 : -e ≤ (X1 - S1) * d1) (h6 : P ≤ f) (h7 : 2 * e + f ≤ c / 16 * (b * n)) :
    c / 2 * b * n ≤ X0 * d0 + X1 * d1 - P := by
  linarith

/-- The smoothed vector field is Lipschitz, and close to the given one. -/
lemma smo_lip (a : Pnt c₁ C₁) {C θ : ℝ} (hC0 : 0 ≤ C) (hθ : 0 < θ) (hθ4 : θ ≤ 1)
    (hder : ∀ (g : ℝ² → ℝ) (K : ℝ≥0) (w : ℝ) (d : ℝ²), 0 < θ → LipschitzWith K g →
      (∀ y ∈ closedBall a.x (θ * a.1.1.l a.x), |g y| ≤ w) →
      |fderiv ℝ (smo a.1.1.l θ g) a.x d - smo a.1.1.l θ (fun y ↦ fderiv ℝ g y d) a.x| ≤
        C * w * ‖d‖ / a.1.1.l a.x) {K : ℝ≥0} (hK : LipschitzWith K a.1.1.V) (j : Fin 2) :
    |smo a.1.1.l θ (comps a.1.1.V j) a.x - a.1.1.V a.x j| ≤ (1 + C) * K * a.l ∧
      ‖fderiv ℝ (smo a.1.1.l θ (comps a.1.1.V j)) a.x‖ ≤ (1 + C) * K := by
  have hla := a.l_pos
  have hl' : ∀ x y, |a.1.1.l x - a.1.1.l y| ≤ ‖x - y‖ := a.1.1.h.scale_lip
  have hVj := lip_comps hK j
  set v := comps a.1.1.V j a.x with hv
  have hLg : LipschitzWith K fun y ↦ comps a.1.1.V j y + -v := by
    simpa using hVj.add (LipschitzWith.const (-v))
  have h1 : ∀ y ∈ closedBall a.x (θ * a.l), |comps a.1.1.V j y + -v| ≤ K * (θ * a.l) :=
    fun y hy ↦ (hVj.dist_le_mul y a.x).trans (by gcongr; exact hy)
  have h2 : ∀ y ∈ a.1.1.R.Ω, smo a.1.1.l θ (fun y ↦ comps a.1.1.V j y + -v) y =
      smo a.1.1.l θ (comps a.1.1.V j) y + -v := fun y hy ↦ by
    have h3 := smo_add hl' hθ (locInt_of_lip hVj)
      (continuous_const (y := -v)).locallyIntegrable y
    have h4 := smo_affine hl' hθ 0 (-v) (x := y) (div_pos (a.1.1.h.β_pos y hy) a.1.1.h.A_pos)
    simp only [zero_apply, zero_add] at h4
    rw [h3, h4]
  constructor
  · have h3 := abs_smo_le hl' hθ (locInt_of_lip hLg) hla (.of_forall h1)
    rw [h2 _ a.2] at h3
    refine h3.trans ?_
    have h9 : 0 ≤ C * (K * a.l) := mul_nonneg hC0 (mul_nonneg K.2 hla.le)
    have h10 : (K : ℝ) * (θ * a.l) ≤ K * (1 * a.l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ4 hla.le) K.2
    linarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
    have h3 := hder _ K _ d hθ hLg h1
    have h4 : fderiv ℝ (smo a.1.1.l θ fun y ↦ comps a.1.1.V j y + -v) a.x =
        fderiv ℝ (smo a.1.1.l θ (comps a.1.1.V j)) a.x := by
      have h5 : (smo a.1.1.l θ fun y ↦ comps a.1.1.V j y + -v) =ᶠ[𝓝 a.x]
        fun y ↦ smo a.1.1.l θ (comps a.1.1.V j) y + -v := a.nhds.mono h2
      rw [h5.fderiv_eq, fderiv_add_const]
    have h5 : |smo a.1.1.l θ (fun y ↦ fderiv ℝ (fun y ↦ comps a.1.1.V j y + -v) y d) a.x| ≤
        K * ‖d‖ := by
      refine abs_smo_le hl' hθ (locInt_fderiv hLg d) hla (.of_forall fun y _ ↦ ?_)
      exact (ContinuousLinearMap.le_opNorm _ d).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hLg) (norm_nonneg d))
    rw [h4] at h3
    have h6 : C * (K * (θ * a.l)) * ‖d‖ / a.l ≤ C * K * ‖d‖ := by
      rw [show C * (K * (θ * a.l)) * ‖d‖ / a.l = C * K * ‖d‖ * θ by field_simp]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    have h7 := abs_le.1 (h3.trans h6)
    have h8 := abs_le.1 h5
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-- **[CM], Lemma 5.2**, for all pairs at the same time. The lower bound of the defect is
`c₁ / 2`. -/
theorem exists_smooth (hc : 0 < c₁) (hC : 0 ≤ C₁) :
    ∃ (G : Dat c₁ C₁ → ℝ² → ℝ) (Z : Dat c₁ C₁ → Fin 2 → ℝ² → ℝ) (C : ℝ), 0 ≤ C ∧ Tame G Z ∧
      ∀ a : Pnt c₁ C₁,
        (∀ j, ContDiffAt ℝ ∞ (Z a.1.1 j) a.x) ∧ ContDiffAt ℝ ∞ (G a.1.1) a.x ∧
        (∀ d : ℝ², c₁ / 2 * a.b ^ 2 * ‖d‖ ^ 2 ≤ qs (G a.1.1) (Z a.1.1) a.x d) ∧
        |G a.1.1 a.x - a.1.1.F a.x| ≤ C * (a.b * a.l) ∧
        ‖fderiv ℝ (G a.1.1) a.x - fderiv ℝ a.1.1.F a.x‖ ≤ C * a.b ∧
        ∀ K : ℝ≥0, LipschitzWith K a.1.1.V → ∀ j,
          |Z a.1.1 j a.x - a.1.1.V a.x j| ≤ C * K * a.l ∧
          ‖fderiv ℝ (Z a.1.1 j) a.x‖ ≤ C * K := by
  have hl : ∀ (a : Pnt c₁ C₁) (x y : ℝ²), |a.1.1.l x - a.1.1.l y| ≤ ‖x - y‖ :=
    fun a ↦ a.1.1.h.scale_lip
  have hx : ∀ a : Pnt c₁ C₁, 0 < a.1.1.l a.x := fun a ↦ a.l_pos
  obtain ⟨C, hC0, hder⟩ := exists_fderiv_smo hl hx
  -- the choice of `θ`
  set M := 15 * (9 / 4 * C₁ + 1) with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨θ, hθ, hθ4, hθ1⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧
      (2 * C * M + (1 + C) ^ 2) * θ ≤ c₁ / 16 := by
    have h1 : 0 < 2 * C * M + (1 + C) ^ 2 := by positivity
    refine ⟨min (1 / 4) (c₁ / 16 / (2 * C * M + (1 + C) ^ 2)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ (2 * C * M + (1 + C) ^ 2) * (c₁ / 16 / (2 * C * M + (1 + C) ^ 2)) := by
          gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  -- the gauge
  have hgauge := fun a : Pnt c₁ C₁ ↦ a.1.1.h.exists_gauge hc.le hC a.2 hθ hθ4
  choose E s hE hV using hgauge
  set p : Pnt c₁ C₁ → ℝ² →L[ℝ] ℝ := fun a ↦ fderiv ℝ a.1.1.F a.x with hp
  set r : Pnt c₁ C₁ → ℝ := fun a ↦ a.1.1.F a.x - p a a.x with hr
  have hF : ∀ a : Pnt c₁ C₁, ∀ y ∈ closedBall a.x (θ * a.l),
      |gF (p a) (r a) a.1.1.F y| ≤ θ ^ 2 * (a.b * a.l) := fun a y hy ↦
    a.1.1.h.gF_le a.2 (by linarith) hy
  have hFl : ∀ D : Dat c₁ C₁, LocallyIntegrable D.F := fun D ↦ by
    obtain ⟨K, hK⟩ := D.h.lip_F
    exact locInt_of_lip hK
  have hVl : ∀ (D : Dat c₁ C₁) j, LocallyIntegrable (comps D.V j) := fun D j ↦ by
    obtain ⟨K, hK⟩ := D.h.lip_V
    exact locInt_of_lip (lip_comps hK j)
  have hgFl : ∀ a : Pnt c₁ C₁, ∃ K, LipschitzWith K (gF (p a) (r a) a.1.1.F) := fun a ↦ by
    obtain ⟨K, hK⟩ := a.1.1.h.lip_F
    exact ⟨_, hK.add (((p a).lipschitzWith.add (LipschitzWith.const (r a))).neg)⟩
  have hgVl : ∀ (a : Pnt c₁ C₁) j, ∃ K, LipschitzWith K
      (gV (p a) (p a (e j)) (E a j) (s a j) a.1.1.F (comps a.1.1.V j)) := fun a j ↦ by
    obtain ⟨K, hK⟩ := a.1.1.h.lip_F
    obtain ⟨K', hK'⟩ := a.1.1.h.lip_V
    have h2 : LipschitzWith (Real.nnabs (-(2 * p a (e j))) * K)
        fun y ↦ -(2 * p a (e j)) * a.1.1.F y := LipschitzWith.of_dist_le_mul fun y z ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, Real.coe_nnabs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK.dist_le_mul y z) (abs_nonneg _)
    exact ⟨_, ((lip_comps hK' j).add h2).add
      ((p a (e j) • p a - E a j).lipschitzWith.add (LipschitzWith.const (-(s a j))))⟩
  set G : Dat c₁ C₁ → ℝ² → ℝ := fun D ↦ smo D.l θ D.F with hG
  set Z : Dat c₁ C₁ → Fin 2 → ℝ² → ℝ := fun D j ↦ smo D.l θ (comps D.V j) with hZ
  -- the gauge commutes with the smoothing
  have eF : ∀ a : Pnt c₁ C₁, gF (p a) (r a) (G a.1.1) =ᶠ[𝓝 a.x]
      smo a.1.1.l θ (gF (p a) (r a) a.1.1.F) := fun a ↦
    a.nhds.mono fun y hy ↦ (smo_gF a.1.1 hθ (hFl _) hy).symm
  have eV : ∀ (a : Pnt c₁ C₁) j,
      gV (p a) (p a (e j)) (E a j) (s a j) (G a.1.1) (Z a.1.1 j) =ᶠ[𝓝 a.x]
      smo a.1.1.l θ (gV (p a) (p a (e j)) (E a j) (s a j) a.1.1.F (comps a.1.1.V j)) :=
    fun a j ↦ a.nhds.mono fun y hy ↦ (smo_gV a.1.1 hθ (hFl _) (hVl _ j) hy).symm
  have tF : Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b * a.l)
      (fun a ↦ gF (p a) (r a) (G a.1.1)) := by
    have h1 := sym_smo hl hx hθ (w := fun a ↦ θ ^ 2 * (a.b * a.l))
      (g := fun a ↦ gF (p a) (r a) a.1.1.F)
      (fun a ↦ by obtain ⟨K, hK⟩ := hgFl a; exact locInt_of_lip hK) hF
    exact (h1.mono hx (sq_nonneg θ) fun a ↦ le_rfl).congr eF
  have tV : ∀ j, Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b ^ 2 * a.l)
      (fun a ↦ gV (p a) (p a (e j)) (E a j) (s a j) (G a.1.1) (Z a.1.1 j)) := fun j ↦ by
    have h1 := sym_smo hl hx hθ (w := fun a ↦ M * θ * (a.b ^ 2 * a.l))
      (g := fun a ↦ gV (p a) (p a (e j)) (E a j) (s a j) a.1.1.F (comps a.1.1.V j))
      (fun a ↦ by obtain ⟨K, hK⟩ := hgVl a j; exact locInt_of_lip hK) fun a ↦ hV a j
    exact (h1.mono hx (by positivity) fun a ↦ le_rfl).congr (eV · j)
  -- smoothness
  have hGs : ∀ a : Pnt c₁ C₁, ContDiffAt ℝ ∞ (G a.1.1) a.x := fun a ↦ by
    have h1 : ContDiffAt ℝ ∞ (fun y ↦ p a y + r a) a.x := by fun_prop
    have := (tF.smooth a).add h1
    refine this.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    change G a.1.1 y = gF (p a) (r a) (G a.1.1) y + (p a y + r a)
    rw [gF]
    ring
  have hZs : ∀ (a : Pnt c₁ C₁) j, ContDiffAt ℝ ∞ (Z a.1.1 j) a.x := fun a j ↦ by
    have h1 : ContDiffAt ℝ ∞ (fun y ↦ 2 * p a (e j) * G a.1.1 y -
        ((p a (e j) • p a - E a j) y + -s a j)) a.x :=
      (contDiffAt_const.mul (hGs a)).sub (by fun_prop)
    have := ((tV j).smooth a).add h1
    refine this.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    simp only [gV]
    ring
  -- the derivative of the scalar in the gauge
  have dF : ∀ (a : Pnt c₁ C₁) (d : ℝ²), |fderiv ℝ (gF (p a) (r a) (G a.1.1)) a.x d| ≤
      (1 + C) * θ * a.b * ‖d‖ := by
    intro a d
    obtain ⟨K, hK⟩ := hgFl a
    have hb := a.b_pos
    have hla := a.l_pos
    have h1 := hder a θ _ K _ d hθ hK (hF a)
    have h2 : |smo a.1.1.l θ (fun y ↦ fderiv ℝ (gF (p a) (r a) a.1.1.F) y d) a.x| ≤
        θ * a.b * ‖d‖ := by
      refine abs_smo_le (hl a) hθ (locInt_fderiv hK d) (hx a) (.of_forall fun y hy ↦ ?_)
      rw [fderiv_gF (a.1.1.h.diff_F y (a.1.1.h.ball_subset a.2 (by linarith) hy))]
      exact (ContinuousLinearMap.le_opNorm _ d).trans (mul_le_mul_of_nonneg_right
        (a.1.1.h.fderiv_near a.2 (by linarith) hy) (norm_nonneg d))
    rw [(eF a).fderiv_eq]
    have h3 : C * (θ ^ 2 * (a.b * a.l)) * ‖d‖ / a.l ≤ C * θ * a.b * ‖d‖ := by
      rw [show C * (θ ^ 2 * (a.b * a.l)) * ‖d‖ / a.l = C * (θ * θ) * a.b * ‖d‖ by field_simp]
      gcongr
      nlinarith
    have h4 := abs_le.1 (h1.trans h3)
    have h5 := abs_le.1 h2
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨G, Z, 1 + C, by positivity, ⟨p, r, E, s, hE, tF, tV⟩, fun a ↦
    ⟨hZs a, hGs a, fun d ↦ ?_, ?_, ?_, fun K hK j ↦ ?_⟩⟩
  · -- the lower bound for the defect
    have hb := a.b_pos
    have hla := a.l_pos
    have hdG := (hGs a).differentiableAt (by simp)
    have hdZ : ∀ j, DifferentiableAt ℝ (Z a.1.1 j) a.x := fun j ↦
      (hZs a j).differentiableAt (by simp)
    rw [← qs_gauge (p := p a) (r := r a) (s := s a) hdG hdZ (hE a) d, qs]
    beta_reduce
    choose KV hKV using hgVl a
    set g : Fin 2 → ℝ² → ℝ := fun j ↦
      gV (p a) (p a (e j)) (E a j) (s a j) a.1.1.F (comps a.1.1.V j) with hg
    have h1 : ∀ j, |fderiv ℝ (gV (p a) (p a (e j)) (E a j) (s a j) (G a.1.1) (Z a.1.1 j)) a.x d -
        smo a.1.1.l θ (fun y ↦ fderiv ℝ (g j) y d) a.x| ≤ C * M * θ * a.b ^ 2 * ‖d‖ := fun j ↦ by
      have h2 := hder a θ (g j) (KV j) _ d hθ (hKV j) (hV a j)
      rw [(eV a j).fderiv_eq]
      refine h2.trans (le_of_eq ?_)
      change C * (M * θ * (a.b ^ 2 * a.l)) * ‖d‖ / a.l = _
      field_simp
    have hdj : ∀ j, |d j| ≤ ‖d‖ := fun j ↦ by simpa using PiLp.norm_apply_le d j
    have h2 : ∀ j, |(fderiv ℝ (gV (p a) (p a (e j)) (E a j) (s a j) (G a.1.1) (Z a.1.1 j)) a.x d -
        smo a.1.1.l θ (fun y ↦ fderiv ℝ (g j) y d) a.x) * d j| ≤ C * M * θ * a.b ^ 2 * ‖d‖ ^ 2 :=
      fun j ↦ by
        rw [abs_mul, pow_two ‖d‖, ← mul_assoc]
        exact mul_le_mul (h1 j) (hdj j) (abs_nonneg _) (by positivity)
    have h3 : c₁ * (9 / 16) * a.b ^ 2 * ‖d‖ ^ 2 ≤
        smo a.1.1.l θ (fun y ↦ d 0 * fderiv ℝ (g 0) y d + d 1 * fderiv ℝ (g 1) y d) a.x := by
      refine le_smo (hl a) hθ ((locInt_mul _ (locInt_fderiv (hKV 0) d)).add
        (locInt_mul _ (locInt_fderiv (hKV 1) d))) (hx a) ?_
      filter_upwards [a.1.1.h.form (x := a.x) (s := s a) (hE a), a.1.1.h.defect] with y h4 h5 hy
      have hyΩ := a.1.1.h.ball_subset a.2 (by linarith) hy
      have h6 := h4 hyΩ d
      have h7 := (h5 hyΩ d).1
      have h8 := abs_le.1 (a.1.1.h.near hy)
      have h9 : 3 / 4 * a.b ≤ a.1.1.R.β y := by
        have : θ * a.b ≤ 1 / 4 * a.b := by gcongr
        have h10 : -(θ * a.b) ≤ a.1.1.R.β y - a.b := h8.1
        linarith
      have h11 : 9 / 16 * a.b ^ 2 ≤ a.1.1.R.β y ^ 2 := by nlinarith
      have h12 : c₁ * (9 / 16) * a.b ^ 2 * ‖d‖ ^ 2 ≤ c₁ * a.1.1.R.β y ^ 2 * ‖d‖ ^ 2 := by
        rw [mul_assoc c₁]
        gcongr
      have h13 : d 0 * fderiv ℝ (g 0) y d + d 1 * fderiv ℝ (g 1) y d =
          qs a.1.1.F (comps a.1.1.V) y d +
            ((fderiv ℝ a.1.1.F y - fderiv ℝ a.1.1.F a.x) d) ^ 2 := by
        rw [← h6, mul_comm (d 0), mul_comm (d 1)]
      rw [Pi.add_apply, h13]
      nlinarith [sq_nonneg ((fderiv ℝ a.1.1.F y - fderiv ℝ a.1.1.F a.x) d)]
    rw [smo_add (hl a) hθ (locInt_mul _ (locInt_fderiv (hKV 0) d))
      (locInt_mul _ (locInt_fderiv (hKV 1) d)), smo_const_mul, smo_const_mul] at h3
    have h4 := abs_le.1 (h2 0)
    have h5 := abs_le.1 (h2 1)
    have h6 : fderiv ℝ (gF (p a) (r a) (G a.1.1)) a.x d ^ 2 ≤
        (1 + C) ^ 2 * θ * a.b ^ 2 * ‖d‖ ^ 2 := by
      have h7 := abs_le.1 (dF a d)
      calc _ ≤ ((1 + C) * θ * a.b * ‖d‖) ^ 2 := sq_le_sq' h7.1 h7.2
        _ = (1 + C) ^ 2 * (θ * θ) * a.b ^ 2 * ‖d‖ ^ 2 := by ring
        _ ≤ _ := by gcongr; nlinarith
    have h7 : (2 * C * M + (1 + C) ^ 2) * θ * (a.b ^ 2 * ‖d‖ ^ 2) ≤
        c₁ / 16 * (a.b ^ 2 * ‖d‖ ^ 2) := by gcongr
    exact lower_aux (mul_assoc (c₁ * (9 / 16)) _ _ ▸ h3) h4.1 h5.1 h6 (by linarith)
  · -- the values
    have h1 : gF (p a) (r a) (G a.1.1) a.x = G a.1.1 a.x - a.1.1.F a.x := by
      simp [gF, hr]; ring
    rw [← h1, (eF a).eq_of_nhds]
    have hb := a.b_pos
    have hla := a.l_pos
    obtain ⟨K, hK⟩ := hgFl a
    refine (abs_smo_le (hl a) hθ (locInt_of_lip hK) (hx a) (.of_forall (hF a))).trans ?_
    gcongr
    nlinarith
  · have h1 := fderiv_gF (p := p a) (r := r a) ((hGs a).differentiableAt (by simp))
    have hb := a.b_pos
    rw [show fderiv ℝ a.1.1.F a.x = p a from rfl, ← h1]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ (dF a d).trans ?_
    have : (1 + C) * θ ≤ 1 + C := mul_le_of_le_one_right (by positivity) (by linarith)
    gcongr
  · exact smo_lip a hC0 hθ (by linarith) (hder a θ) hK j

end Confinement
