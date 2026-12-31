/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Gauge

/-!
# The pairs of two sites close to a junction

[CM], Lemma 6.4, first part. In the gauge in which the pair of the first site is zero, the pair of
the second site is an affine exact pair. We compute its coefficients at an arbitrary point `O`. The
value of the vector is the vector `SiteJet.axis` at `O`. All coefficients have the factor
`1 - r² = τ`. Up to `C ζ τ`, in the natural units, the pair is the translation by
`τ D² (x_b - x_a)`.
-/

open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace SiteJet

variable (r : ℝ) (a b : SiteJet)

/-- The pair of the second site relative to the one of the first site, at the point `O`. Here `G` is
the value of the given scalar at `O` and `g` its slope. -/
noncomputable def rel (O : ℝ²) (G : ℝ) (g : ℝ²) : Aff :=
  ⟨(1 - r) • (b.p - a.p), b.fG r O G - a.fG r O G, (1 - r ^ 2) * dW a b - 2 * r * (1 - r) *
    ((g - a.p) 1 * (b.p - a.p) 0 - (g - a.p) 0 * (b.p - a.p) 1), axis r a b O G 0 g⟩

/-- **The relation between the pairs of two sites**, for a given pair which is affine, with slope
`g`. -/
theorem rel_eq (O y g Z : ℝ²) (G : ℝ) : b.fG r (O + y) (G + ⟪g, y⟫) = a.fG r (O + y) (G + ⟪g, y⟫) +
    (rel r a b O G g).g y ∧ b.fZ r (O + y) (G + ⟪g, y⟫) Z = a.fZ r (O + y) (G + ⟪g, y⟫) Z +
    (2 * (rel r a b O G g).g y) • (r • g + (1 - r) • a.p) + (rel r a b O G g).v y := by
  constructor
  · simp only [Aff.g, rel, fG, inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · ext i
    simp only [Aff.g, Aff.v, rel, axis, dW, fZ, fG, inner_two, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring

/-- The pair (4.3) of a site at the point `O`, for a given pair which is affine: it has the value
`G`, `Z` at `O`, the slope `g` and the infinitesimal rotation `ω`. -/
noncomputable def aff (O : ℝ²) (G : ℝ) (Z g : ℝ²) (ω : ℝ) : Aff :=
  ⟨r • g + (1 - r) • a.p, a.fG r O G,
    r ^ 2 * ω + (1 - r ^ 2) * a.w + r * (1 - r) * (g 0 * a.p 1 - g 1 * a.p 0), a.fZ r O G Z⟩

/-- **The pair of a site is an affine exact pair.** -/
theorem aff_eq (O y g Z : ℝ²) (G ω : ℝ) :
    a.fG r (O + y) (G + ⟪g, y⟫) = (aff r a O G Z g ω).g y ∧
    a.fZ r (O + y) (G + ⟪g, y⟫) (Z + ⟪g, y⟫ • g + ω • J y) = (aff r a O G Z g ω).v y := by
  constructor
  · simp only [Aff.g, aff, fG, inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · ext i
    simp only [Aff.v, aff, fZ, inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring

/-- The base point can be moved. -/
theorem aff_at (O z g Z : ℝ²) (G ω : ℝ) :
    (aff r a O G Z g ω).at z = aff r a (O + z) (G + ⟪g, z⟫) (Z + ⟪g, z⟫ • g + ω • J z) g ω := by
  obtain ⟨h1, h2⟩ := aff_eq r a O z g Z G ω
  ext i
  · rfl
  · exact h1.symm
  · rfl
  · exact congrArg (fun v : ℝ² ↦ v i) h2.symm

/-- **The pair of the second site** is obtained from the pair of the first site by the change of
gauge `rel`. -/
theorem aff_comp (O g Z : ℝ²) (G ω : ℝ) :
    aff r b O G Z g ω = (aff r a O G Z g ω).comp (rel r a b O G g) := by
  ext i
  · simp only [aff, rel, Aff.comp, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [aff, rel, Aff.comp]
    ring
  · simp only [aff, rel, Aff.comp, dW, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [aff, rel, Aff.comp, axis, fZ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul]
    ring

/-- The change of gauge can be moved over the slope of the crease. -/
theorem tilt_comp (O g : ℝ²) (G d : ℝ) (n : ℝ²) : (Aff.tilt (r * d) n).comp
    (rel r a b O G (g + d • n)) = (rel r a b O G g).comp (Aff.tilt (r * d) n) := by
  ext i
  · simp only [rel, Aff.comp, Aff.tilt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · simp only [rel, Aff.comp, Aff.tilt]
    ring
  · simp only [rel, Aff.comp, Aff.tilt, dW, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · simp only [rel, Aff.comp, Aff.tilt, axis, fZ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul]
    ring

/-- **The pair of a site on one side of a crease.** Here `t` is the direction of the crease, and
`g + d J t` is the slope of the given scalar on this side. For the pair with slope `g` the
infinitesimal rotation is `ω`; on the side it is `ω - d ⟪g, t⟫`. -/
theorem aff_side (O g Z t : ℝ²) (G ω d : ℝ) : aff r a O G Z (g + d • J t) (ω - d * ⟪g, t⟫) =
    (aff r a O G Z g ω).comp (Aff.tilt (r * d) (J t)) := by
  ext i
  · simp only [aff, Aff.comp, Aff.tilt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [aff, Aff.comp, Aff.tilt]
    ring
  · simp only [aff, Aff.comp, Aff.tilt, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp [aff, Aff.comp, Aff.tilt]

/-- The estimates (4.4) for two sites. Here `D` is the value of `β` and `l` the length. -/
structure Close (ζ D l : ℝ) (a b : SiteJet) : Prop where
  D_pos : 0 < D
  l_pos : 0 < l
  ζ_nonneg : 0 ≤ ζ
  ζ_le : ζ ≤ 1
  x : ‖b.x - a.x‖ ≤ l
  p : ‖b.p - a.p‖ ≤ ζ * D
  E : |dE a b| ≤ ζ * D * l
  U : ‖dU a b - D ^ 2 • (b.x - a.x)‖ ≤ ζ * D ^ 2 * l
  W : |dW a b| ≤ ζ * D ^ 2

/-- The estimates in the opposite direction. -/
theorem Close.symm {ζ D l : ℝ} {a b : SiteJet} (H : Close ζ D l a b)
    (h1 : 5 * ζ ≤ 1) : Close (5 * ζ) D l b a := by
  obtain ⟨hD, hl, hζ, hζ1, hx, hp, hE, hU, hW⟩ := H
  have hi : |⟪b.p - a.p, b.x - a.x⟫| ≤ ζ * D * l := (abs_real_inner_le_norm _ _).trans (by gcongr)
  have hs : ζ * ζ ≤ ζ := mul_le_of_le_one_right hζ hζ1
  have n0 : 0 ≤ ζ * D := by positivity
  refine ⟨hD, hl, by positivity, h1, by rwa [norm_sub_rev], ?_, ?_, ?_, ?_⟩
  · rw [norm_sub_rev]
    nlinarith
  · have e : dE b a = -dE a b + ⟪b.p - a.p, b.x - a.x⟫ := by
      simp only [dE, inner_two, PiLp.sub_apply]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have : 0 ≤ ζ * D * l := by positivity
    linarith
  · have e : dU b a - D ^ 2 • (a.x - b.x) = -(dU a b - D ^ 2 • (b.x - a.x)) + (2 * dE a b) •
        (b.p - a.p) - ⟪b.p - a.p, b.x - a.x⟫ • (b.p - a.p) + dW a b • J (b.x - a.x) := by
      ext i
      simp only [dU, dE, dW, inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul]
      revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring
    rw [e]
    have k1 : ‖(2 * dE a b) • (b.p - a.p)‖ ≤ 2 * (ζ * D ^ 2 * l) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
      calc 2 * |dE a b| * ‖b.p - a.p‖ ≤ 2 * (ζ * D * l) * (ζ * D) := by gcongr
        _ = 2 * (ζ * ζ * D ^ 2 * l) := by ring
        _ ≤ _ := by gcongr
    have k2 : ‖⟪b.p - a.p, b.x - a.x⟫ • (b.p - a.p)‖ ≤ ζ * D ^ 2 * l := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ ζ * D * l * (ζ * D) := by gcongr
        _ = ζ * ζ * D ^ 2 * l := by ring
        _ ≤ _ := by gcongr
    have k3 : ‖dW a b • J (b.x - a.x)‖ ≤ ζ * D ^ 2 * l := by
      rw [norm_smul, Real.norm_eq_abs, norm_J]
      gcongr
    refine (norm_add_le _ _).trans
      ((add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [norm_neg]
    linarith
  · have e : dW b a = -dW a b := by
      simp only [dW]
      ring
    rw [e, abs_neg]
    have : 0 ≤ ζ * D ^ 2 := by positivity
    linarith

/-- The position of the point `O` and the given pair there. -/
structure At (B D l : ℝ) (a b : SiteJet) (O : ℝ²) (G : ℝ) (g : ℝ²) : Prop where
  one_le : 1 ≤ B
  dist : ‖O - b.x‖ ≤ B * l
  val : |G - a.f - ⟪a.p, O - a.x⟫| ≤ B * D * l
  grad : ‖g - a.p‖ ≤ B * D

/-- **The size of the coefficients.** -/
theorem rel_small {ζ D l B : ℝ} {a b : SiteJet} (H : Close ζ D l a b) {O g : ℝ²} {G : ℝ}
    (K : At B D l a b O G g) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : ‖(rel r a b O G g).p‖ ≤
    (1 - r ^ 2) * (ζ * D) ∧ |(rel r a b O G g).c| ≤ (1 - r ^ 2) * (2 * B * ζ * D * l) ∧
    |(rel r a b O G g).ω| ≤ (1 - r ^ 2) * (5 * B * ζ * D ^ 2) ∧ ‖(rel r a b O G g).b -
    ((1 - r ^ 2) * D ^ 2) • (b.x - a.x)‖ ≤ (1 - r ^ 2) * (8 * B ^ 2 * ζ * D ^ 2 * l) := by
  obtain ⟨hD, hl, hζ, hζ1, hx, hp, hE, hU, hW⟩ := H
  obtain ⟨hB, kd, kv, kg⟩ := K
  have hr2 : 0 ≤ 1 - r := by linarith
  have ht : 1 - r ≤ 1 - r ^ 2 := by nlinarith
  have ht0 : 0 ≤ 1 - r ^ 2 := hr2.trans ht
  have hi : |⟪b.p - a.p, O - b.x⟫| ≤ B * ζ * D * l := (abs_real_inner_le_norm _ _).trans (by
    calc _ ≤ ζ * D * (B * l) := by gcongr
      _ = _ := by ring)
  have n0 : 0 ≤ ζ * D * l := by positivity
  have n1 : ζ * D * l ≤ B * ζ * D * l := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ‖(1 - r) • (b.p - a.p)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hr2]
    gcongr
  · change |b.fG r O G - a.fG r O G| ≤ _
    rw [fG_sub, abs_mul, abs_of_nonneg hr2]
    have := abs_add_le (dE a b) ⟪b.p - a.p, O - b.x⟫
    gcongr
    linarith
  · change |(1 - r ^ 2) * dW a b -
      2 * r * (1 - r) * ((g - a.p) 1 * (b.p - a.p) 0 - (g - a.p) 0 * (b.p - a.p) 1)| ≤ _
    have c : ∀ (z : ℝ²) (i : Fin 2), |z i| ≤ ‖z‖ := fun z i ↦ PiLp.norm_apply_le z i
    have k1 :
        |(g - a.p) 1 * (b.p - a.p) 0 - (g - a.p) 0 * (b.p - a.p) 1| ≤ 2 * (B * ζ * D ^ 2) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a1 := (c (g - a.p) 1).trans kg
      have a2 := (c (g - a.p) 0).trans kg
      have a3 := (c (b.p - a.p) 0).trans hp
      have a4 := (c (b.p - a.p) 1).trans hp
      calc _ ≤ B * D * (ζ * D) + B * D * (ζ * D) := by gcongr
        _ = _ := by ring
    have k2 : |2 * r * (1 - r) * ((g - a.p) 1 * (b.p - a.p) 0 - (g - a.p) 0 * (b.p - a.p) 1)| ≤
        (1 - r ^ 2) * (4 * (B * ζ * D ^ 2)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ 2 * 1 * (1 - r ^ 2) * (2 * (B * ζ * D ^ 2)) := by gcongr
        _ = _ := by ring
    have k3 : |(1 - r ^ 2) * dW a b| ≤ (1 - r ^ 2) * (B * ζ * D ^ 2) := by
      rw [abs_mul, abs_of_nonneg ht0]
      have : ζ * D ^ 2 ≤ B * (ζ * D ^ 2) := le_mul_of_one_le_left (by positivity) hB
      gcongr
      linarith
    refine (abs_sub _ _).trans ((add_le_add k3 k2).trans (le_of_eq (by ring)))
  · have e0 : ∀ a : SiteJet, a.rot 0 = a := fun a ↦ by simp [rot]
    have e := axis_eq r (by positivity : 1 + r ≠ 0) a b 0 0 O G 0 g
    rw [e0, e0] at e
    change ‖axis r a b O G 0 g - _‖ ≤ _
    have e3 : ((1 - r ^ 2) * D ^ 2) • (b.x - a.x) = (1 - r ^ 2) • D ^ 2 • (b.x - a.x) :=
      mul_smul _ _ _
    rw [e, e3, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0]
    refine mul_le_mul_of_nonneg_left ?_ ht0
    obtain ⟨k, hk⟩ : ∃ k, k = 2 * r / (1 + r) := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = (1 - r) / (1 + r) := ⟨_, rfl⟩
    have hk0 : 0 ≤ k := by rw [hk]; positivity
    have hk1 : k ≤ 1 := by rw [hk, div_le_one (by positivity)]; linarith
    have hm0 : 0 ≤ m := by rw [hm]; positivity
    have hm1 : m ≤ 1 := by rw [hm, div_le_one (by positivity)]; linarith
    rw [← hk, ← hm]
    have s1 : ζ * ζ ≤ ζ := mul_le_of_le_one_right hζ hζ1
    have t1 : ‖(k * (G - a.f - ⟪a.p, O - a.x⟫ - dE a b)) • (b.p - a.p)‖ ≤
        2 * B * (ζ * D ^ 2 * l) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
      have q1 : |G - a.f - ⟪a.p, O - a.x⟫ - dE a b| ≤ 2 * B * D * l := by
        refine (abs_sub _ _).trans ?_
        have : ζ * D * l ≤ B * D * l := by gcongr; linarith
        linarith
      calc _ ≤ 1 * (2 * B * D * l) * (ζ * D) := by gcongr
        _ = _ := by ring
    have t2 : ‖(m * ⟪b.p - a.p, O - b.x⟫) • (b.p - a.p)‖ ≤ B * (ζ * D ^ 2 * l) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hm0]
      calc _ ≤ 1 * (B * ζ * D * l) * (ζ * D) := by gcongr
        _ = B * (ζ * ζ * D ^ 2 * l) := by ring
        _ ≤ _ := by gcongr
    have t3 : ‖dW a b • J (O - b.x)‖ ≤ B * (ζ * D ^ 2 * l) := by
      rw [norm_smul, Real.norm_eq_abs, norm_J]
      calc _ ≤ ζ * D ^ 2 * (B * l) := by gcongr
        _ = _ := by ring
    have t4 : ‖(k * (dE a b + ⟪b.p - a.p, O - b.x⟫)) • (g - a.p)‖ ≤
        2 * B ^ 2 * (ζ * D ^ 2 * l) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
      have q1 : |dE a b + ⟪b.p - a.p, O - b.x⟫| ≤ 2 * B * ζ * D * l :=
        (abs_add_le _ _).trans (by linarith)
      calc _ ≤ 1 * (2 * B * ζ * D * l) * (B * D) := by gcongr
        _ = _ := by ring
    have e2 : (k * (G - a.f - ⟪a.p, O - a.x⟫ - dE a b)) • (b.p - a.p) + (m * ⟪b.p - a.p, O - b.x⟫) •
        (b.p - a.p) + dU a b + dW a b • J (O - b.x) - (k * (dE a b + ⟪b.p - a.p, O - b.x⟫)) •
        (g - a.p) + ((0 : ℝ) • J (O - b.x) - (0 : ℝ) • J (O - a.x)) - D ^ 2 • (b.x - a.x) =
        (k * (G - a.f - ⟪a.p, O - a.x⟫ - dE a b)) • (b.p - a.p) + (m * ⟪b.p - a.p, O - b.x⟫) •
        (b.p - a.p) + dW a b • J (O - b.x) + (dU a b - D ^ 2 • (b.x - a.x)) -
        (k * (dE a b + ⟪b.p - a.p, O - b.x⟫)) • (g - a.p) := by
      module
    rw [e2]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hU)) t4).trans ?_)
    have n2 : 0 ≤ ζ * D ^ 2 * l := by positivity
    have q2 : (2 * B + B + B + 1 + 2 * B ^ 2) * (ζ * D ^ 2 * l) ≤ 8 * B ^ 2 * (ζ * D ^ 2 * l) := by
      gcongr
      nlinarith
    linarith

/-- The direction of the strip if the two sites are interchanged. The two axes are not exactly the
same. -/
lemma axis_symm (C g : ℝ²) (G : ℝ) : axis r b a C G 0 g =
    -axis r a b C G 0 g + (2 * (b.fG r C G - a.fG r C G)) • ((1 - r) • (b.p - a.p)) := by
  ext i
  simp only [axis, fZ, fG, inner_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.neg_apply, smul_eq_mul, PiLp.zero_apply]
  ring

end SiteJet

end Confinement
