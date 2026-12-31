/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Frame

/-!
# From the sites to the strips

[CM], Sections 6.1 and 6.4. Consider an edge with sites `a`, `b`, direction `t`, length `ℓ` and cut
`C`. On the two sides of the edge the slope of the given scalar is `g + ν δ J t`, with `ν = ± 1`. In
the gauge of the pair of `a` for the average slope `g`, and in the units of the edge, the pair of
`a` is `(ν d y, d² y e₂)`, and the pair of `b` is the one in Section 6.2, with the same numbers
`p₁, p₂, h, ω, u, u₂` on both sides (`edge_left`, `edge_right`). They are the coefficients of
`eAff`. Their size is in `eAff_small`, and `axis_pos` gives the coordinates of a point on the axis
(4.5).
-/

open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)
open Lift

/-- An affine pair in the units and in the coordinates of the edge. -/
noncomputable def eAff (t : ℝ²) (ℓ D : ℝ) (ρ : Aff) : Aff :=
  ⟨D⁻¹ • fr t ρ.p, ρ.c / (D * ℓ), ρ.ω / D ^ 2, (D ^ 2 * ℓ)⁻¹ • fr t ρ.b⟩

/-- The change of gauge in the units of the edge. -/
theorem eAff_eq {t : ℝ²} (ht : ‖t‖ = 1) {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D) (ρ : Aff) (g₀ : ℝ)
    (v₀ y : ℝ²) : ρ.G (D * ℓ * g₀) y = D * ℓ * (eAff t ℓ D ρ).G g₀ (ℓ⁻¹ • fr t y) ∧ ρ.V (D * ℓ * g₀)
    ((D ^ 2 * ℓ) • un t v₀) y = (D ^ 2 * ℓ) • un t ((eAff t ℓ D ρ).V g₀ v₀ (ℓ⁻¹ • fr t y)) := by
  have e : (eAff t ℓ D ρ).turn t = ρ.unit ℓ (D * ℓ) (D ^ 2 * ℓ) := by
    ext i
    · change un t (D⁻¹ • fr t ρ.p) i = ((ℓ / (D * ℓ)) • ρ.p) i
      rw [un_smul, un_fr ht, show ℓ / (D * ℓ) = D⁻¹ by field_simp]
    · rfl
    · change ρ.ω / D ^ 2 = ρ.ω * ℓ / (D ^ 2 * ℓ)
      field_simp
    · change un t ((D ^ 2 * ℓ)⁻¹ • fr t ρ.b) i = ((D ^ 2 * ℓ)⁻¹ • ρ.b) i
      rw [un_smul, un_fr ht]
  obtain ⟨h1, h2⟩ := ρ.unit_eq hℓ (by positivity : 0 < D * ℓ) (by positivity : 0 < D ^ 2 * ℓ)
      (by ring) g₀ (un t v₀) (ℓ⁻¹ • y)
  obtain ⟨h3, h4⟩ := (eAff t ℓ D ρ).turn_eq ht g₀ v₀ (ℓ⁻¹ • y)
  rw [smul_inv_smul₀ hℓ.ne'] at h1 h2
  rw [h1, h2, ← fr_smul, h3, h4, e]
  exact ⟨rfl, rfl⟩

/-- The pair of the second site in Section 6.2 is the change of gauge with coefficients `p`, `h`,
`ω`, `(u, u₂)`. -/
lemma right_eq (E : Aff) {ν : ℝ} (d : ℝ) (x : ℝ²) : E.G (ν * d * x 1) x = gR d (E.p 0) (E.p 1) E.c
    (ν * x 1) (x 0) (x 1) ∧ E.V (ν * d * x 1) !₂[0, d ^ 2 * x 1] x = !₂[vR₁ d (E.p 0) (E.p 1) E.ω
    (E.b 0) (ν * x 1) (x 0) (x 1), vR₂ d (E.p 0) (E.p 1) E.ω (E.b 1) (ν * x 1) (x 0) (x 1)] := by
  constructor
  · simp only [Aff.G, Aff.g, gR, inner_two]
    ring
  · ext i
    simp only [Aff.V, Aff.v, vR₁, vR₂, inner_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [J] <;> ring

section

variable {r : ℝ} {a b : SiteJet} {C g Z t : ℝ²} {G ω δ ℓ D ν : ℝ}

/-- **The pair of the first site** in the units of the edge, on the side `ν`. -/
theorem edge_left (hν : ν ^ 2 = 1) (hℓ : 0 < ℓ) (hD : 0 < D) (q : ℝ²) :
    phG (a.aff r C G Z g ω) t C ℓ D (fun x ↦ ν * (r * δ / D) * x 1) q =
    (a.aff r C G Z (g + (ν * δ) • J t) (ω - ν * δ * ⟪g, t⟫)).g (q - C) ∧ phV (a.aff r C G Z g ω)
    t C ℓ D (fun x ↦ ν * (r * δ / D) * x 1) (fun x ↦ !₂[0, (r * δ / D) ^ 2 * x 1]) q =
    (a.aff r C G Z (g + (ν * δ) • J t) (ω - ν * δ * ⟪g, t⟫)).v (q - C) := by
  obtain ⟨t1, t2⟩ := tilt_edge (t := t) (ν := ν) (d := r * δ / D) (D := D) (s := 0) (g :=
      ν * (r * δ / D) * (ℓ⁻¹ • fr t (q - C)) 1) (W := 0) (v :=
      !₂[0, (r * δ / D) ^ 2 * (ℓ⁻¹ • fr t (q - C)) 1]) hν hℓ rfl (by ring) (by simp) (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply]
      linear_combination -(2 * (r * δ / D) ^ 2 * (ℓ⁻¹ • fr t (q - C)) 1) * hν)
  have e : ν * (r * δ / D) * D = r * (ν * δ) := by field_simp
  have z : (0 : ℝ²) = (D ^ 2 * ℓ) • un t 0 := by simp [un]
  rw [phG, phV, t1, t2, mul_zero, ← z, e, SiteJet.aff_side]
  obtain ⟨c1, c2⟩ := Aff.comp_eq (a.aff r C G Z g ω) (.tilt (r * (ν * δ)) (J t)) 0 0 (q - C)
  rw [← c1, ← c2]
  simp [Aff.G, Aff.V]

/-- **The pair of the second site** in the units of the edge, on the side `ν`. The numbers are the
same on both sides. -/
theorem edge_right (ht : ‖t‖ = 1) (hν : ν ^ 2 = 1) (hℓ : 0 < ℓ) (hD : 0 < D) {E : Aff}
    (hE : E = eAff t ℓ D (SiteJet.rel r a b C G g)) (q : ℝ²) : phG (a.aff r C G Z g ω)
    t C ℓ D (fun x ↦ gR (r * δ / D) (E.p 0) (E.p 1) E.c (ν * x 1) (x 0) (x 1)) q =
    (b.aff r C G Z (g + (ν * δ) • J t) (ω - ν * δ * ⟪g, t⟫)).g (q - C) ∧ phV (a.aff r C G Z g ω)
    t C ℓ D (fun x ↦ gR (r * δ / D) (E.p 0) (E.p 1) E.c (ν * x 1) (x 0) (x 1))
    (fun x ↦ !₂[vR₁ (r * δ / D) (E.p 0) (E.p 1) E.ω (E.b 0) (ν * x 1) (x 0) (x 1),
    vR₂ (r * δ / D) (E.p 0) (E.p 1) E.ω (E.b 1) (ν * x 1) (x 0) (x 1)]) q =
    (b.aff r C G Z (g + (ν * δ) • J t) (ω - ν * δ * ⟪g, t⟫)).v (q - C) := by
  obtain ⟨t1, t2⟩ := tilt_edge (t := t) (ν := ν) (d := r * δ / D) (D := D) (s := 0) (g :=
      ν * (r * δ / D) * (ℓ⁻¹ • fr t (q - C)) 1) (W := 0) (v :=
      !₂[0, (r * δ / D) ^ 2 * (ℓ⁻¹ • fr t (q - C)) 1]) hν hℓ rfl (by ring) (by simp) (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply]
      linear_combination -(2 * (r * δ / D) ^ 2 * (ℓ⁻¹ • fr t (q - C)) 1) * hν)
  have e : ν * (r * δ / D) * D = r * (ν * δ) := by field_simp
  have z : (0 : ℝ²) = (D ^ 2 * ℓ) • un t 0 := by simp [un]
  rw [mul_zero, ← z, e] at t2
  rw [mul_zero, e] at t1
  obtain ⟨r1, r2⟩ := right_eq E (ν := ν) (r * δ / D) (ℓ⁻¹ • fr t (q - C))
  obtain ⟨s1, s2⟩ :=
    eAff_eq ht hℓ hD (SiteJet.rel r a b C G g) (ν * (r * δ / D) * (ℓ⁻¹ • fr t (q - C)) 1)
      !₂[0, (r * δ / D) ^ 2 * (ℓ⁻¹ • fr t (q - C)) 1] (q - C)
  rw [← hE] at s1 s2
  rw [phG, phV, ← r1, ← r2, ← s1, ← s2, t1, t2, SiteJet.aff_side, SiteJet.aff_comp r a b]
  obtain ⟨c1, c2⟩ := Aff.comp_eq ((a.aff r C G Z g ω).comp (SiteJet.rel r a b C G g))
      (.tilt (r * (ν * δ)) (J t)) 0 0 (q - C)
  obtain ⟨c3, c4⟩ := Aff.comp_eq (a.aff r C G Z g ω)
      (SiteJet.rel r a b C G g) ((Aff.tilt (r * (ν * δ)) (J t)).G 0 (q - C))
      ((Aff.tilt (r * (ν * δ)) (J t)).V 0 0 (q - C)) (q - C)
  rw [← c3, ← c4, ← c1, ← c2]
  simp [Aff.G, Aff.V]

/-- **The coordinates of a point on the axis** (4.5), up to an error. Here `x`, `y` are the
coordinates of the point. -/
theorem axis_pos (ht : ‖t‖ = 1) (hℓ : 0 < ℓ) (hD : 0 < D) {E : Aff}
    (hE : E = eAff t ℓ D (SiteJet.rel r a b C G g)) (hu : E.b 0 ≠ 0) {O : ℝ²} {η : ℝ}
    (h : ⟪SiteJet.axis r a b C G 0 (g + (ν * δ) • J t), O - C⟫ = η) : (ℓ⁻¹ • fr t (O - C)) 0 =
    -((E.b 1 / E.b 0 - ν * cc (E.b 0) E.c * (r * δ / D)) * (ℓ⁻¹ • fr t (O - C)) 1) +
    η / (D ^ 2 * ℓ ^ 2 * E.b 0) := by
  obtain ⟨x, hx⟩ : ∃ x, x = ℓ⁻¹ • fr t (O - C) := ⟨_, rfl⟩
  have e1 : O - C = ℓ • un t x := by rw [hx, un_smul, un_fr ht, smul_inv_smul₀ hℓ.ne']
  have k := congrArg Aff.b (SiteJet.tilt_comp r a b C g G (ν * δ) (J t))
  have k' : SiteJet.axis r a b C G 0 (g + (ν * δ) • J t) =
      (SiteJet.rel r a b C G g).b - (2 * (SiteJet.rel r a b C G g).c * (r * (ν * δ))) • J t := by
    have k1 : (SiteJet.rel r a b C G (g + (ν * δ) • J t)).b +
        (2 * (SiteJet.rel r a b C G g).c) • (r * (ν * δ)) • J t = (SiteJet.rel r a b C G g).b := by
      have hc : (SiteJet.rel r a b C G (g + (ν * δ) • J t)).c = (SiteJet.rel r a b C G g).c := rfl
      simpa [Aff.comp, Aff.tilt, hc] using k
    rw [smul_smul] at k1
    exact eq_sub_of_add_eq k1
  have b0 : (SiteJet.rel r a b C G g).b = (D ^ 2 * ℓ) • un t E.b := by
    rw [hE]
    change _ = (D ^ 2 * ℓ) • un t ((D ^ 2 * ℓ)⁻¹ • fr t _)
    rw [un_smul, un_fr ht, smul_inv_smul₀ (by positivity)]
  have c0 : (SiteJet.rel r a b C G g).c = D * ℓ * E.c := by
    rw [hE]
    change _ = D * ℓ * (_ / (D * ℓ))
    field_simp
  rw [k', b0, c0, e1] at h
  have i1 : ⟪un t E.b, un t x⟫ = E.b 0 * x 0 + E.b 1 * x 1 := by
    have h' := unit_two ht
    simp only [inner_two, un, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (E.b 0 * x 0 + E.b 1 * x 1) * h'
  have i2 : ⟪J t, un t x⟫ = x 1 := by
    have h' := unit_two ht
    simp only [inner_two, un, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination x 1 * h'
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, i1, i2] at h
  rw [← hx, cc, ← h]
  field_simp
  ring

end

/-- **The size of the numbers of the edge**, [CM], Section 6.1. -/
theorem eAff_small {r ζ B ℓ D G : ℝ} {a b : SiteJet} {C g t : ℝ²} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ht : ‖t‖ = 1) (H : SiteJet.Close ζ D ℓ a b) (K : SiteJet.At B D ℓ a b C G g)
    (hx : b.x - a.x = ℓ • t) {E : Aff} (hE : E = eAff t ℓ D (SiteJet.rel r a b C G g)) :
    |E.b 0 - (1 - r ^ 2)| ≤ 8 * B ^ 2 * ζ * (1 - r ^ 2) ∧ |E.b 1| ≤ 8 * B ^ 2 * ζ * (1 - r ^ 2) ∧
    |E.p 0| ≤ 8 * B ^ 2 * ζ * (1 - r ^ 2) ∧ |E.p 1| ≤ 8 * B ^ 2 * ζ * (1 - r ^ 2) ∧
    |E.c| ≤ 8 * B ^ 2 * ζ * (1 - r ^ 2) ∧ |E.ω| ≤ 8 * B ^ 2 * ζ * (1 - r ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := SiteJet.rel_small r H K hr0 hr1.le
  have hB := K.one_le
  have hD := H.D_pos
  have hℓ := H.l_pos
  have hζ := H.ζ_nonneg
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  have c : ∀ (z : ℝ²) (i : Fin 2), |z i| ≤ ‖z‖ := fun z i ↦ PiLp.norm_apply_le z i
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hp : ∀ i, |E.p i| ≤ 8 * B ^ 2 * ζ * (1 - r ^ 2) := fun i ↦ by
    refine (c _ i).trans ?_
    rw [hE]
    change ‖D⁻¹ • fr t _‖ ≤ _
    rw [norm_smul, norm_fr ht, norm_inv, Real.norm_of_nonneg hD.le, inv_mul_le_iff₀ hD]
    refine h1.trans ?_
    calc (1 - r ^ 2) * (ζ * D) = D * (1 * ζ * (1 - r ^ 2)) := by ring
      _ ≤ D * (8 * B ^ 2 * ζ * (1 - r ^ 2)) := by gcongr; nlinarith
  have hb : ∀ i, |(E.b - (!₂[1 - r ^ 2, 0] : ℝ²)) i| ≤ 8 * B ^ 2 * ζ * (1 - r ^ 2) := fun i ↦ by
    refine (c _ i).trans ?_
    have e : E.b - (!₂[1 - r ^ 2, 0] : ℝ²) = (D ^ 2 * ℓ)⁻¹ •
        fr t ((SiteJet.rel r a b C G g).b - ((1 - r ^ 2) * D ^ 2) • (b.x - a.x)) := by
      rw [fr_sub, smul_sub, hE]
      change (D ^ 2 * ℓ)⁻¹ • fr t _ - _ = _
      congr 1
      have h' := unit_two ht
      have h0 : fr t t = !₂[1, 0] := by
        ext i
        revert i
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
          simp only [fr, inner_two, J, Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact h'
        · ring
      have h1 : (D ^ 2 * ℓ)⁻¹ * ((1 - r ^ 2) * D ^ 2 * ℓ) = 1 - r ^ 2 := by
        obtain ⟨T, hT⟩ : ∃ T, T = 1 - r ^ 2 := ⟨_, rfl⟩
        rw [← hT]
        field_simp
      rw [hx, smul_smul, fr_smul, smul_smul, h1, h0]
      ext i
      revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp
    rw [e, norm_smul, norm_fr ht, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    refine h4.trans (le_of_eq (by ring))
  refine ⟨by simpa using hb 0, by simpa using hb 1, hp 0, hp 1, ?_, ?_⟩
  · rw [hE]
    change |_ / (D * ℓ)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < D * ℓ), div_le_iff₀ (by positivity)]
    refine h2.trans ?_
    calc _ = 2 * B * ζ * (1 - r ^ 2) * (D * ℓ) := by ring
      _ ≤ 8 * B ^ 2 * ζ * (1 - r ^ 2) * (D * ℓ) := by gcongr; linarith
  · rw [hE]
    change |_ / D ^ 2| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < D ^ 2), div_le_iff₀ (by positivity)]
    refine h3.trans ?_
    calc _ = 5 * B * ζ * (1 - r ^ 2) * D ^ 2 := by ring
      _ ≤ 8 * B ^ 2 * ζ * (1 - r ^ 2) * D ^ 2 := by gcongr; linarith

end Confinement
