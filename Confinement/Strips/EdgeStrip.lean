/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Sizes
import Confinement.Strips.Strip

/-!
# The strip in edge units

[CM], Lemma 6.2 with the sizes (6.7). On each side of the crease there is an exact pair which
agrees with the pair of the first site on the left of the chain of teeth and with the one of the
second site, after the change of coordinates (6.6), on the right. The perturbation of the profile is
at most `C ζ w₀` in the units of the tooth, and the length of the strip is fixed in edge units, that
is of order `1 / w₀` teeth.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Edge

open Six

variable (n : ℕ) (d ν σ w l : ℝ) (P : Par)

/-- The reduced fields in edge units: length `w`, height `w l`, vector `w l²`. -/
noncomputable def F (q : ℝ²) : ℝ :=
  σ * (w * l) * Ruled.F (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) (w⁻¹ • q)

noncomputable def W (j : Fin 2) (q : ℝ²) : ℝ :=
  w * l ^ 2 * Ruled.W (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) j (w⁻¹ • q)

/-- The pair on the side `ν` of the crease. -/
noncomputable def G (q : ℝ²) : ℝ := ν * d * q 1 + F n σ w l P q

noncomputable def Z (j : Fin 2) (q : ℝ²) : ℝ :=
  W n w l P j q + if j = 0 then 0 else 2 * ν * d * F n σ w l P q + d ^ 2 * q 1

variable {n d ν σ w l P}

lemma exact {S L r : ℝ} (hν : ν ^ 2 = 1) (hσ : σ ^ 2 = 1) (hw : 0 < w)
    (D : Ruled.Dens (-(2 * n + 1)) (2 * n + 1) (ψ (chain n) P) S) (O : Ruled.Ord (ql P.2) L L r)
    {q : ℝ²} (hq : |q 1| < w * r) (v : ℝ²) : qs (G n d ν σ w l P) (Z n d ν σ w l P) q v = 0 := by
  have hq' : |(w⁻¹ • q) 1| < r := by
    change |w⁻¹ * q 1| < r
    rw [abs_mul, abs_of_pos (inv_pos.2 hw), inv_mul_lt_iff₀ hw]
    exact hq
  have hs : HasFDerivAt (fun z : ℝ² ↦ w⁻¹ • z) (w⁻¹ • ContinuousLinearMap.id ℝ ℝ²) q :=
    (hasFDerivAt_id q).const_smul w⁻¹
  have k0 := (((D.dens O 0).hasFDerivAt_F O hq').differentiableAt.hasFDerivAt.comp q hs).const_mul
      (w * l ^ 2)
  have k1 := (((D.dens O 1).hasFDerivAt_F O hq').differentiableAt.hasFDerivAt.comp q hs).const_mul
      (w * l ^ 2)
  have k := ((D.hasFDerivAt_F O hq').differentiableAt.hasFDerivAt.comp q hs).const_mul (σ * (w * l))
  have h1 := hasFDerivAt_co 1 q
  have g : HasFDerivAt (G n d ν σ w l P) _ q := (h1.const_mul (ν * d)).add k
  have z0 : HasFDerivAt (Z n d ν σ w l P 0) _ q := k0.add_const 0
  have z1 : HasFDerivAt (Z n d ν σ w l P 1) _ q :=
    k1.add ((k.const_mul (2 * ν * d)).add (h1.const_mul (d ^ 2)))
  have key := D.exact O hq' v
  rw [qs] at key ⊢
  rw [g.fderiv, z0.fderiv, z1.fderiv]
  have e : ∀ L : ℝ² →L[ℝ] ℝ, (L.comp (w⁻¹ • ContinuousLinearMap.id ℝ ℝ²)) v = w⁻¹ * L v :=
    fun L ↦ by simp
  simp only [add_apply, smul_apply, smul_eq_mul, e, show ∀ j, co j v = v j from fun _ ↦ rfl]
  change _ - _ = (0 : ℝ) at key
  obtain ⟨a, ha⟩ :
      ∃ a, a = fderiv ℝ (Ruled.F (-(2 * n + 1)) (ψ (chain n) P) (ql P.2)) (w⁻¹ • q) v := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ℝ,
      ∀ j, b j = fderiv ℝ (Ruled.W (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) j) (w⁻¹ • q) v :=
    ⟨_, fun _ ↦ rfl⟩
  rw [← ha, ← hb, ← hb] at key
  change w * l ^ 2 *
    (w⁻¹ * fderiv ℝ (Ruled.W (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) 0) (w⁻¹ • q) v) * v 0 +
    (w * l ^ 2 * (w⁻¹ * fderiv ℝ (Ruled.W (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) 1) (w⁻¹ • q) v) +
    _) * v 1 - _ = _
  rw [← ha, ← hb, ← hb]
  field_simp
  linear_combination l ^ 2 * key - d ^ 2 * v 1 ^ 2 * hν - l ^ 2 * a ^ 2 * hσ

end Edge

open Lift in
/-- **The strip in edge units.** Here `d` is the slope of the crease, `w` and `l` are `w₀` and `λ`,
and `p₁, p₂, ω, u, u₂, h` are the differences between the pairs of the two sites at the cut. -/
theorem exists_edge_strip (n : ℕ) {D Y : ℝ} (hD : 0 ≤ D) (hY : 0 < Y) :
    ∃ K ζ₀ : ℝ, 0 < K ∧ 0 < ζ₀ ∧ ∀ d ν σ w l p₁ p₂ ω u u₂ h ζ : ℝ, |d| ≤ D → (ν = 1 ∨ ν = -1) →
    (σ = 1 ∨ σ = -1) → 0 < w → w ≤ 1 → 0 < l → l ≤ 1 → u = (2 * n + 1) / 6 * (w * l ^ 2) → u ≤ 1 →
    0 ≤ ζ → ζ ≤ ζ₀ → |p₁| ≤ ζ * u → |p₂| ≤ ζ * u → |ω| ≤ ζ * u → |u₂| ≤ ζ * u → |h| ≤ ζ * u →
    ∃ P : Six.Par, ‖P‖ ≤ K * (ζ * w) ∧ Ruled.Dens (-(2 * n + 1)) (2 * n + 1) (Six.ψ (chain n) P)
    (2 * n + 1 + K * (ζ * w)) ∧ Ruled.Ord (Six.ql P.2) (K * (ζ * w)) (K * (ζ * w)) (Y / w) ∧
    (∀ q : ℝ², |q 1| < Y → ∀ v, qs (Edge.G n d ν σ w l P) (Edge.Z n d ν σ w l P) q v = 0) ∧
    (∀ q : ℝ², |q 1| < Y → q 0 ≤ -((2 * n + 1) * w) → Edge.G n d ν σ w l P q = ν * d * q 1 ∧
    Edge.Z n d ν σ w l P 0 q = 0 ∧ Edge.Z n d ν σ w l P 1 q = d ^ 2 * q 1) ∧
    (∀ q : ℝ², |q 1| < Y → (2 * n + 1) * w ≤ q 0 → Edge.F n σ w l P q = P₁ p₁ u h * q 0 +
    Lift.P₂ p₁ p₂ ω u u₂ h * q 1 + Ap p₁ u h ∧ Edge.W n w l P 0 q = P₁ p₁ u h ^ 2 * q 0 +
    (P₁ p₁ u h * Lift.P₂ p₁ p₂ ω u u₂ h - ωp d ν p₁ p₂ ω u u₂ h) * q 1 + (u + Cp₁ p₁ u h) ∧
    Edge.W n w l P 1 q = (P₁ p₁ u h * Lift.P₂ p₁ p₂ ω u u₂ h + ωp d ν p₁ p₂ ω u u₂ h) * q 0 +
    Lift.P₂ p₁ p₂ ω u u₂ h ^ 2 * q 1 + Cp₂ d ν p₁ p₂ ω u u₂ h) ∧
    ∀ (q : ℝ²) (x : ℝ), |q 1| < Y → (2 * n + 1) * w ≤ q 0 → q 0 = X (u₂ / u) (cc u h) x (q 1)
    (gR d p₁ p₂ h (ν * q 1) x (q 1)) (vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1)) → Edge.G n d ν σ w l P q =
    H (cc u h) (gR d p₁ p₂ h (ν * q 1) x (q 1)) (vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1)) ∧
    Edge.Z n d ν σ w l P 0 q = vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1) ∧ Edge.Z n d ν σ w l P 1 q =
    Z₂ (u₂ / u) (vR₁ d p₁ p₂ ω u (ν * q 1) x (q 1)) (vR₂ d p₁ p₂ ω u₂ (ν * q 1) x (q 1)) := by
  obtain ⟨K, η, hK, hη, H⟩ := exists_strip n
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (2 * n + 1) / 6 := ⟨_, rfl⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hN0 : 0 < N := by rw [hN]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = (8 + 4 * D) * (N + N ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨K * M, min (1 / 4) (min (η / (2 * M)) (η / (2 * M * Y))), by positivity, by positivity,
    fun d ν σ w l p₁ p₂ ω u u₂ h ζ hd hν hσ hw hw1 hl hl1 hu hu1 hζ hζ0 h1 h2 h3 h4 h5 ↦ ?_⟩
  obtain ⟨z1, z2, z3⟩ : ζ ≤ 1 / 4 ∧ ζ ≤ η / (2 * M) ∧ ζ ≤ η / (2 * M * Y) := by
    simpa only [le_min_iff] using hζ0
  rw [le_div_iff₀ (by positivity)] at z2 z3
  rw [← hN] at hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have hν1 : |ν| = 1 := by rcases hν with rfl | rfl <;> simp
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hν2 : ν ^ 2 = 1 := by rcases hν with rfl | rfl <;> norm_num
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨sT, -, s1, s2, s3, s4, s5, s6⟩ :=
    sizes (d := d) (ν := ν) hu0 hu1 hζ z1 hd hν1 h1 h2 h3 h4 h5
  have hζw : 0 ≤ ζ * w := by positivity
  -- the bounds in the units of the tooth
  have l2 : l ^ 2 ≤ 1 := pow_le_one₀ hl.le hl1
  have l4 : l ^ 3 ≤ 1 := pow_le_one₀ hl.le hl1
  have ζ3 : ζ ^ 3 ≤ ζ := by
    have : ζ ^ 2 ≤ 1 := pow_le_one₀ hζ (by linarith)
    calc ζ ^ 3 = ζ * ζ ^ 2 := by ring
      _ ≤ ζ * 1 := by gcongr
      _ = ζ := mul_one _
  have b1 : ∀ {a c : ℝ}, |a| ≤ c * (ζ * u) → 0 ≤ c →
      c ≤ 8 + 4 * D → |a / l| ≤ M * (ζ * w) ∧ |a / l ^ 2| ≤ M * (ζ * w) := by
    intro a c ha hc hcD
    have h0 : c * (ζ * (N * w)) ≤ M * (ζ * w) := by
      rw [hM]
      calc c * (ζ * (N * w)) = c * N * (ζ * w) := by ring
        _ ≤ (8 + 4 * D) * (N + N ^ 2) * (ζ * w) := by gcongr; linarith [sq_nonneg N]
    constructor
    · rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
      calc |a| ≤ c * (ζ * u) := ha
        _ = c * (ζ * (N * w)) * l * l := by rw [hu]; ring
        _ ≤ c * (ζ * (N * w)) * l * 1 := by gcongr
        _ ≤ M * (ζ * w) * l := by rw [mul_one]; gcongr
    · rw [abs_div, abs_of_pos (by positivity : 0 < l ^ 2), div_le_iff₀ (by positivity)]
      calc |a| ≤ c * (ζ * u) := ha
        _ = c * (ζ * (N * w)) * l ^ 2 := by rw [hu]; ring
        _ ≤ M * (ζ * w) * l ^ 2 := by gcongr
  have b2 : ∀ {a c : ℝ}, |a| ≤ c * (ζ ^ 3 * u ^ 2) → 0 ≤ c → c ≤ 8 + 4 * D →
      |a / (w * l)| ≤ M * (ζ * w) ∧ |a / (w * l ^ 2)| ≤ M * (ζ * w) := by
    intro a c ha hc hcD
    have h0 : c * (ζ ^ 3 * (N ^ 2 * w)) ≤ M * (ζ * w) := by
      rw [hM]
      calc c * (ζ ^ 3 * (N ^ 2 * w)) = c * N ^ 2 * (ζ ^ 3 * w) := by ring
        _ ≤ (8 + 4 * D) * (N + N ^ 2) * (ζ * w) := by gcongr; linarith
    constructor
    · rw [abs_div, abs_of_pos (by positivity : 0 < w * l), div_le_iff₀ (by positivity)]
      calc |a| ≤ c * (ζ ^ 3 * u ^ 2) := ha
        _ = c * (ζ ^ 3 * (N ^ 2 * w)) * (w * l) * l ^ 3 := by rw [hu]; ring
        _ ≤ c * (ζ ^ 3 * (N ^ 2 * w)) * (w * l) * 1 := by gcongr
        _ ≤ M * (ζ * w) * (w * l) := by rw [mul_one]; gcongr
    · rw [abs_div, abs_of_pos (by positivity : 0 < w * l ^ 2), div_le_iff₀ (by positivity)]
      calc |a| ≤ c * (ζ ^ 3 * u ^ 2) := ha
        _ = c * (ζ ^ 3 * (N ^ 2 * w)) * (w * l ^ 2) * l ^ 2 := by rw [hu]; ring
        _ ≤ c * (ζ ^ 3 * (N ^ 2 * w)) * (w * l ^ 2) * 1 := by gcongr
        _ ≤ M * (ζ * w) * (w * l ^ 2) := by rw [mul_one]; gcongr
  have bσ : ∀ {a B : ℝ}, |a| ≤ B → |σ * a| ≤ B := fun h ↦ by rwa [abs_mul, hσ1, one_mul]
  have r1 : M * (ζ * w) < η := by
    calc M * (ζ * w) ≤ M * (ζ * 1) := by gcongr
      _ < η := by linarith
  have r2 : M * (ζ * w) * (Y / w) < η := by
    have : M * (ζ * w) * (Y / w) = ζ * (2 * M * Y) / 2 := by field_simp
    rw [this]
    linarith
  obtain ⟨P, p1, p2, p3, -, p5, p6⟩ := H (Y / w) (M * (ζ * w)) (σ * (P₁ p₁ u h / l))
      (σ * (Lift.P₂ p₁ p₂ ω u u₂ h / l)) (ωp d ν p₁ p₂ ω u u₂ h / l ^ 2) (σ * (Ap p₁ u h / (w * l)))
      (Cp₁ p₁ u h / (w * l ^ 2)) (Cp₂ d ν p₁ p₂ ω u u₂ h / (w * l ^ 2)) (by positivity) r1 r2
      (bσ (b1 s1 (by norm_num) (by linarith)).1) (bσ (b1 s2 (by norm_num) (by linarith)).1)
      (b1 s3 (by positivity) (by linarith)).2 (bσ (b2 s4 (by norm_num) (by linarith)).1)
      (b2 (c := 1) (by rwa [one_mul]) zero_le_one (by linarith)).2 (b2 s6 (by positivity) le_rfl).2
  have eK : K * (M * (ζ * w)) = K * M * (ζ * w) := by ring
  rw [eK] at p1 p2 p3
  have hs : ∀ (q : ℝ²) (j : Fin 2), (w⁻¹ • q) j = q j / w := fun q j ↦ by
    change w⁻¹ * q j = _
    rw [inv_mul_eq_div]
  have hr : ∀ {q : ℝ²}, |q 1| < Y → |(w⁻¹ • q) 1| < Y / w := fun hq ↦ by
    rw [hs, abs_div, abs_of_pos hw]
    gcongr
  refine ⟨P, p1, p2,
    p3, fun q hq v ↦ Edge.exact hν2 hσ2 hw p2 p3 (by rwa [mul_div_cancel₀ _ hw.ne']) v,
    fun q hq hq0 ↦ ?_, fun q hq hq0 ↦ ?_, fun q x hq hq0 hx ↦ ?_⟩
  · obtain ⟨f1, f2⟩ := p5 (w⁻¹ • q) (hr hq) (by rw [hs, div_le_iff₀ hw]; linarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [Edge.G, Edge.F, f1]
      ring
    · rw [Edge.Z, Edge.W, f2]
      simp
    · rw [Edge.Z, Edge.W, Edge.F, f1, f2]
      simp
  · obtain ⟨f1, f2, f3⟩ := p6 (w⁻¹ • q) (hr hq) (by rw [hs, le_div_iff₀ hw]; exact hq0)
    refine ⟨?_, ?_, ?_⟩
    · rw [Edge.F, f1, hs, hs]
      field_simp
      linear_combination (P₁ p₁ u h * q 0 + Lift.P₂ p₁ p₂ ω u u₂ h * q 1 + Ap p₁ u h) * hσ2
    · rw [Edge.W, f2, hs, hs, ← hN]
      field_simp
      linear_combination (P₁ p₁ u h ^ 2 * q 0 + P₁ p₁ u h * Lift.P₂ p₁ p₂ ω u u₂ h * q 1) * hσ2 - hu
    · rw [Edge.W, f3, hs, hs]
      field_simp
      linear_combination (P₁ p₁ u h * Lift.P₂ p₁ p₂ ω u u₂ h * q 0 +
        Lift.P₂ p₁ p₂ ω u u₂ h ^ 2 * q 1) * hσ2
  · obtain ⟨f1, f2, f3⟩ := p6 (w⁻¹ • q) (hr hq) (by rw [hs, le_div_iff₀ hw]; exact hq0)
    obtain ⟨g1, g2, g3⟩ := reduced (d := d) (p₂ := p₂) (ω := ω) (u₂ := u₂) hu0.ne'
        (by linarith : T₀ p₁ u h ≠ 0) x (q 1) hx
    have hF : Edge.F n σ w l P q = P₁ p₁ u h * q 0 + Lift.P₂ p₁ p₂ ω u u₂ h * q 1 + Ap p₁ u h := by
      rw [Edge.F, f1, hs, hs]
      field_simp
      linear_combination (P₁ p₁ u h * q 0 + Lift.P₂ p₁ p₂ ω u u₂ h * q 1 + Ap p₁ u h) * hσ2
    refine ⟨?_, ?_, ?_⟩
    · rw [g1, Edge.G, hF]
    · rw [g2, Edge.Z, Edge.W, f2, hs, hs, ← hN]
      simp only [ite_true, add_zero]
      field_simp
      linear_combination (P₁ p₁ u h ^ 2 * q 0 + P₁ p₁ u h * Lift.P₂ p₁ p₂ ω u u₂ h * q 1) * hσ2 - hu
    · rw [g3, Edge.Z, Edge.W, f3, hF, hs, hs]
      simp only [one_ne_zero, ite_false]
      field_simp
      linear_combination (P₁ p₁ u h * Lift.P₂ p₁ p₂ ω u u₂ h * q 0 +
        Lift.P₂ p₁ p₂ ω u u₂ h ^ 2 * q 1) * hσ2

end Confinement
