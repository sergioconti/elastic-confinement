/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Change
import Confinement.Strips.EdgeStrip
import Confinement.Strips.PieceKnots

/-!
# The strips near a junction

[CM], Lemma 6.4. We measure lengths from the center `(xO, yO)` of the junction, in units `w`,
heights in units `w λ` and vectors in units `w λ²`. In the original coordinates (6.10) each smooth
piece of the strip is then a member of the fixed smooth family of `exists_piece`. The parameters `θ`
are at most `C ζ`, where `C` does not depend on `w` and `λ`.
-/

open Set Filter MeasureTheory intervalIntegral Topology Metric
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Edge

open Six Pc

/-- The parameters of a strip: `y` is the ordinate of the center of the junction, `α` and `γ` are
the coefficients in (6.6). -/
noncomputable def par (d ν σ w l y α γ : ℝ) (P : Six.Par) : Th :=
  ((P, (y / w) • P.2), (α - ν * γ * d, σ * γ * l))

/-- The coordinates on the ruling through a point. -/
noncomputable def rul (w y : ℝ) (P : Six.Par) (q : ℝ²) : ℝ² :=
  !₂[Ruled.par (ql P.2) (w⁻¹ • q), (q 1 - y) / w]

/-- The point in the units of the junction, whose center has the coordinates `(-m y, y)`. -/
noncomputable def loc (w y m : ℝ) (x : ℝ²) : ℝ² := !₂[(x 0 + m * y) / w, (x 1 - y) / w]

variable {n : ℕ} {d ν σ w l y α γ b c : ℝ} {P : Six.Par}

lemma ql_smul (t : ℝ) (β : Fin 3 → ℝ) (s : ℝ) : ql (t • β) s = t * ql β s := by
  simp [ql]
  ring

/-- **The strip in the coordinates on the rulings.** -/
theorem L_ruled {a S Z r : ℝ} {ψ₀ : ℝ → ℝ} (H : LB ψ₀) (hw : 0 < w)
    (O : Ruled.Ord (ql P.2) S Z r) {q : ℝ²} (hq : |q 1| < w * r)
    (h : Same b c ψ₀ (rul w y P q 0)) : T (P, (y / w) • P.2) (rul w y P q) = q 0 / w ∧ L a b c ψ₀
    (P, (y / w) • P.2) none (rul w y P q) = Ruled.F a (ψ ψ₀ P) (ql P.2) (w⁻¹ • q) ∧ ∀ j, L a b c ψ₀
    (P, (y / w) • P.2) (some j) (rul w y P q) = Ruled.W a (ψ ψ₀ P) (ql P.2) j (w⁻¹ • q) := by
  obtain ⟨u, hu⟩ : ∃ u : Pr, u = (P, (y / w) • P.2) := ⟨_, rfl⟩
  have hs : ∀ j : Fin 2, (w⁻¹ • q) j = q j / w := fun j ↦ by
    change w⁻¹ * q j = _
    rw [inv_mul_eq_div]
  have hq' : |(w⁻¹ • q) 1| ≤ r := by
    rw [hs, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    linarith
  obtain ⟨v, hv⟩ : ∃ v, v = Ruled.par (ql P.2) (w⁻¹ • q) := ⟨_, rfl⟩
  have e0 : rul w y P q 0 = v := hv ▸ rfl
  have e1 : rul w y P q 1 = (q 1 - y) / w := rfl
  have ps := O.par_spec hq'
  rw [← hv, hs, hs] at ps
  have hz : ∀ s, z u s = ql P.2 s := fun s ↦ by rw [z, hu]
  have hτ : ∀ s, τ u s = s + y / w * ql P.2 s := fun s ↦ by rw [τ, hu, ql_smul]
  have hT : T u (rul w y P q) = q 0 / w := by
    rw [T, e0, e1, hz, hτ, ps]
    field_simp
    ring
  -- both sides are integrals over the rulings to the left
  have key : ∀ k, L a b c ψ₀ u k (rul w y P q) = Ruled.F a (da a ψ₀ u k) (ql P.2) (w⁻¹ • q) :=
    fun k ↦ by
    have hk := (f_da (a := a) (ψ₀ := ψ₀) H k).lb u
    obtain ⟨h1, h2, h3⟩ := I_eq (a := a) H u k h
    have i1 := (hk.mul (ql_lb P.2)).int a v
    have i2 : IntervalIntegrable (fun s ↦ da a ψ₀ u k s * s) volume a v :=
      (hk.mul (.of_continuous continuous_id)).int a v
    rw [L, h1, h2, h3, hT, e0, e1, Ruled.F, Ruled.R, ← hv, hs, hs]
    simp only [hz, hτ]
    have e2 : ∫ s in a..v, da a ψ₀ u k s * (s + y / w * ql P.2 s) =
        (∫ s in a..v, da a ψ₀ u k s * s) + (∫ s in a..v, da a ψ₀ u k s * ql P.2 s) * (y / w) := by
      rw [← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_add i2 (i1.mul_const _)]
      exact integral_congr fun s _ ↦ by ring
    have e3 : ∫ s in a..v, da a ψ₀ u k s * (q 0 / w - s - ql P.2 s * (q 1 / w)) =
        (∫ s in a..v, da a ψ₀ u k s) * (q 0 / w) - (∫ s in a..v, da a ψ₀ u k s * s) -
          (∫ s in a..v, da a ψ₀ u k s * ql P.2 s) * (q 1 / w) := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_sub ((hk.int _ _).mul_const _) i2,
        ← intervalIntegral.integral_sub (((hk.int _ _).mul_const _).sub i2) (i1.mul_const _)]
      exact integral_congr fun s _ ↦ by ring
    rw [e2, e3]
    ring
  rw [← hu]
  refine ⟨hT, ?_, fun j ↦ ?_⟩
  · rw [key]
    congr 1
    rw [hu]
    rfl
  · rw [key, Ruled.W]
    congr 1
    funext s
    rw [hu]
    fin_cases j <;> simp [da, pa, Ruled.dens, Ruled.g₀, Ruled.g₁, ψa, z]

/-- **The strip in the original coordinates.** The left-hand sides are the image of the point under
(6.10), and the scalar and the vector there. -/
theorem near_eq {S S' Z r : ℝ} (hν : ν ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hw : 0 < w) (O : Ruled.Ord (ql P.2) S Z r) {F : ℝ² → ℝ} {V : ℝ² → ℝ²}
    {q : ℝ²} (hF : F q = Edge.G n d ν σ w l P q) (hV : ∀ j, V q j = Edge.Z n d ν σ w l P j q)
    (hq : |q 1| < w * r) (h : Same b c (chain n) (rul w y P q 0)) (hS : S' = -(2 * n + 1)) :
    loc w y (α - ν * γ * d) (Chg.map α γ F V q) =
    Pc.pt S' b c (chain n) (par d ν σ w l y α γ P) (rul w y P q) ∧ Chg.sc γ F V q =
    ν * d * q 1 + σ * (w * l) * gg S' b c (chain n) (par d ν σ w l y α γ P) (rul w y P q) ∧
    Chg.ve α V q 0 = w * l ^ 2 * vv S' b c (chain n) (par d ν σ w l y α γ P) (rul w y P q) 0 ∧
    Chg.ve α V q 1 = 2 * ν * d * Chg.sc γ F V q - d ^ 2 * q 1 +
    w * l ^ 2 * vv S' b c (chain n) (par d ν σ w l y α γ P) (rul w y P q) 1 := by
  obtain ⟨h1, h2, h3⟩ := L_ruled (a := S') (b := b) (c := c) (y := y) (chain_prof n).lb hw O hq h
  have eF : Edge.F n σ w l P q = σ * (w * l) *
      L S' b c (chain n) (P, (y / w) • P.2) none (rul w y P q) := by rw [Edge.F, h2, hS]
  have eW : ∀ j, Edge.W n w l P j q =
      w * l ^ 2 * L S' b c (chain n) (P, (y / w) • P.2) (some j) (rul w y P q) := fun j ↦ by
    rw [Edge.W, h3, hS]
  have v0 : V q 0 = Edge.W n w l P 0 q := by rw [hV, Edge.Z, ite_eq_left rfl, add_zero]
  have v1 : V q 1 = Edge.W n w l P 1 q + (2 * ν * d * Edge.F n σ w l P q + d ^ 2 * q 1) := by
    rw [hV, Edge.Z, ite_eq_right one_ne_zero]
  have hG : F q = ν * d * q 1 + Edge.F n σ w l P q := hF
  have r1 : rul w y P q 1 = (q 1 - y) / w := rfl
  obtain ⟨L₀, hL₀⟩ : ∃ L₀, L₀ = L S' b c (chain n) (P, (y / w) • P.2) none (rul w y P q) := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ :
      ∃ L₁, L₁ = L S' b c (chain n) (P, (y / w) • P.2) (some 0) (rul w y P q) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ :
      ∃ L₂, L₂ = L S' b c (chain n) (P, (y / w) • P.2) (some 1) (rul w y P q) := ⟨_, rfl⟩
  rw [eF] at hG v1
  rw [eW] at v0 v1
  rw [← hL₀] at hG v1
  rw [← hL₁] at v0
  rw [← hL₂] at v1
  have m0 : Chg.map α γ F V q 0 = q 0 + (-(α * q 1) + γ * F q + γ ^ 2 / 4 * V q 0) := by
    simp [Chg.map, Chg.s, e]
  have m1 : Chg.map α γ F V q 1 = q 1 := by simp [Chg.map, e]
  have g1 :
      gg S' b c (chain n) (par d ν σ w l y α γ P) (rul w y P q) = L₀ + σ * γ * l / 2 * L₁ := by
    rw [hL₀, hL₁]; rfl
  have w0 : vv S' b c (chain n) (par d ν σ w l y α γ P) (rul w y P q) 0 = L₁ := by rw [hL₁]; rfl
  have w1 :
      vv S' b c (chain n) (par d ν σ w l y α γ P) (rul w y P q) 1 = L₂ + (α - ν * γ * d) * L₁ := by
    rw [hL₁, hL₂]; rfl
  have p0 : Pc.pt S' b c (chain n) (par d ν σ w l y α γ P) (rul w y P q) 0 =
      q 0 / w - (α - ν * γ * d) * ((q 1 - y) / w) + σ * γ * l * L₀ + (σ * γ * l) ^ 2 / 4 * L₁ := by
    rw [hL₀, hL₁, ← h1, ← r1]
    rfl
  have s0 : Chg.sc γ F V q = F q + γ / 2 * V q 0 := rfl
  have t0 : Chg.ve α V q 0 = V q 0 := rfl
  have t1 : Chg.ve α V q 1 = V q 1 + α * V q 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · change (Chg.map α γ F V q 0 + (α - ν * γ * d) * y) / w =
        Pc.pt S' b c (chain n) (par d ν σ w l y α γ P) (rul w y P q) 0
      rw [m0, p0, hG, v0]
      field_simp
      linear_combination -(γ ^ 2 * l ^ 2 * w * L₁) * hσ
    · change (Chg.map α γ F V q 1 - y) / w = (q 1 - y) / w
      rw [m1]
  · rw [s0, g1, hG, v0]
    linear_combination -(w * l ^ 2 * γ / 2 * L₁) * hσ
  · rw [t0, w0, v0]
  · rw [t1, s0, w1, hG, v0, v1]
    linear_combination -(2 * d ^ 2 * q 1) * hν

/-- **The size of the parameters.** -/
theorem par_le {K Y A ζ : ℝ} (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (hν : ν = 1 ∨ ν = -1) (hσ : σ = 1 ∨ σ = -1) (hw : 0 < w) (hw1 : w ≤ 1)
    (hl : 0 < l) (hl1 : l ≤ 1) (hζ : 0 ≤ ζ) (hd : |d| ≤ A) (hP : ‖P‖ ≤ K * (ζ * w)) (hy : |y| ≤ Y)
    (hα : |α| ≤ ζ) (hγ : |γ| ≤ 2 * ζ) : ‖par d ν σ w l y α γ P‖ ≤ (K + K * Y + 2 * A + 2) * ζ := by
  have hA : 0 ≤ A := (abs_nonneg d).trans hd
  have hν1 : |ν| = 1 := by rcases hν with rfl | rfl <;> simp
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have k0 : 0 ≤ K * ζ := by positivity
  have k1 : 0 ≤ K * Y * ζ := by positivity
  have k2 : 0 ≤ A * ζ := by positivity
  have h1 : ‖P‖ ≤ K * ζ := hP.trans (by
    calc K * (ζ * w) ≤ K * (ζ * 1) := by gcongr
      _ = K * ζ := by ring)
  have h2 : ‖(y / w) • P.2‖ ≤ K * Y * ζ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hw]
    calc |y| / w * ‖P.2‖ ≤ Y / w * (K * (ζ * w)) := by
          gcongr
          exact (norm_snd_le P).trans hP
      _ = K * Y * ζ := by field_simp
  have h3 : |α - ν * γ * d| ≤ ζ + 2 * (A * ζ) := by
    refine (abs_sub _ _).trans (add_le_add hα ?_)
    rw [abs_mul, abs_mul, hν1, one_mul]
    calc |γ| * |d| ≤ 2 * ζ * A := by gcongr
      _ = 2 * (A * ζ) := by ring
  have h4 : |σ * γ * l| ≤ 2 * ζ := by
    rw [abs_mul, abs_mul, hσ1, one_mul, abs_of_pos hl]
    calc |γ| * l ≤ 2 * ζ * 1 := by gcongr
      _ = 2 * ζ := mul_one _
  have e : (K + K * Y + 2 * A + 2) * ζ = K * ζ + K * Y * ζ + 2 * (A * ζ) + 2 * ζ := by ring
  rw [e]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · exact h1.trans (by linarith)
  · exact h2.trans (by linarith)
  · rw [Real.norm_eq_abs]
    exact h3.trans (by linarith)
  · rw [Real.norm_eq_abs]
    exact h4.trans (by linarith)

/-- The point with given coordinates on the rulings. Outside of the teeth the rulings are orthogonal
to the edge. -/
theorem exists_rul {S Z r : ℝ} (hw : 0 < w) (O : Ruled.Ord (ql P.2) S Z r)
    (x : ℝ) {Y' : ℝ} (hq : |y + w * Y'| < w * r) :
    ∃ q : ℝ², q 1 = y + w * Y' ∧ (1 / 4 ≤ |x| → q 0 = w * x) ∧ rul w y P q = !₂[x, Y'] := by
  refine ⟨!₂[w * (x + ql P.2 x * (w⁻¹ * (y + w * Y'))), y + w * Y'], rfl, fun hx ↦ ?_, ?_⟩
  · change w * (x + ql P.2 x * _) = _
    rw [ql, χ_zero hx, zero_mul, zero_mul, add_zero]
  have h1 :
      Ruled.par (ql P.2) (w⁻¹ • !₂[w * (x + ql P.2 x * (w⁻¹ * (y + w * Y'))), y + w * Y']) = x := by
    refine O.par_eq ?_ ?_
    · change |w⁻¹ * (y + w * Y')| ≤ r
      rw [abs_mul, abs_of_pos (inv_pos.2 hw), inv_mul_le_iff₀ hw]
      exact hq.le
    · change w⁻¹ * (w * _) = _
      rw [inv_mul_cancel_left₀ hw.ne']
      rfl
  ext i
  fin_cases i
  · exact h1
  · change (y + w * Y' - y) / w = Y'
    field_simp
    ring

/-- **[CM], Lemma 6.4.** Close to a junction, in the original coordinates and in the units
`w, w λ, w λ²`, the piece of the strip with the density `c` is a member of the family `G, V`, which
does not depend on the strip. -/
theorem near {S S' Z r : ℝ} {K : Set ℝ²} {ρ r' : ℝ} {G : Th × ℝ² → ℝ} {W : Th × ℝ² → ℝ²}
  (H : IsPiece S' b c (chain n) K ρ r' G W) (hS : S' = -(2 * n + 1)) (hν : ν = 1 ∨ ν = -1)
  (hσ : σ = 1 ∨ σ = -1) (hw : 0 < w) (O : Ruled.Ord (ql P.2) S Z r) {F : ℝ² → ℝ} {V : ℝ² → ℝ²}
  {q : ℝ²} (hF : F q = Edge.G n d ν σ w l P q) (hV : ∀ j, V q j = Edge.Z n d ν σ w l P j q)
  (hq : |q 1| < w * r) (hθ : ‖par d ν σ w l y α γ P‖ < ρ)
  (hK : rul w y P q ∈ K) (h : Same b c (chain n) (rul w y P q 0)) :
    let θ := par d ν σ w l y α γ P
    let p := loc w y (α - ν * γ * d) (Chg.map α γ F V q)
    p = Pc.pt S' b c (chain n) θ (rul w y P q) ∧ p ∈ thickening r' K ∧ Chg.sc γ F V q =
    ν * d * q 1 + σ * (w * l) * G (θ, p) ∧ Chg.ve α V q 0 = w * l ^ 2 * W (θ, p) 0 ∧
    Chg.ve α V q 1 = 2 * ν * d * Chg.sc γ F V q - d ^ 2 * q 1 + w * l ^ 2 * W (θ, p) 1 := by
  have hν2 : ν ^ 2 = 1 := by rcases hν with rfl | rfl <;> norm_num
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hθ' : par d ν σ w l y α γ P ∈ ball (0 : Th) ρ := mem_ball_zero_iff.2 hθ
  obtain ⟨e1, e2, e3, e4⟩ := near_eq (y := y) (α := α) (γ := γ) hν2 hσ2 hw O hF hV hq h hS
  obtain ⟨v1, v2⟩ := H.val _ hθ' _ hK
  have m := H.mem _ hθ' _ hK
  simp only at v1 v2 m
  intro θ p
  have hp : p = Pc.pt S' b c (chain n) θ (rul w y P q) := e1
  refine ⟨hp, ?_⟩
  rw [hp, v1, v2]
  exact ⟨m, e2, e3, e4⟩

end Edge

end Confinement
