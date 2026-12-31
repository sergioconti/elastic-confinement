/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Adjust
import Confinement.Strips.EdgeStrip

/-!
# Bounds for a strip in edge units

The gradients of the reduced fields are at most `C λ`, and Lipschitz with constant `C λ / w₀`. With
the slope of the crease the gradients are at most `C`, and the second estimate does not change.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Ruled

variable {a b S Z L r : ℝ} {ψ z : ℝ → ℝ}

lemma norm_comb_le (x y : ℝ) : ‖x • co 0 + y • (co 1 : ℝ² →L[ℝ] ℝ)‖ ≤ |x| + |y| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_co_le 0)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_co_le 1)

/-- The gradient of a strip is bounded and Lipschitz. -/
theorem F_bounds (D : Dens a b ψ S) (O : Ord z Z L r) {q : ℝ²} (hq : |q 1| < r) :
    DifferentiableAt ℝ (F a ψ z) q ∧ ‖fderiv ℝ (F a ψ z) q‖ ≤ S * (1 + Z) * (b - a) ∧
    ∀ q' : ℝ², |q' 1| < r → ‖fderiv ℝ (F a ψ z) q' - fderiv ℝ (F a ψ z) q‖ ≤
    2 * S * (1 + Z) ^ 2 * ‖q' - q‖ := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (D.bdd 0)
  have hZ : 0 ≤ Z := (abs_nonneg _).trans (O.bdd 0)
  have D1 := D.mul O.cont O.bdd
  refine ⟨(D.hasFDerivAt_F O hq).differentiableAt, ?_, fun q' hq' ↦ ?_⟩
  · rw [(D.hasFDerivAt_F O hq).fderiv]
    refine (norm_comb_le _ _).trans ?_
    have h1 := D.prim_le (par z q)
    have h2 := D1.prim_le (par z q)
    rw [g₀, g₁, abs_neg]
    linarith
  · rw [(D.hasFDerivAt_F O hq).fderiv, (D.hasFDerivAt_F O hq').fderiv]
    obtain ⟨v, hv⟩ : ∃ v, v = par z q := ⟨_, rfl⟩
    obtain ⟨v', hv'⟩ : ∃ v', v' = par z q' := ⟨_, rfl⟩
    have hl : |v' - v| ≤ 2 * (1 + Z) * ‖q' - q‖ := by
      rw [hv, hv']
      exact O.par_lip hq.le (O.par_spec hq.le) (O.par_spec hq'.le)
    rw [← hv, ← hv']
    have h1 : ∀ {f : ℝ → ℝ} {S' : ℝ}, Dens a b f S' →
        |(∫ s in a..v', f s) - ∫ s in a..v, f s| ≤ S' * |v' - v| := fun {f S'} D' ↦ by
      have hi := fun b c ↦ integrable_of_bdd D'.meas D'.bdd b c
      rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (f := f) fun s _ ↦ D'.bdd s
    have e : g₀ a ψ v' • co 0 + g₁ a ψ z v' • co 1 - (g₀ a ψ v • co 0 + g₁ a ψ z v • (co 1 :
        ℝ² →L[ℝ] ℝ)) = (g₀ a ψ v' - g₀ a ψ v) • co 0 + (g₁ a ψ z v' - g₁ a ψ z v) • co 1 := by
      ext d
      simp
      ring
    rw [e]
    refine (norm_comb_le _ _).trans ?_
    have k1 := h1 D
    have k2 := h1 D1
    have k3 : |g₁ a ψ z v' - g₁ a ψ z v| ≤ S * Z * |v' - v| := by
      rw [g₁, g₁, neg_sub_neg, abs_sub_comm]
      exact k2
    calc _ ≤ S * |v' - v| + S * Z * |v' - v| := add_le_add k1 k3
      _ = S * (1 + Z) * |v' - v| := by ring
      _ ≤ S * (1 + Z) * (2 * (1 + Z) * ‖q' - q‖) := by gcongr
      _ = _ := by ring

/-- The same in other units. -/
theorem scale_bounds {f : ℝ² → ℝ} {M N t w : ℝ} (hw : 0 < w)
    (H : ∀ q : ℝ², |q 1| < r → DifferentiableAt ℝ f q ∧ ‖fderiv ℝ f q‖ ≤ M ∧ ∀ q' : ℝ²,
    |q' 1| < r → ‖fderiv ℝ f q' - fderiv ℝ f q‖ ≤ N * ‖q' - q‖) {q : ℝ²} (hq : |q 1| < w * r) :
    DifferentiableAt ℝ (fun q ↦ t * f (w⁻¹ • q)) q ∧ ‖fderiv ℝ (fun q ↦ t * f (w⁻¹ • q)) q‖ ≤
    |t| / w * M ∧ Lp (|t| / w ^ 2 * N) (fderiv ℝ fun q ↦ t * f (w⁻¹ • q)) q := by
  have hb : ∀ {q : ℝ²}, |q 1| < w * r → |(w⁻¹ • q) 1| < r := fun {q} h ↦ by
    change |w⁻¹ * q 1| < r
    rw [abs_mul, abs_of_pos (inv_pos.2 hw), inv_mul_lt_iff₀ hw]
    exact h
  have hd : ∀ q : ℝ², |q 1| < w * r →
      HasFDerivAt (fun q ↦ t * f (w⁻¹ • q)) ((t * w⁻¹) • fderiv ℝ f (w⁻¹ • q)) q := fun q h ↦ by
    have h1 : HasFDerivAt (fun z : ℝ² ↦ w⁻¹ • z) (w⁻¹ • ContinuousLinearMap.id ℝ ℝ²) q :=
      (hasFDerivAt_id q).const_smul w⁻¹
    refine (((H _ (hb h)).1.hasFDerivAt.comp q h1).const_mul t).congr_fderiv ?_
    ext d
    simp
    ring
  have ht : ‖t * w⁻¹‖ = |t| / w := by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hw)]; rfl
  refine ⟨(hd q hq).differentiableAt, ?_, ?_⟩
  · rw [(hd q hq).fderiv, norm_smul, ht]
    exact mul_le_mul_of_nonneg_left (H _ (hb hq)).2.1 (by positivity)
  · have ho : ∀ᶠ z : ℝ² in 𝓝 q, |z 1| < w * r :=
      ((co 1).continuous.abs.continuousAt (x := q)).eventually (gt_mem_nhds hq)
    filter_upwards [ho] with z hz
    rw [(hd q hq).fderiv, (hd z hz).fderiv, ← smul_sub, norm_smul, ht]
    have h1 := (H _ (hb hq)).2.2 _ (hb hz)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw)] at h1
    calc _ ≤ |t| / w * (N * (w⁻¹ * ‖z - q‖)) := by gcongr
      _ = _ := by field_simp

end Ruled

namespace Edge

open Six

/-- **Bounds for the reduced fields**, in the units of the edge. -/
theorem bounds (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ w l r Z L : ℝ) (P : Six.Par), |σ| = 1 → 0 < w → 0 < l → l ≤ 1 →
    Ruled.Dens (-(2 * n + 1)) (2 * n + 1) (ψ (chain n) P) (2 * n + 2) → Ruled.Ord (ql P.2) Z L r →
    Z ≤ 1 → ∀ q : ℝ², |q 1| < w * r → (DifferentiableAt ℝ (Edge.F n σ w l P)
    q ∧ ‖fderiv ℝ (Edge.F n σ w l P) q‖ ≤ C * l ∧ Lp (C * l / w) (fderiv ℝ (Edge.F n σ w l P)) q) ∧
    ∀ j, DifferentiableAt ℝ (Edge.W n w l P j) q ∧ ‖fderiv ℝ (Edge.W n w l P j) q‖ ≤ C * l ∧
    Lp (C * l / w) (fderiv ℝ (Edge.W n w l P j)) q := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * n + 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * n + 1 - -(2 * n + 1) := ⟨_, rfl⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  obtain ⟨S', hS'⟩ : ∃ S' : ℝ, S' = S * (2 * (S * b + S * 1 * b)) := ⟨_, rfl⟩
  have hS'0 : 0 ≤ S' := by rw [hS']; positivity
  refine ⟨1 + (S * (1 + 1) * b + 2 * S * (1 + 1) ^ 2) + (S' * (1 + 1) * b + 2 * S' * (1 + 1) ^ 2),
    ?_, fun σ w l r Z L P hσ hw hl hl1 D O hZ q hq ↦ ?_⟩
  · have : 0 ≤ (S * (1 + 1) * b + 2 * S * (1 + 1) ^ 2) +
        (S' * (1 + 1) * b + 2 * S' * (1 + 1) ^ 2) := by positivity
    linarith
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + (S * (1 + 1) * b + 2 * S * (1 + 1) ^ 2) +
      (S' * (1 + 1) * b + 2 * S' * (1 + 1) ^ 2) := ⟨_, rfl⟩
  rw [← hC]
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (O.bdd 0)
  rw [← hS] at D
  have c1 : 0 ≤ S * (1 + 1) * b := by positivity
  have c2 : 0 ≤ 2 * S * (1 + 1) ^ 2 := by positivity
  have c3 : 0 ≤ S' * (1 + 1) * b := by positivity
  have c4 : 0 ≤ 2 * S' * (1 + 1) ^ 2 := by positivity
  have hl2 : l ^ 2 ≤ l := by nlinarith
  -- both parts
  have key : ∀ (f : ℝ → ℝ) (T t : ℝ),
      Ruled.Dens (-(2 * n + 1)) (2 * n + 1) f T → T * (1 + 1) * b ≤ C → 2 * T * (1 + 1) ^ 2 ≤ C →
      |t| ≤ w * l → DifferentiableAt ℝ (fun q ↦ t * Ruled.F (-(2 * n + 1)) f (ql P.2) (w⁻¹ • q)) q ∧
      ‖fderiv ℝ (fun q ↦ t * Ruled.F (-(2 * n + 1)) f (ql P.2) (w⁻¹ • q)) q‖ ≤ C * l ∧
      Lp (C * l / w) (fderiv ℝ fun q ↦ t * Ruled.F (-(2 * n + 1)) f (ql P.2) (w⁻¹ • q)) q :=
    fun f T t D' h1 h2 h3 ↦ by
    have hT : 0 ≤ T := (abs_nonneg _).trans (D'.bdd 0)
    have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ T * (1 + 1) * b).trans h1
    obtain ⟨a1, a2, a3⟩ := Ruled.scale_bounds (t := t) hw (fun q hq ↦ Ruled.F_bounds D' O hq) hq
    refine ⟨a1, a2.trans ?_, a3.mono ?_⟩
    · rw [← hb]
      calc _ ≤ w * l / w * (T * (1 + 1) * b) := by gcongr
        _ ≤ w * l / w * C := by gcongr
        _ = C * l := by field_simp
    · calc _ ≤ w * l / w ^ 2 * (2 * T * (1 + 1) ^ 2) := by gcongr
        _ ≤ w * l / w ^ 2 * C := by gcongr
        _ = C * l / w := by field_simp
  refine ⟨key _ S (σ * (w * l)) D (by linarith) (by linarith)
    (by rw [abs_mul, hσ, one_mul, abs_of_pos (by positivity)]), fun j ↦ ?_⟩
  refine key _ S' (w * l ^ 2) ?_ (by linarith) (by linarith)
    (by rw [abs_of_pos (by positivity)]; gcongr)
  have D' := D.dens O j
  rw [← hb] at D'
  refine ⟨D'.le, D'.meas, fun s ↦ (D'.bdd s).trans ?_, D'.zero⟩
  rw [hS']
  gcongr

/-- A linear combination of two functions and of the second coordinate. -/
lemma comb_bounds {f f' : ℝ² → ℝ} {M N s t Y : ℝ}
    (h : ∀ q : ℝ², |q 1| < Y → DifferentiableAt ℝ f q ∧ ‖fderiv ℝ f q‖ ≤ M ∧ Lp N (fderiv ℝ f) q)
    (h' :
    ∀ q : ℝ², |q 1| < Y → DifferentiableAt ℝ f' q ∧ ‖fderiv ℝ f' q‖ ≤ M ∧ Lp N (fderiv ℝ f') q)
    {q : ℝ²} (hq : |q 1| < Y) : DifferentiableAt ℝ (fun q ↦ f q + (s * f' q + t * q 1))
    q ∧ ‖fderiv ℝ (fun q ↦ f q + (s * f' q + t * q 1)) q‖ ≤ M + (|s| * M + |t|) ∧
    Lp (N + |s| * N) (fderiv ℝ fun q ↦ f q + (s * f' q + t * q 1)) q := by
  have hd : ∀ q : ℝ², |q 1| < Y → HasFDerivAt (fun q ↦ f q + (s * f' q + t * q 1))
      (fderiv ℝ f q + (s • fderiv ℝ f' q + t • co 1)) q := fun q hq ↦ (h q hq).1.hasFDerivAt.add
      (((h' q hq).1.hasFDerivAt.const_mul s).add ((hasFDerivAt_co 1 q).const_mul t))
  refine ⟨(hd q hq).differentiableAt, ?_, ?_⟩
  · rw [(hd q hq).fderiv]
    refine (norm_add_le _ _).trans
      (add_le_add (h q hq).2.1 ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h' q hq).2.1 (abs_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_co_le 1)
  · have ho : ∀ᶠ z : ℝ² in 𝓝 q, |z 1| < Y :=
      ((co 1).continuous.abs.continuousAt (x := q)).eventually (gt_mem_nhds hq)
    filter_upwards [ho, (h q hq).2.2, (h' q hq).2.2] with z hz h1 h2
    rw [(hd q hq).fderiv, (hd z hz).fderiv]
    have e : fderiv ℝ f z + (s • fderiv ℝ f' z + t • co 1) -
        (fderiv ℝ f q + (s • fderiv ℝ f' q + t • (co 1 : ℝ² →L[ℝ] ℝ))) =
        (fderiv ℝ f z - fderiv ℝ f q) + s • (fderiv ℝ f' z - fderiv ℝ f' q) := by
      rw [smul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, add_mul, mul_assoc]
    exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

/-- **Bounds for a strip**, with the slope `d` of the crease. -/
theorem bounds_side (n : ℕ) {A Y C₁ : ℝ} (hA : 0 ≤ A) (hY : 0 < Y) (hC₁ : 0 < C₁) :
    ∃ C ζ₀ : ℝ, 1 ≤ C ∧ 0 < ζ₀ ∧ ∀ (d ν σ w l ζ : ℝ) (P : Six.Par), |d| ≤ A → (ν = 1 ∨ ν = -1) →
    (σ = 1 ∨ σ = -1) → 0 < w → w ≤ 1 → 0 < l → l ≤ 1 → 0 ≤ ζ → ζ ≤ ζ₀ → ‖P‖ ≤ C₁ * (ζ * w) →
    ∀ q : ℝ², |q 1| < Y → (DifferentiableAt ℝ (Edge.G n d ν σ w l P) q ∧ ‖fderiv ℝ
    (Edge.G n d ν σ w l P) q‖ ≤ C ∧ Lp (C * l / w) (fderiv ℝ (Edge.G n d ν σ w l P)) q) ∧
    ∀ j, DifferentiableAt ℝ (Edge.Z n d ν σ w l P j) q ∧ ‖fderiv ℝ (Edge.Z n d ν σ w l P j) q‖ ≤ C ∧
    Lp (C * l / w) (fderiv ℝ (Edge.Z n d ν σ w l P j)) q := by
  obtain ⟨S, hS1, hSq⟩ := exists_ql_bound
  obtain ⟨C₀, hC₀, H⟩ := bounds n
  obtain ⟨C, hC⟩ : ∃ C, C = C₀ + (2 * A * C₀ + (A + A ^ 2)) := ⟨_, rfl⟩
  have hAC : 0 ≤ 2 * A * C₀ := by positivity
  refine ⟨C, min (1 / (2 * S * C₁)) (1 / (2 * S * C₁ * Y)), by rw [hC]; linarith [sq_nonneg A], by
      positivity, fun d ν σ w l ζ P hd hν hσ hw hw1 hl hl1 hζ hζ0 hP ↦ ?_⟩
  obtain ⟨z1, z2⟩ := le_min_iff.1 hζ0
  rw [le_div_iff₀ (by positivity)] at z1 z2
  have hν1 : |ν| = 1 := by rcases hν with rfl | rfl <;> simp
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hP2 : ‖P.2‖ ≤ C₁ * (ζ * w) := (norm_snd_le P).trans hP
  have hs : S * (C₁ * (ζ * w)) ≤ 1 / 2 := by
    calc S * (C₁ * (ζ * w)) ≤ S * (C₁ * (ζ * 1)) := by gcongr
      _ ≤ 1 / 2 := by linarith
  have O : Ruled.Ord (ql P.2) (S * (C₁ * (ζ * w))) (S * (C₁ * (ζ * w))) (Y / w) := by
    refine ⟨fun s ↦ ((hSq P.2).1 s).trans (by gcongr),
      fun s t ↦ ((hSq P.2).2 s t).trans (by gcongr), by positivity, ?_⟩
    have : S * (C₁ * (ζ * w)) * (Y / w) = ζ * (2 * S * C₁ * Y) / 2 := by field_simp
    rw [this]
    linarith
  have D : Ruled.Dens (-(2 * n + 1)) (2 * n + 1) (ψ (chain n) P) (2 * n + 2) :=
    Sd.Hy.dens (S := S) (μ := C₁ * (ζ * w)) (r := 1) ⟨hS1, hSq, hP, le_rfl, by linarith⟩
  have B := H σ w l (Y / w) _ _ P hσ1 hw hl hl1 D O (by linarith)
  rw [mul_div_cancel₀ _ hw.ne'] at B
  have hCl : C₀ * l ≤ C₀ := mul_le_of_le_one_right (by linarith) hl1
  have k0 : 0 ≤ C₀ * l / w := by positivity
  have hd2 : d ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; gcongr
  -- all functions are of the same form
  have key : ∀ (f : ℝ² → ℝ) (s t : ℝ), (∀ q : ℝ², |q 1| < Y → DifferentiableAt ℝ f q ∧ ‖fderiv ℝ
      f q‖ ≤ C₀ * l ∧ Lp (C₀ * l / w) (fderiv ℝ f) q) → |s| ≤ 2 * A → |t| ≤ A + A ^ 2 → ∀ q : ℝ²,
      |q 1| < Y → DifferentiableAt ℝ (fun q ↦ f q + (s * Edge.F n σ w l P q + t * q 1)) q ∧
      ‖fderiv ℝ (fun q ↦ f q + (s * Edge.F n σ w l P q + t * q 1)) q‖ ≤ C ∧ Lp (C * l / w)
      (fderiv ℝ fun q ↦ f q + (s * Edge.F n σ w l P q + t * q 1)) q := fun f s t hf hs ht q hq ↦ by
    obtain ⟨b1, b2, b3⟩ := comb_bounds (s := s) (t := t) hf (fun q hq ↦ (B q hq).1) hq
    refine ⟨b1, b2.trans ?_, b3.mono ?_⟩
    · rw [hC]
      gcongr
    · calc C₀ * l / w + |s| * (C₀ * l / w) ≤ C₀ * l / w + 2 * A * (C₀ * l / w) := by gcongr
        _ = (C₀ + 2 * A * C₀) * l / w := by ring
        _ ≤ C * l / w := by
          gcongr
          rw [hC]
          linarith [sq_nonneg A]
  have hνd : |ν * d| ≤ A + A ^ 2 := by rw [abs_mul, hν1, one_mul]; linarith [sq_nonneg A]
  have h0 : |(0 : ℝ)| ≤ 2 * A := by rw [abs_zero]; positivity
  have h0' : |(0 : ℝ)| ≤ A + A ^ 2 := by rw [abs_zero]; positivity
  intro q hq
  refine ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · have := key (Edge.F n σ w l P) 0 (ν * d) (fun q hq ↦ (B q hq).1) h0 hνd q hq
    rwa [show (fun q ↦ Edge.F n σ w l P q + (0 * Edge.F n σ w l P q + ν * d * q 1)) =
      Edge.G n d ν σ w l P from funext fun q ↦ by rw [Edge.G]; ring] at this
  · have := key (Edge.W n w l P 0) 0 0 (fun q hq ↦ (B q hq).2 0) h0 h0' q hq
    rwa [show (fun q ↦ Edge.W n w l P 0 q + (0 * Edge.F n σ w l P q + 0 * q 1)) =
      Edge.Z n d ν σ w l P 0 from funext fun q ↦ by rw [Edge.Z, ite_eq_left rfl]; ring] at this
  · have := key (Edge.W n w l P 1) (2 * ν * d) (d ^ 2) (fun q hq ↦ (B q hq).2 1)
        (by rw [abs_mul, abs_mul, hν1, abs_two, mul_one]; gcongr)
        (by rw [abs_of_nonneg (sq_nonneg d)]; linarith) q hq
    rwa [show (fun q ↦ Edge.W n w l P 1 q + (2 * ν * d * Edge.F n σ w l P q + d ^ 2 * q 1)) =
      Edge.Z n d ν σ w l P 1 from funext fun q ↦ by rw [Edge.Z, ite_eq_right one_ne_zero]] at this

end Edge

end Confinement
