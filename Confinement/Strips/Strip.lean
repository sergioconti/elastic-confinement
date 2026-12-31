/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Chain

/-!
# Matching the two pairs along a strip

[CM], Lemma 6.2, in units of the tooth: lengths are divided by the half-width `w₀`, the scalar by
`w₀ λ`, the vector by `w₀ λ²`. The strip consists of `2 n + 1` teeth, and joins the pair zero on the
left to a given exact affine pair on the right.
-/

open Set MeasureTheory intervalIntegral
open scoped ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Six

/-- The functions `χ q` are bounded and Lipschitz, with constants proportional to the coefficients.
-/
lemma exists_ql_bound : ∃ S : ℝ, 1 ≤ S ∧ ∀ α : Fin 3 → ℝ, (∀ s, |ql α s| ≤ S * ‖α‖) ∧
    ∀ s t, |ql α s - ql α t| ≤ S * ‖α‖ * |s - t| := by
  have hcs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun s hs ↦ by
      by_contra h
      refine hs (χ_zero ?_)
      rw [mem_Icc, ← abs_le, not_le] at h
      linarith
  have hm : ∀ i : ℕ, ∃ S : ℝ,
      0 ≤ S ∧ (∀ s, |χ s * s ^ i| ≤ S) ∧ ∀ s t, |χ s * s ^ i - χ t * t ^ i| ≤ S * |s - t| := by
    intro i
    have h1 : ContDiff ℝ 1 fun s : ℝ ↦ χ s * s ^ i :=
      (χ_smooth.of_le (by simp)).mul (contDiff_id.pow i)
    have h2 : HasCompactSupport fun s : ℝ ↦ χ s * s ^ i := hcs.mul_right
    obtain ⟨L, hL⟩ := h1.lipschitzWith_of_hasCompactSupport h2 one_ne_zero
    obtain ⟨S, hS⟩ := h2.exists_bound_of_continuous h1.continuous
    refine ⟨max S L, le_max_of_le_right L.2, fun s ↦ (hS s).trans (le_max_left _ _), fun s t ↦ ?_⟩
    have := hL.dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  choose S hS0 hS1 hS2 using hm
  have n0 := hS0 0
  have n1 := hS0 1
  have n2 := hS0 2
  have key : ∀ (α : Fin 3 → ℝ) (m : ℕ → ℝ) (c : ℝ), 0 ≤ c → (∀ i, |m i| ≤ S i * c) →
      |α 0 * m 0 + α 1 * m 1 + α 2 * m 2| ≤ (1 + S 0 + S 1 + S 2) * ‖α‖ * c := fun α m c hc h ↦ by
    have ha : ∀ i, |α i| ≤ ‖α‖ := fun i ↦ norm_le_pi_norm α i
    have h1 : ∀ i : Fin 3, |α i * m i| ≤ ‖α‖ * (S i * c) := fun i ↦ by
      rw [abs_mul]
      exact mul_le_mul (ha i) (h i) (abs_nonneg _) (norm_nonneg _)
    have h2 := abs_add_le (α 0 * m 0 + α 1 * m 1) (α 2 * m 2)
    have h3 := abs_add_le (α 0 * m 0) (α 1 * m 1)
    have h4 : 0 ≤ ‖α‖ * c := by positivity
    have := h1 0
    have := h1 1
    have := h1 2
    norm_num at *
    linarith
  refine ⟨1 + S 0 + S 1 + S 2, by linarith, fun α ↦ ⟨fun s ↦ ?_, fun s t ↦ ?_⟩⟩
  · have := key α (fun i ↦ χ s * s ^ i) 1 zero_le_one fun i ↦ by rw [mul_one]; exact hS1 i s
    rw [mul_one] at this
    refine le_trans (le_of_eq ?_) this
    rw [ql]
    congr 1
    ring
  · have := key α (fun i ↦ χ s * s ^ i - χ t * t ^ i) |s - t| (abs_nonneg _) fun i ↦ hS2 i s t
    refine le_trans (le_of_eq ?_) this
    rw [ql, ql]
    congr 1
    ring

/-- The six quantities as the coefficients of the affine pair on the right. -/
lemma coeffs {a b c : ℝ} {ψ₀ : ℝ → ℝ} (H : Prof a b c ψ₀) (u : Par) :
    Ruled.g₀ a (ψ ψ₀ u) b = Eq a b ψ₀ u 0 ∧ Ruled.g₁ a (ψ ψ₀ u) (ql u.2) b = -Eq a b ψ₀ u 3 ∧
    Ruled.c₀ a (ψ ψ₀ u) b = -Eq a b ψ₀ u 1 ∧ Ruled.g₀ a (Ruled.dens a (ψ ψ₀ u) (ql u.2) 0) b =
    Eq a b ψ₀ u 0 ^ 2 ∧ Ruled.g₁ a (Ruled.dens a (ψ ψ₀ u) (ql u.2) 0) (ql u.2) b =
    -2 * Eq a b ψ₀ u 4 ∧ Ruled.c₀ a (Ruled.dens a (ψ ψ₀ u) (ql u.2) 0) b = -2 * Eq a b ψ₀ u 2 ∧
    Ruled.g₀ a (Ruled.dens a (ψ ψ₀ u) (ql u.2) 1) b = 2 * (Eq a b ψ₀ u 4 -
    Eq a b ψ₀ u 0 * Eq a b ψ₀ u 3) ∧ Ruled.g₁ a (Ruled.dens a (ψ ψ₀ u) (ql u.2) 1) (ql u.2) b =
    Eq a b ψ₀ u 3 ^ 2 ∧ Ruled.c₀ a (Ruled.dens a (ψ ψ₀ u) (ql u.2) 1) b = 2 * Eq a b ψ₀ u 5 := by
  have hψ : LB (ψ ψ₀ u) := H.lb.add (ql_lb _)
  have hz := ql_lb u.2
  have hψz := hψ.mul hz
  have ks : LB fun s : ℝ ↦ s := .of_continuous continuous_id
  obtain ⟨f, hf⟩ : ∃ f, f = ψ ψ₀ u := ⟨_, rfl⟩
  obtain ⟨z, hz'⟩ : ∃ z, z = ql u.2 := ⟨_, rfl⟩
  have e0 : Eq a b ψ₀ u 0 = ∫ s in a..b, f s := by rw [hf]; rfl
  have e1 : Eq a b ψ₀ u 1 = ∫ s in a..b, s * f s := by rw [hf]; rfl
  have e2 : Eq a b ψ₀ u 2 = ∫ s in a..b, s * f s * ∫ t in a..s, f t := by rw [hf]; rfl
  have e3 : Eq a b ψ₀ u 3 = ∫ s in a..b, f s * z s := by rw [hf, hz']; rfl
  have e4 : Eq a b ψ₀ u 4 = ∫ s in a..b, (∫ t in a..s, f t) * (f s * z s) := by rw [hf, hz']; rfl
  have e5 : Eq a b ψ₀ u 5 = ∫ s in a..b, s * f s * ∫ t in a..s, f t * z t := by rw [hf, hz']; rfl
  rw [e0, e1, e2, e3, e4, e5, ← hf, ← hz']
  rw [← hf] at hψ hψz
  rw [← hz'] at hψz
  have d0 : ∀ s, Ruled.dens a f z 0 s = 2 * f s * ∫ t in a..s, f t := fun s ↦ by
    rw [Ruled.dens, ite_eq_left rfl, Ruled.g₀]
  have d1 : ∀ s, Ruled.dens a f z 1 s = 2 * f s * -∫ t in a..s, f t * z t := fun s ↦ by
    rw [Ruled.dens, ite_eq_right one_ne_zero, Ruled.g₁]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Ruled.c₀]
    congr 1
    exact integral_congr fun s _ ↦ mul_comm _ _
  · rw [Ruled.g₀, ← integral_primitive_mul hψ.int]
    refine integral_congr fun s _ ↦ ?_
    simp only [d0]
    ring
  · rw [Ruled.g₁, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ ↦ ?_
    simp only [d0]
    ring
  · rw [Ruled.c₀, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ ↦ ?_
    simp only [d0]
    ring
  · have h1 := LB.parts hψ hψz a b
    rw [intervalIntegral.integral_add ((hψ.mul (hψz.prim a)).int a b)
      (((hψ.prim a).mul hψz).int a b)] at h1
    have h2 :
        Ruled.g₀ a (Ruled.dens a f z 1) b = -2 * ∫ s in a..b, f s * ∫ t in a..s, f t * z t := by
      rw [Ruled.g₀, ← intervalIntegral.integral_const_mul]
      refine integral_congr fun s _ ↦ ?_
      simp only [d1]
      ring
    rw [h2, ← h1]
    ring
  · rw [Ruled.g₁, ← integral_primitive_mul hψz.int, ← intervalIntegral.integral_neg]
    refine integral_congr fun s _ ↦ ?_
    simp only [d1]
    ring
  · rw [Ruled.c₀, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ ↦ ?_
    simp only [d1]
    ring

end Six

open Six in
/-- **[CM], Lemma 6.2**, in units of the tooth. The profile of the chain and the slope of the
rulings are perturbed by `χ q₁` and `χ q₂`, with quadratic polynomials `q₁`, `q₂` whose coefficients
`u` are bounded by `K ε`. The pair is exact for `|x₁| < r`. It is zero on the left. On the right it
is the affine pair with slope `(P₁, P₂)`, infinitesimal rotation `θ`, scalar constant `A` and vector
constant `((2n+1)/6 + C₁, C₂)`. The constants do not depend on the length `r` of the strip; only
`ε r` has to be small. -/
theorem exists_strip (n : ℕ) : ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ r ε P₁ P₂ θ A C₁ C₂ : ℝ, 0 < r → ε < η →
    ε * r < η → |P₁| ≤ ε → |P₂| ≤ ε → |θ| ≤ ε → |A| ≤ ε → |C₁| ≤ ε → |C₂| ≤ ε → ∃ u : Par, ‖u‖ ≤
    K * ε ∧ Ruled.Dens (-(2 * n + 1)) (2 * n + 1) (ψ (chain n) u) (2 * n + 1 + K * ε) ∧
    Ruled.Ord (ql u.2) (K * ε) (K * ε) r ∧ (∀ q : ℝ², |q 1| < r → ∀ d, qs (Ruled.F (-(2 * n + 1))
    (ψ (chain n) u) (ql u.2)) (Ruled.W (-(2 * n + 1)) (ψ (chain n) u) (ql u.2)) q d = 0) ∧
    (∀ q : ℝ², |q 1| < r → q 0 ≤ -(2 * n + 1) → Ruled.F (-(2 * n + 1)) (ψ (chain n) u) (ql u.2) q =
    0 ∧ ∀ j, Ruled.W (-(2 * n + 1)) (ψ (chain n) u) (ql u.2) j q = 0) ∧
    ∀ q : ℝ², |q 1| < r → 2 * n + 1 ≤ q 0 → Ruled.F (-(2 * n + 1)) (ψ (chain n) u) (ql u.2) q =
    P₁ * q 0 + P₂ * q 1 + A ∧ Ruled.W (-(2 * n + 1)) (ψ (chain n) u) (ql u.2) 0 q =
    P₁ ^ 2 * q 0 + (P₁ * P₂ - θ) * q 1 + ((2 * n + 1) / 6 + C₁) ∧ Ruled.W (-(2 * n + 1))
    (ψ (chain n) u) (ql u.2) 1 q = (P₁ * P₂ + θ) * q 0 + P₂ ^ 2 * q 1 + C₂ := by
  have H := chain_prof n
  have D₀ := chain_dens n
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨K, η, hK, hη, hsol⟩ := exists_match H
  obtain ⟨S, hS, hql⟩ := exists_ql_bound
  have hSK : K ≤ S * K := le_mul_of_one_le_left hK.le hS
  refine ⟨S * K, min (min η 1) (1 / (2 * (S * K))), by positivity, by positivity,
    fun r ε P₁ P₂ θ A C₁ C₂ hr hε hεr h1 h2 h3 h4 h5 h6 ↦ ?_⟩
  obtain ⟨⟨hε1, hε2⟩, -⟩ : (ε < η ∧ ε < 1) ∧ ε < 1 / (2 * (S * K)) := by
    simpa only [lt_min_iff] using hε
  have hε3 : ε * r < 1 / (2 * (S * K)) := (lt_min_iff.1 hεr).2
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h1
  obtain ⟨p, hp⟩ :
      ∃ p : Fin 6 → ℝ, p = ![P₁, -A, -C₁ / 2, -P₂, -(P₁ * P₂ - θ) / 2, C₂ / 2] := ⟨_, rfl⟩
  have hpn : ‖p‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg hε0).2 fun i ↦ ?_
    have h7 : |P₁ * P₂| ≤ ε * 1 := by
      rw [abs_mul]
      exact mul_le_mul h1 (h2.trans hε2.le) (abs_nonneg _) hε0
    rw [abs_le] at h1 h2 h3 h4 h5 h6 h7
    rw [hp, Real.norm_eq_abs, abs_le]
    fin_cases i <;> simp <;> constructor <;> linarith
  obtain ⟨u, hu, hun⟩ := hsol p (hpn.trans_lt hε1)
  have hun' : ‖u‖ ≤ K * ε := hun.trans (by gcongr)
  have hu1 : S * ‖u.1‖ ≤ S * K * ε := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le u).trans hun') (by linarith)
  have hu2 : S * ‖u.2‖ ≤ S * K * ε := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le u).trans hun') (by linarith)
  have D : Ruled.Dens (-(2 * n + 1)) (2 * n + 1) (ψ (chain n) u) (2 * n + 1 + S * K * ε) := by
    refine ⟨D₀.le, D₀.meas.add (ql_lb _).meas, fun s ↦ ?_, fun s hs ↦ ?_⟩
    · exact (abs_add_le _ _).trans (add_le_add (D₀.bdd s) (((hql u.1).1 s).trans hu1))
    · have h7 : 1 / 4 ≤ |s| := by
        by_contra hlt
        have := abs_lt.1 (not_le.1 hlt)
        exact hs ⟨by linarith, by linarith⟩
      rw [ψ, D₀.zero s hs, ql, χ_zero h7]
      ring
  have O : Ruled.Ord (ql u.2) (S * K * ε) (S * K * ε) r := by
    refine ⟨fun s ↦ ((hql u.2).1 s).trans hu2, fun s t ↦ ((hql u.2).2 s t).trans ?_, hr, ?_⟩
    · exact mul_le_mul_of_nonneg_right hu2 (abs_nonneg _)
    · rw [lt_div_iff₀ (by positivity)] at hε3
      linarith
  -- outside of the support of `z` the rulings are vertical
  have hpar : ∀ q : ℝ², |q 1| < r → 1 / 4 ≤ |q 0| → Ruled.par (ql u.2) q = q 0 := fun q hq h ↦ by
    refine O.par_eq hq.le ?_
    rw [ql, χ_zero h]
    ring
  refine ⟨u, hun'.trans (by gcongr), D, O, fun q hq d ↦ D.exact O hq d, fun q hq h ↦ ?_,
    fun q hq h ↦ ?_⟩
  · have h7 := hpar q hq (le_abs.2 (.inr (by linarith)))
    exact ⟨D.F_left O (h7.trans_le h), fun j ↦ (D.dens O j).F_left O (h7.trans_le h)⟩
  · have h7 := hpar q hq (le_abs.2 (.inl (by linarith)))
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := coeffs H u
    -- the values without perturbation
    have z0 : ∀ s, ψ (chain n) 0 s = chain n s := fun s ↦ by simp [ψ, ql]
    have z1 : ∀ s, ql (0 : Par).2 s = 0 := fun s ↦ by simp [ql]
    have q0 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) 0 0 = 0 := by
      change ∫ s in _.._, ψ (chain n) 0 s = 0
      simp only [z0]
      exact H.slope
    have q1 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) 0 1 = 0 := by
      change ∫ s in _.._, s * ψ (chain n) 0 s = 0
      simp only [z0]
      rw [H.lb.moment, H.slope, H.value]
      ring
    have q2 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) 0 2 = -((2 * n + 1) / 12) := by
      have := chain_energy n
      change ∫ s in _.._, s * ψ (chain n) 0 s * (∫ t in _..s, ψ (chain n) 0 t) = _
      simp only [z0]
      linarith
    have q3 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) 0 3 = 0 := by
      change ∫ s in _.._, ψ (chain n) 0 s * ql (0 : Par).2 s = 0
      simp only [z1, mul_zero, intervalIntegral.integral_zero]
    have q4 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) 0 4 = 0 := by
      change ∫ s in _.._, p₁ _ (chain n) 0 s * (ψ (chain n) 0 s * ql (0 : Par).2 s) = 0
      simp only [z1, mul_zero, intervalIntegral.integral_zero]
    have q5 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) 0 5 = 0 := by
      change ∫ s in _.._, s * ψ (chain n) 0 s * (∫ t in _..s, ψ (chain n) 0 t * ql (0 : Par).2 t) =
        0
      simp only [z1, mul_zero, intervalIntegral.integral_zero]
    have v0 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) u 0 = P₁ := by
      rw [hu, Pi.add_apply, q0, hp]
      exact zero_add _
    have v1 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) u 1 = -A := by
      rw [hu, Pi.add_apply, q1, hp]
      exact zero_add _
    have v2 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) u 2 = -((2 * n + 1) / 12) + -C₁ / 2 := by
      rw [hu, Pi.add_apply, q2, hp]
      rfl
    have v3 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) u 3 = -P₂ := by
      rw [hu, Pi.add_apply, q3, hp]
      exact zero_add _
    have v4 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) u 4 = -(P₁ * P₂ - θ) / 2 := by
      rw [hu, Pi.add_apply, q4, hp]
      exact zero_add _
    have v5 : Eq (-(2 * n + 1)) (2 * n + 1) (chain n) u 5 = C₂ / 2 := by
      rw [hu, Pi.add_apply, q5, hp]
      exact zero_add _
    refine ⟨?_, ?_, ?_⟩
    · rw [D.F_right O (h.trans h7.ge), c1, c2, c3, v0, v1, v3]
      ring
    · rw [Ruled.W, (D.dens O 0).F_right O (h.trans h7.ge), c4, c5, c6, v0, v2, v4]
      ring
    · rw [Ruled.W, (D.dens O 1).F_right O (h.trans h7.ge), c7, c8, c9, v0, v3, v4, v5]
      ring

end Confinement
