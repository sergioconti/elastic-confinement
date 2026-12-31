/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Family
import Confinement.Filling.Corner
import Confinement.Mesh.Perturb

/-!
# The six equations

[CM], Lemma 6.2, in units of the tooth. The profile `Φ` has second derivative `ψ₀`, and `ψ₀ = -1`
for `|s| ≤ 1/2`. We look for `φ = χ q₁` and `z = χ q₂`, with a fixed cutoff `χ` and quadratic
polynomials `q₁`, `q₂`, such that the values at the right end of the strip are the prescribed ones.
The linearized equations are the integrals of `φ` and of `z` against the quadratic polynomials. If
they vanish, then `∫ χ q_i² = 0`, so `q_i = 0`.
-/

open Set MeasureTheory intervalIntegral
open scoped ContDiff

namespace Confinement

/-- Integration by parts for two primitives. -/
lemma LB.parts {u v : ℝ → ℝ} (hu : LB u) (hv : LB v) (a b : ℝ) :
    ∫ s in a..b, (u s * (∫ t in a..s, v t) + (∫ t in a..s, u t) * v s) =
    (∫ t in a..b, u t) * ∫ t in a..b, v t := by
  have h1 := (hu.int a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have h2 := (hv.int a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have h3 := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub h1 h2
  rw [integral_same, zero_mul, sub_zero] at h3
  rw [← h3]
  refine integral_congr_ae ?_
  filter_upwards [(hu.int a b).ae_hasDerivAt_integral, (hv.int a b).ae_hasDerivAt_integral]
    with x hx hx' hxm
  rw [(hx (uIoc_subset_uIcc hxm) a left_mem_uIcc).deriv,
    (hx' (uIoc_subset_uIcc hxm) a left_mem_uIcc).deriv]

lemma LB.add {g h : ℝ → ℝ} (H : LB g) (H' : LB h) : LB fun s ↦ g s + h s := by
  refine ⟨H.meas.add H'.meas, fun r ↦ ?_⟩
  obtain ⟨S, hS⟩ := H.bdd r
  obtain ⟨S', hS'⟩ := H'.bdd r
  exact ⟨S + S', fun s hs ↦ (abs_add_le _ _).trans (add_le_add (hS s hs) (hS' s hs))⟩

lemma LB.poly {A B C D : ℝ → ℝ} (hA : LB A) (hB : LB B) (hC : LB C) (hD : LB D) (a b t : ℝ) :
    ∫ s in a..b, (A s + t * B s + t ^ 2 * C s + t ^ 3 * D s) = (∫ s in a..b, A s) +
    t * (∫ s in a..b, B s) + t ^ 2 * (∫ s in a..b, C s) + t ^ 3 * ∫ s in a..b, D s := by
  have h1 := hA.int a b
  have h2 := (hB.int a b).const_mul t
  have h3 := (hC.int a b).const_mul (t ^ 2)
  have h4 := (hD.int a b).const_mul (t ^ 3)
  rw [intervalIntegral.integral_add ((h1.add h2).add h3) h4,
    intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- The first moment. -/
lemma LB.moment {u : ℝ → ℝ} (hu : LB u) (a v : ℝ) :
    ∫ s in a..v, s * u s = v * (∫ t in a..v, u t) - ∫ s in a..v, ∫ t in a..s, u t := by
  have k1 : LB fun _ : ℝ ↦ (1 : ℝ) := .of_continuous continuous_const
  have ks : LB fun s : ℝ ↦ s := .of_continuous continuous_id
  have kP := hu.prim a
  have h1 := LB.parts k1 hu a v
  have h2 : ∫ s in a..v, (1 * (∫ t in a..s, u t) + (∫ _ in a..s, (1 : ℝ)) * u s) =
      ∫ s in a..v, (((∫ t in a..s, u t) + s * u s) - a * u s) := by
    refine integral_congr fun s _ ↦ ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  rw [h2, intervalIntegral.integral_sub ((kP.int a v).add ((ks.mul hu).int a v))
    ((hu.int a v).const_mul a), intervalIntegral.integral_add (kP.int a v) ((ks.mul hu).int a v),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    at h1
  linarith

/-- The first order term of a cubic polynomial. -/
lemma first_order {E : ℝ → ℝ} {c l m n : ℝ} (h : HasDerivAt E 0 0)
    (hE : ∀ t, E t = c + t * l + t ^ 2 * m + t ^ 3 * n) : l = 0 := by
  have h1 : HasDerivAt E l 0 := by
    have := ((((hasDerivAt_id' (0 : ℝ)).mul_const l).const_add c).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const m)).add ((hasDerivAt_pow 3 (0 : ℝ)).mul_const n)
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    exact hE t
  exact h1.unique h

namespace Six

/-- The profile of the chain of teeth. -/
structure Prof (a b c : ℝ) (ψ₀ : ℝ → ℝ) : Prop where
  lb : LB ψ₀
  left : a < -(1 / 2)
  right : 1 / 2 < b
  slope : ∫ t in a..b, ψ₀ t = 0
  value : ∫ s in a..b, ∫ t in a..s, ψ₀ t = 0
  curv : ∀ s, |s| ≤ 1 / 2 → ψ₀ s = -1
  mid : ∀ s, |s| ≤ 1 / 2 → ∫ t in a..s, ψ₀ t = -s
  top : ∀ s, |s| ≤ 1 / 2 → ∫ r in a..s, ∫ t in a..r, ψ₀ t = c - s ^ 2 / 2

/-- The parameters. -/
abbrev Par := (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- The cutoff. -/
noncomputable def χ (s : ℝ) : ℝ := cb (4 * s)

/-- A quadratic polynomial, multiplied by the cutoff. -/
noncomputable def ql (α : Fin 3 → ℝ) (s : ℝ) : ℝ := χ s * (α 0 + α 1 * s + α 2 * s ^ 2)

lemma χ_smooth : ContDiff ℝ ∞ χ := cb_smooth.comp (contDiff_const.mul contDiff_id)
lemma χ_zero {s : ℝ} (h : 1 / 4 ≤ |s|) : χ s = 0 := cb_zero (by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith)
lemma χ_nonneg (s : ℝ) : 0 ≤ χ s := cb0.nonneg
lemma χ_one {s : ℝ} (h : |s| ≤ 1 / 8) : χ s = 1 := cb0.one_of_mem_closedBall (by
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  change _ ≤ (1 / 2 : ℝ)
  linarith)

lemma ql_lb (α : Fin 3 → ℝ) : LB (ql α) := .of_continuous (by
  have := χ_smooth.continuous
  unfold ql
  fun_prop)

lemma ql_smul (t : ℝ) (α : Fin 3 → ℝ) (s : ℝ) : ql (t • α) s = t * ql α s := by
  simp only [ql, Pi.smul_apply, smul_eq_mul]
  ring

/-- On the support of the cutoff. -/
lemma ql_congr {f g : ℝ → ℝ} (h : ∀ s, |s| ≤ 1 / 2 → f s = g s) (α : Fin 3 → ℝ)
    (s : ℝ) : f s * ql α s = g s * ql α s := by
  rcases le_total |s| (1 / 4) with h1 | h1
  · rw [h s (by linarith)]
  · rw [ql, χ_zero h1]
    ring

/-- **The Gram matrix is positive.** -/
lemma ql_zero {a b : ℝ} (ha : a < -(1 / 2)) (hb : 1 / 2 < b)
    {α : Fin 3 → ℝ} (h0 : ∫ s in a..b, ql α s = 0)
    (h1 : ∫ s in a..b, s * ql α s = 0) (h2 : ∫ s in a..b, s ^ 2 * ql α s = 0) : α = 0 := by
  have hc := χ_smooth.continuous
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun s ↦ α 0 + α 1 * s + α 2 * s ^ 2 := ⟨_, rfl⟩
  have hpc : Continuous p := by
    rw [hp]
    fun_prop
  have l0 := ql_lb α
  have l1 : LB fun s ↦ s * ql α s := (LB.of_continuous continuous_id).mul l0
  have l2 : LB fun s ↦ s ^ 2 * ql α s := (LB.of_continuous (continuous_pow 2)).mul l0
  have e : ∫ s in a..b, χ s * p s ^ 2 = 0 := by
    have : ∫ s in a..b, χ s * p s ^ 2 =
        ∫ s in a..b, (α 0 * ql α s + α 1 * (s * ql α s) + α 2 * (s ^ 2 * ql α s)) := by
      refine integral_congr fun s _ ↦ ?_
      simp only [hp, ql]
      ring
    rw [this,
      intervalIntegral.integral_add (((l0.int a b).const_mul _).add ((l1.int a b).const_mul _))
      ((l2.int a b).const_mul _), intervalIntegral.integral_add ((l0.int a b).const_mul _)
      ((l1.int a b).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0, h1, h2]
    ring
  have hz : ∀ s, |s| ≤ 1 / 8 → p s = 0 := fun s hs ↦ by
    by_contra hne
    have h3 := abs_le.1 hs
    refine (integral_pos (a := a) (b := b) (f := fun s ↦ χ s * p s ^ 2) (by linarith) (by fun_prop)
      (fun s _ ↦ mul_nonneg (χ_nonneg s) (sq_nonneg _)) ⟨s, ⟨by linarith, by linarith⟩, ?_⟩).ne' e
    rw [χ_one hs, one_mul]
    positivity
  have z0 := hz 0 (by norm_num)
  have z1 := hz (1 / 8) (by rw [abs_of_pos (by norm_num)])
  have z2 := hz (-(1 / 8)) (by rw [abs_neg, abs_of_pos (by norm_num)])
  simp only [hp] at z0 z1 z2
  ext i
  revert i
  refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · change α 0 = 0
    linarith
  · change α 1 = 0
    linarith
  · change α 2 = 0
    linarith

variable (a b : ℝ) (ψ₀ : ℝ → ℝ)

/-- The density of the perturbed strip. -/
noncomputable def ψ (u : Par) (s : ℝ) : ℝ := ψ₀ s + ql u.1 s

/-- The two components of the slope, up to the sign. -/
noncomputable def p₁ (u : Par) (v : ℝ) : ℝ := ∫ s in a..v, ψ ψ₀ u s
noncomputable def p₂ (u : Par) (v : ℝ) : ℝ := ∫ s in a..v, ψ ψ₀ u s * ql u.2 s

/-- **The six quantities at the right end**, [CM], proof of Lemma 6.2, up to constant factors. -/
noncomputable def Eq (u : Par) : Fin 6 → ℝ :=
  ![p₁ a ψ₀ u b, ∫ s in a..b, s * ψ ψ₀ u s, ∫ s in a..b, s * ψ ψ₀ u s * p₁ a ψ₀ u s, p₂ a ψ₀ u b,
    ∫ s in a..b, p₁ a ψ₀ u s * (ψ ψ₀ u s * ql u.2 s), ∫ s in a..b, s * ψ ψ₀ u s * p₂ a ψ₀ u s]

variable {a b ψ₀} {c : ℝ}

lemma fam_ql {f : Par → Fin 3 → ℝ} (hf : ContDiff ℝ ∞ f) : Fam fun u s ↦ ql (f u) s := by
  have h : ∀ i, ContDiff ℝ ∞ fun u ↦ f u i := fun i ↦ (contDiff_pi.1 hf) i
  have k0 : LB χ := .of_continuous χ_smooth.continuous
  have k1 : LB fun s : ℝ ↦ s := .of_continuous continuous_id
  have k2 : LB fun s : ℝ ↦ s ^ 2 := .of_continuous (continuous_pow 2)
  exact (Fam.of_fun k0).mul (((Fam.coef (h 0)).add ((Fam.coef (h 1)).mul (.of_fun k1))).add
    ((Fam.coef (h 2)).mul (.of_fun k2)))

lemma contDiff_Eq (H : LB ψ₀) : ContDiff ℝ ∞ (Eq a b ψ₀) := by
  have k1 : LB fun s : ℝ ↦ s := .of_continuous continuous_id
  have f1 : Fam (ψ ψ₀) := (Fam.of_fun H).add (fam_ql contDiff_fst)
  have f2 : Fam fun (u : Par) s ↦ ql u.2 s := fam_ql contDiff_snd
  have f3 : Fam (p₁ a ψ₀) := f1.prim a
  have f4 : Fam fun u s ↦ ψ ψ₀ u s * ql u.2 s := f1.mul f2
  have f5 : Fam (p₂ a ψ₀) := f4.prim a
  have f6 : Fam fun (u : Par) s ↦ s * ψ ψ₀ u s := (Fam.of_fun k1).mul f1
  refine contDiff_pi.2 fun i ↦ ?_
  fin_cases i
  · exact f3.contDiff b
  · exact (f6.prim a).contDiff b
  · exact ((f6.mul f3).prim a).contDiff b
  · exact f5.contDiff b
  · exact ((f3.mul f4).prim a).contDiff b
  · exact ((f6.mul f5).prim a).contDiff b

/-- **The linearized equations have only the trivial solution.** -/
theorem injective (H : Prof a b c ψ₀) {u : Par}
    (h : HasDerivAt (fun t : ℝ ↦ Eq a b ψ₀ (t • u)) 0 0) : u = 0 := by
  obtain ⟨α, β⟩ := u
  have hi := fun i ↦ (hasDerivAt_pi.1 h) i
  have k0 := H.lb
  have kα := ql_lb α
  have kβ := ql_lb β
  have ks : LB fun s : ℝ ↦ s := .of_continuous continuous_id
  have k1 : LB fun _ : ℝ ↦ (1 : ℝ) := .of_continuous continuous_const
  have kz : LB fun _ : ℝ ↦ (0 : ℝ) := .of_continuous continuous_const
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun s ↦ ∫ t in a..s, ψ₀ t := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun s ↦ ∫ t in a..s, P t := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun s ↦ ∫ t in a..s, ql α t := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun s ↦ ∫ t in a..s, ψ₀ t * ql β t := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, M = fun s ↦ ∫ t in a..s, ql α t * ql β t := ⟨_, rfl⟩
  have kP : LB P := hP ▸ k0.prim a
  have kΦ : LB Φ := hΦ ▸ kP.prim a
  have kB : LB B := hB ▸ kα.prim a
  have kK : LB K := hK ▸ (k0.mul kβ).prim a
  have kM : LB M := hM ▸ (kα.mul kβ).prim a
  have eψ : ∀ t s, ψ ψ₀ (t • (α, β)) s = ψ₀ s + t * ql α s := fun t s ↦ by
    rw [ψ, ← ql_smul]
    rfl
  have eβ : ∀ t s, ql (t • ((α, β) : Par)).2 s = t * ql β s := fun t s ↦ ql_smul t β s
  have ep : ∀ t v, p₁ a ψ₀ (t • (α, β)) v = P v + t * B v := fun t v ↦ by
    have := LB.poly k0 kα kz kz a v t
    simp only [mul_zero, add_zero, intervalIntegral.integral_zero] at this
    rw [p₁, hP, hB, ← this]
    exact integral_congr fun s _ ↦ eψ t s
  have ek : ∀ t v, p₂ a ψ₀ (t • (α, β)) v = t * K v + t ^ 2 * M v := fun t v ↦ by
    have := LB.poly kz (k0.mul kβ) (kα.mul kβ) kz a v t
    simp only [mul_zero, add_zero, zero_add, intervalIntegral.integral_zero] at this
    rw [p₂, hK, hM, ← this]
    refine integral_congr fun s _ ↦ ?_
    simp only [eψ, eβ]
    ring
  -- the first order terms
  have l1 : B b = 0 := first_order (hi 0) (c := P b) (m := 0) (n := 0) fun t ↦ by
    change p₁ a ψ₀ (t • (α, β)) b = _
    rw [ep]
    ring
  have l2 : ∫ s in a..b, s * ql α s = 0 := first_order (hi 1) (fun t ↦ by
    refine Eq.trans ?_ (LB.poly (ks.mul k0) (ks.mul kα) kz kz a b t)
    refine integral_congr fun s _ ↦ ?_
    simp only [eψ]
    ring)
  have l3 : ∫ s in a..b, (s * ψ₀ s * B s + s * ql α s * P s) = 0 := first_order (hi 2) (fun t ↦ by
    refine Eq.trans ?_ (LB.poly ((ks.mul k0).mul kP) (((ks.mul k0).mul kB).add ((ks.mul kα).mul kP))
      ((ks.mul kα).mul kB) kz a b t)
    refine integral_congr fun s _ ↦ ?_
    simp only [eψ, ep]
    ring)
  have l4 : K b = 0 := first_order (hi 3) (c := 0) (m := M b) (n := 0) fun t ↦ by
    change p₂ a ψ₀ (t • (α, β)) b = _
    rw [ek]
    ring
  have l5 : ∫ s in a..b, P s * (ψ₀ s * ql β s) = 0 := first_order (hi 4) (fun t ↦ by
    refine Eq.trans ?_ (LB.poly kz (kP.mul (k0.mul kβ))
      ((kP.mul (kα.mul kβ)).add (kB.mul (k0.mul kβ))) (kB.mul (kα.mul kβ)) a b t)
    refine integral_congr fun s _ ↦ ?_
    simp only [eψ, ep, eβ]
    ring)
  have l6 : ∫ s in a..b, s * ψ₀ s * K s = 0 := first_order (hi 5) (fun t ↦ by
    refine Eq.trans ?_ (LB.poly kz ((ks.mul k0).mul kK)
      (((ks.mul k0).mul kM).add ((ks.mul kα).mul kK)) ((ks.mul kα).mul kM) a b t)
    refine integral_congr fun s _ ↦ ?_
    simp only [eψ, ek]
    ring)
  -- the primitive of `s ψ₀`
  have hprim : ∀ v, ∫ s in a..v, s * ψ₀ s = v * P v - Φ v := fun v ↦ by
    rw [k0.moment a v, hΦ, hP]
  have hend : b * P b - Φ b = 0 := by
    have h3 : P b = 0 := by rw [hP]; exact H.slope
    have h4 : Φ b = 0 := by rw [hΦ, hP]; exact H.value
    rw [h3, h4]
    ring
  have hPm : ∀ s, |s| ≤ 1 / 2 → P s = -s := fun s hs ↦ by rw [hP]; exact H.mid s hs
  have hΦm : ∀ s, |s| ≤ 1 / 2 → Φ s = c - s ^ 2 / 2 := fun s hs ↦ by rw [hΦ, hP]; exact H.top s hs
  have hlin : ∀ (γ : Fin 3 → ℝ) (x y : ℝ), ∫ s in a..b, (x * ql γ s + y * (s ^ 2 * ql γ s)) =
      x * (∫ s in a..b, ql γ s) + y * ∫ s in a..b, s ^ 2 * ql γ s := fun γ x y ↦ by
    rw [intervalIntegral.integral_add (((ql_lb γ).int a b).const_mul _)
      ((((LB.of_continuous (continuous_pow 2)).mul (ql_lb γ)).int a b).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hBb : ∫ s in a..b, ql α s = 0 := by
    rw [hB] at l1
    exact l1
  -- the first triple
  have hα : α = 0 := by
    refine ql_zero H.left H.right hBb l2 ?_
    have h1 := LB.parts (ks.mul k0) kα a b
    rw [hprim, hend, zero_mul] at h1
    have h2 : ∫ s in a..b, (s * ψ₀ s * (∫ t in a..s, ql α t) + (∫ t in a..s, t * ψ₀ t) * ql α s) =
        ∫ s in a..b, ((s * ψ₀ s * B s + s * ql α s * P s) - Φ s * ql α s) := by
      refine integral_congr fun s _ ↦ ?_
      simp only [hprim, hB]
      ring
    rw [h2, intervalIntegral.integral_sub ((((ks.mul k0).mul kB).add ((ks.mul kα).mul kP)).int a b)
      ((kΦ.mul kα).int a b), l3, zero_sub, neg_eq_zero] at h1
    have h3 :
        ∫ s in a..b, Φ s * ql α s = ∫ s in a..b, (c * ql α s + -(1 / 2) * (s ^ 2 * ql α s)) := by
      refine integral_congr fun s _ ↦ ?_
      simp only [ql_congr hΦm]
      ring
    rw [h3, hlin, hBb] at h1
    linarith
  -- the second triple
  have hβ : β = 0 := by
    have hKb : ∫ s in a..b, ql β s = 0 := by
      have h1 : K b = ∫ s in a..b, -1 * ql β s := by
        rw [hK]
        exact integral_congr fun s _ ↦ ql_congr H.curv β s
      rw [l4, intervalIntegral.integral_const_mul] at h1
      linarith
    refine ql_zero H.left H.right hKb ?_ ?_
    · rw [← l5]
      refine integral_congr fun s _ ↦ ?_
      have h1 := ql_congr (f := fun s ↦ P s * ψ₀ s) (g := fun s ↦ s)
        (fun s hs ↦ by simp only [hPm s hs, H.curv s hs]; ring) β s
      rw [← h1]
      ring
    · have h1 := LB.parts (ks.mul k0) (k0.mul kβ) a b
      rw [hprim, hend, zero_mul] at h1
      have kq : LB fun s ↦ (∫ t in a..s, t * ψ₀ t) * (ψ₀ s * ql β s) :=
        ((ks.mul k0).prim a).mul (k0.mul kβ)
      have h2 : ∫ s in a..b,
          (s * ψ₀ s * (∫ t in a..s, ψ₀ t * ql β t) + (∫ t in a..s, t * ψ₀ t) * (ψ₀ s * ql β s)) =
          ∫ s in a..b, (s * ψ₀ s * K s + (∫ t in a..s, t * ψ₀ t) * (ψ₀ s * ql β s)) := by rw [hK]
      rw [h2, intervalIntegral.integral_add (((ks.mul k0).mul kK).int a b) (kq.int a b), l6,
        zero_add] at h1
      have h3 : ∫ s in a..b, (∫ t in a..s, t * ψ₀ t) * (ψ₀ s * ql β s) =
          ∫ s in a..b, (c * ql β s + 1 / 2 * (s ^ 2 * ql β s)) := by
        refine integral_congr fun s _ ↦ ?_
        have h4 := ql_congr (f := fun s ↦ (s * P s - Φ s) * ψ₀ s) (g := fun s ↦ c + s ^ 2 / 2)
          (fun s hs ↦ by simp only [hPm s hs, H.curv s hs, hΦm s hs]; ring) β s
        simp only [hprim] at h4 ⊢
        rw [← mul_assoc, h4]
        ring
      rw [h3, hlin, hKb] at h1
      linarith
  rw [hα, hβ]
  rfl

/-- **The six equations can be solved**, [CM], Lemma 6.2. -/
theorem exists_match (H : Prof a b c ψ₀) : ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ p : Fin 6 → ℝ, ‖p‖ < η →
    ∃ u : Par, Eq a b ψ₀ u = Eq a b ψ₀ 0 + p ∧ ‖u‖ ≤ K * ‖p‖ := by
  have hE := contDiff_Eq (a := a) (b := b) H.lb
  obtain ⟨K, r, η, hK, -, hη, h⟩ := exists_solve (P := Fin 6 → ℝ) (U := Par) (W := Fin 6 → ℝ)
      (by simp) (f := fun x ↦ Eq a b ψ₀ x.2 - (Eq a b ψ₀ 0 + x.1)) (p₀ := 0) (u₀ := 0)
      (((hE.comp contDiff_snd).sub (contDiff_const.add contDiff_fst)).contDiffAt.of_le (by simp))
      (by simp) (fun u hu ↦ injective H (by
      have := hu.add_const (Eq a b ψ₀ 0)
      simpa using this))
  refine ⟨K, η, hK, hη, fun p hp ↦ ?_⟩
  obtain ⟨u, h1, h2, -⟩ := h p (by simpa using hp)
  exact ⟨u, sub_eq_zero.1 h1, by simpa using h2⟩

end Six

end Confinement
