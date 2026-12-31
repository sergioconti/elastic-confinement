/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Germ
import Confinement.Strips.Strip

/-!
# The perturbed strip and the chain of teeth

[CM], Section 6.2, the transport to the cap, in units of the tooth. The difference between the
scalar of Lemma 6.2 and the one with `φ = z = 0` has the gradient
`(z(v) x₁ + ∫ φ, - ∫ (Φ'' + φ) z)`, where `v` is the parameter of the ruling. This is a Lipschitz
function, although `Φ''` has jumps, because `Φ'' = -1` on the support of `φ` and `z`. If the
parameters are at most `μ` and `|x₁| < r`, with `r ≥ 1`, then all differences are of order `μ r`.
They vanish for `x₀ ≤ -1/4`, and for `x₀ ≥ 1/4` they are a change of gauge.
-/

open Set MeasureTheory intervalIntegral Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A function with gradient zero on a segment is constant. -/
lemma const_of_grad {f : ℝ² → ℝ} {q q' : ℝ²}
    (h : ∀ z ∈ segment ℝ q' q, HasFDerivAt f (0 : ℝ² →L[ℝ] ℝ) z) : f q = f q' := by
  have key : ∀ δ : ℝ, 0 < δ → ‖f q - f q'‖ ≤ δ := fun δ hδ ↦ by
    have h1 : 0 < δ / (‖q - q'‖ + 1) := by positivity
    have :=
      lp_segment (K := 0 + δ / (‖q - q'‖ + 1)) fun z hz ↦ lp_of_hasFDerivAt (h z hz) h1 (by simp)
    refine this.trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (q - q')]
  exact sub_eq_zero.1
    (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ ↦ by rw [zero_add]; exact key δ hδ))

namespace Sd

open Six Ruled

variable (n : ℕ) (P : Par)

/-- The pair of Lemma 6.2; for `P = 0` it is the chain of teeth. -/
noncomputable def Fh : ℝ² → ℝ := Ruled.F (-(2 * n + 1)) (ψ (chain n) P) (ql P.2)
noncomputable def Wh (j : Fin 2) : ℝ² → ℝ := Ruled.W (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) j

/-- The parameter of the ruling. -/
noncomputable def v (P : Par) (q : ℝ²) : ℝ := par (ql P.2) q

/-- The gradient of the difference of the scalars. -/
noncomputable def j₀ (q : ℝ²) : ℝ :=
  ql P.2 (v P q) * q 1 + ∫ s in (-(2 * n + 1) : ℝ)..v P q, ql P.1 s
noncomputable def j₁ (q : ℝ²) : ℝ := -∫ s in (-(2 * n + 1) : ℝ)..v P q, ψ (chain n) P s * ql P.2 s

/-- The assumptions: `S` is the constant for the functions `χ q`, the parameters are at most `μ`. -/
structure Hy (S μ r : ℝ) (P : Par) : Prop where
  S1 : 1 ≤ S
  bd : ∀ α : Fin 3 → ℝ, (∀ s, |ql α s| ≤ S * ‖α‖) ∧ ∀ s t, |ql α s - ql α t| ≤ S * ‖α‖ * |s - t|
  hP : ‖P‖ ≤ μ
  hr : 1 ≤ r
  sm : S * μ * r ≤ 1 / 2

variable {n P} {S μ r : ℝ}

namespace Hy

variable (H : Hy S μ r P)
include H

lemma μ0 : 0 ≤ μ := (norm_nonneg _).trans H.hP

lemma Sμ : 0 ≤ S * μ ∧ S * μ ≤ S * μ * r ∧ S * μ ≤ 1 / 2 := by
  have h1 := H.S1
  have h2 := H.μ0
  have h3 : 0 ≤ S * μ := by positivity
  have h4 : S * μ ≤ S * μ * r := le_mul_of_one_le_right h3 H.hr
  exact ⟨h3, h4, h4.trans H.sm⟩

lemma zero : Hy S μ r 0 := ⟨H.S1, H.bd, by rw [norm_zero]; exact H.μ0, H.hr, H.sm⟩

lemma q1 (s : ℝ) : |ql P.1 s| ≤ S * μ := ((H.bd P.1).1 s).trans (by
  have := H.S1
  gcongr
  exact (norm_fst_le P).trans H.hP)

lemma q2 (s : ℝ) : |ql P.2 s| ≤ S * μ := ((H.bd P.2).1 s).trans (by
  have := H.S1
  gcongr
  exact (norm_snd_le P).trans H.hP)

lemma ord : Ord (ql P.2) (S * μ) (S * μ) r := by
  refine ⟨H.q2, fun s t ↦ ((H.bd P.2).2 s t).trans ?_, by linarith [H.hr], H.sm⟩
  have := H.S1
  gcongr
  exact (norm_snd_le P).trans H.hP

lemma dens : Dens (-(2 * n + 1)) (2 * n + 1) (ψ (chain n) P) (2 * n + 2) := by
  have D := chain_dens n
  refine ⟨D.le, D.meas.add (ql_lb _).meas, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · exact (abs_add_le _ _).trans (by linarith [D.bdd s, H.q1 s, H.Sμ.2.2])
  · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h7 : 1 / 4 ≤ |s| := by
      by_contra hlt
      have := abs_lt.1 (not_le.1 hlt)
      exact hs ⟨by linarith, by linarith⟩
    rw [ψ, D.zero s hs, ql, χ_zero h7]
    ring

lemma dens₁ : Dens (-(2 * n + 1)) (2 * n + 1) (ql P.1) (S * μ) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨by linarith, (ql_lb _).meas, H.q1, fun s hs ↦ ?_⟩
  have h7 : 1 / 4 ≤ |s| := by
    by_contra hlt
    have := abs_lt.1 (not_le.1 hlt)
    exact hs ⟨by linarith, by linarith⟩
  rw [ql, χ_zero h7]
  ring

lemma spec {q : ℝ²} (hq : |q 1| < r) : q 0 = v P q + ql P.2 (v P q) * q 1 := H.ord.par_spec hq.le

omit H in
lemma ql_zero (α : Fin 3 → ℝ) {s : ℝ} (h : 1 / 4 ≤ |s|) : ql α s = 0 := by
  rw [ql, χ_zero h]
  ring

/-- Away from the middle the rulings are vertical. -/
lemma v_out {q : ℝ²} (hq : |q 1| < r) (h : 1 / 4 ≤ |q 0|) : v P q = q 0 :=
  H.ord.par_eq hq.le (by rw [ql_zero _ h]; ring)

lemma v_in {q : ℝ²} (hq : |q 1| < r) (h : |q 0| < 1 / 4) : |v P q| < 1 / 4 := by
  by_contra h1
  have h2 := H.spec hq
  rw [ql_zero _ (not_lt.1 h1), zero_mul, add_zero] at h2
  rw [← h2] at h1
  exact h1 h

omit H in
lemma ev {q : ℝ²} (hq : |q 1| < r) : ∀ᶠ z : ℝ² in 𝓝 q, |z 1| < r :=
  ((co 1).continuous.abs.continuousAt (x := q)).eventually (gt_mem_nhds hq)

lemma v_lip {q : ℝ²} (hq : |q 1| < r) : ∀ᶠ z in 𝓝 q, |v P z - v P q| ≤ 3 * ‖z - q‖ := by
  filter_upwards [ev hq] with z hz
  refine (H.ord.par_lip hq.le (H.spec hq) (H.spec hz)).trans ?_
  gcongr
  linarith [H.Sμ.2.2]

end Hy

lemma ψ_zero (s : ℝ) : ψ (chain n) 0 s = chain n s := by simp [ψ, ql]

lemma ql_z (s : ℝ) : ql (0 : Par).2 s = 0 := by simp [ql]

lemma ql_z' (s : ℝ) : ql 0 s = 0 := by simp [ql]

lemma v_zero (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < r) : v 0 q = q 0 := by
  have := H.zero.spec hq
  rw [ql_z, zero_mul, add_zero] at this
  exact this.symm

/-- The slope of the chain. -/
noncomputable def pc (n : ℕ) (x : ℝ) : ℝ := ∫ s in (-(2 * n + 1) : ℝ)..x, chain n s

lemma pc_le (x : ℝ) : |pc n x| ≤ 2 * (2 * n + 2) ^ 2 := by
  refine ((chain_dens n).prim_le x).trans ?_
  nlinarith [n.cast_nonneg (α := ℝ)]

/-- **The slope** of the perturbed strip. -/
lemma g₀_eq (H : Hy S μ r P) {q : ℝ²}
    (hq : |q 1| < r) : g₀ (-(2 * n + 1)) (ψ (chain n) P) (v P q) = pc n (q 0) + j₀ n P q := by
  have D := chain_dens n
  have hi := integrable_of_bdd D.meas D.bdd
  have hj := integrable_of_bdd (H.dens₁ (n := n)).meas H.q1
  have e1 : g₀ (-(2 * n + 1)) (ψ (chain n) P) (v P q) =
      pc n (v P q) + ∫ s in (-(2 * n + 1) : ℝ)..v P q, ql P.1 s := by
    rw [g₀, pc, ← integral_add (hi _ _) (hj _ _)]
    rfl
  rw [e1, j₀]
  have h1 := H.spec hq
  rcases le_or_gt (1 / 4) |q 0| with h | h
  · have h2 := H.v_out hq h
    rw [h2, Hy.ql_zero _ h]
    ring
  · have h2 := H.v_in hq h
    rw [pc, pc, (chain_prof n).mid _ (by linarith), (chain_prof n).mid _ (by linarith)]
    linarith

lemma g₁_eq (q : ℝ²) : g₁ (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) (v P q) = j₁ n P q := rfl

lemma g_zero (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < r) : g₀ (-(2 * n + 1)) (ψ (chain n) 0)
    (v 0 q) = pc n (q 0) ∧ g₁ (-(2 * n + 1)) (ψ (chain n) 0) (ql (0 : Par).2) (v 0 q) = 0 := by
  constructor
  · rw [v_zero H hq, g₀, pc]
    exact integral_congr fun s _ ↦ ψ_zero s
  · rw [g₁]
    simp [ql_z']

/-- **The gradient of the difference of the scalars.** -/
theorem hasF (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < r) :
    HasFDerivAt (Fh n 0) (pc n (q 0) • co 0 + (0 : ℝ) • co 1) q ∧
    HasFDerivAt (Fh n P) ((pc n (q 0) + j₀ n P q) • co 0 + j₁ n P q • co 1) q := by
  have h1 := (H.zero.dens (n := n)).hasFDerivAt_F H.zero.ord hq
  have h2 := (H.dens (n := n)).hasFDerivAt_F H.ord hq
  change HasFDerivAt _ (g₀ _ _ (v 0 q) • co 0 + g₁ _ _ _ (v 0 q) • co 1) q at h1
  change HasFDerivAt _ (g₀ _ _ (v P q) • co 0 + g₁ _ _ _ (v P q) • co 1) q at h2
  rw [(g_zero H hq).1, (g_zero H hq).2] at h1
  rw [g₀_eq H hq, g₁_eq] at h2
  exact ⟨h1, h2⟩

/-! ### Sizes of the gradient -/

lemma j_le (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < r) : |j₀ n P q| ≤ (4 * n + 3) * (S * μ * r) ∧
    |j₁ n P q| ≤ 2 * (2 * n + 2) ^ 2 * (S * μ * r) := by
  obtain ⟨s0, s1, s2⟩ := H.Sμ
  have s3 := s0.trans s1
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  constructor
  · refine (abs_add_le _ _).trans ?_
    have h1 : |ql P.2 (v P q) * q 1| ≤ S * μ * r := by
      rw [abs_mul]
      exact mul_le_mul (H.q2 _) hq.le (abs_nonneg _) s0
    have h2 := (H.dens₁ (n := n)).prim_le (v P q)
    have h3 : (4 * (n : ℝ) + 2) * (S * μ) ≤ (4 * n + 2) * (S * μ * r) := by gcongr
    linarith
  · rw [j₁, abs_neg]
    refine (((H.dens (n := n)).mul H.ord.cont H.q2).prim_le (v P q)).trans ?_
    calc
      (2 * (n : ℝ) + 2) * (S * μ) * (2 * n + 1 - -(2 * n + 1)) ≤
          (2 * n + 2) * (S * μ * r) * (2 * (2 * n + 2)) := by gcongr <;> linarith
      _ = _ := by ring

lemma prim_lip {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (h : ∀ s, |f s| ≤ M) (a x y : ℝ) :
    |(∫ s in a..x, f s) - ∫ s in a..y, f s| ≤ M * |x - y| := by
  have hi := integrable_of_bdd hf h
  rw [integral_interval_sub_left (hi _ _) (hi _ _)]
  have := norm_integral_le_of_norm_le_const (f := f) (C := M) (a := y) (b := x) fun s _ ↦ h s
  exact this

/-- The gradient is Lipschitz. -/
lemma j_lp (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < r) : Lp (7 * (S * μ * r)) (j₀ n P) q ∧
    Lp (3 * (2 * n + 2) * (S * μ * r)) (j₁ n P) q := by
  obtain ⟨s0, s1, s2⟩ := H.Sμ
  have s3 := s0.trans s1
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hv := H.v_lip hq
  constructor
  · filter_upwards [hv] with z hz
    have h1 : |z 1 - q 1| ≤ ‖z - q‖ := PiLp.norm_apply_le (z - q) 1
    have h2 := H.ord.lip (v P z) (v P q)
    have h3 := prim_lip (H.dens₁ (n := n)).meas H.q1 (-(2 * n + 1)) (v P z) (v P q)
    have hN := norm_nonneg (z - q)
    have e : j₀ n P z - j₀ n P q = ql P.2 (v P z) * (z 1 - q 1) +
        (ql P.2 (v P z) - ql P.2 (v P q)) * q 1 + ((∫ s in (-(2 * n + 1) : ℝ)..v P z, ql P.1 s) -
        ∫ s in (-(2 * n + 1) : ℝ)..v P q, ql P.1 s) := by
      rw [j₀, j₀]
      ring
    have t1 : |ql P.2 (v P z) * (z 1 - q 1)| ≤ S * μ * ‖z - q‖ := by
      rw [abs_mul]
      exact mul_le_mul (H.q2 _) h1 (abs_nonneg _) s0
    have t2 : |(ql P.2 (v P z) - ql P.2 (v P q)) * q 1| ≤ S * μ * (3 * ‖z - q‖) * r := by
      rw [abs_mul]
      exact mul_le_mul (h2.trans (by gcongr)) hq.le (abs_nonneg _) (by positivity)
    have t3 : S * μ * |v P z - v P q| ≤ S * μ * (3 * ‖z - q‖) := by gcongr
    rw [Real.norm_eq_abs, e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have t4 : S * μ * ‖z - q‖ ≤ S * μ * r * ‖z - q‖ := by gcongr
    linarith
  · filter_upwards [hv] with z hz
    have D := (H.dens (n := n)).mul H.ord.cont H.q2
    have h3 := prim_lip D.meas D.bdd (-(2 * n + 1)) (v P z) (v P q)
    rw [Real.norm_eq_abs, j₁, j₁, neg_sub_neg, abs_sub_comm]
    refine h3.trans ?_
    calc
      (2 * (n : ℝ) + 2) * (S * μ) * |v P z - v P q| ≤
          (2 * n + 2) * (S * μ * r) * (3 * ‖z - q‖) := by gcongr
      _ = _ := by ring

/-! ### The vector -/

/-- The components of the gradient of the vector. -/
noncomputable def w₀ (j : Fin 2) (q : ℝ²) : ℝ :=
  g₀ (-(2 * n + 1)) (Ruled.dens (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) j) (v P q)
noncomputable def w₁ (j : Fin 2) (q : ℝ²) : ℝ :=
  g₁ (-(2 * n + 1)) (Ruled.dens (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) j) (ql P.2) (v P q)

lemma hasW (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < r) (j : Fin 2) :
    HasFDerivAt (Wh n P j) (w₀ (n := n) (P := P) j q • co 0 + w₁ (n := n) (P := P) j q • co 1) q :=
  ((H.dens (n := n)).dens H.ord j).hasFDerivAt_F H.ord hq

lemma w₀_zero (H : Hy S μ r P) {q : ℝ²}
    (hq : |q 1| < r) : w₀ (n := n) (P := P) 0 q = (pc n (q 0) + j₀ n P q) ^ 2 := by
  have hi := integrable_of_bdd (H.dens (n := n)).meas H.dens.bdd
  rw [← g₀_eq H hq, g₀, ← integral_primitive_mul hi, w₀, g₀]
  refine integral_congr fun s _ ↦ ?_
  change 2 * ψ (chain n) P s * (if (0 : Fin 2) = 0 then _ else _) = _
  rw [ite_eq_left rfl, g₀]
  ring

lemma dens_one (s : ℝ) : Ruled.dens (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) 1 s =
    ψ (chain n) P s * (-(2 * ∫ t in (-(2 * n + 1) : ℝ)..s, ψ (chain n) P t * ql P.2 t)) := by
  rw [Ruled.dens, ite_eq_right one_ne_zero, g₁]
  ring

lemma dens_nil (H : Hy S μ r P) : Dens (-(2 * n + 1)) (2 * n + 1)
    (Ruled.dens (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) 0) (4 * (2 * n + 2) ^ 3) := by
  have D := H.dens (n := n)
  have h := D.mul (f := fun s ↦ 2 * ∫ t in (-(2 * n + 1) : ℝ)..s, ψ (chain n) P t)
      (D.cont_prim.const_mul 2) (T := 4 * (2 * n + 2) ^ 2) fun s ↦ by
    rw [abs_mul, abs_two]
    have := D.prim_le s
    nlinarith [n.cast_nonneg (α := ℝ)]
  have e : Ruled.dens (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) 0 = fun s ↦
      ψ (chain n) P s * (2 * ∫ t in (-(2 * n + 1) : ℝ)..s, ψ (chain n) P t) := funext fun s ↦ by
      rw [Ruled.dens, ite_eq_left rfl, g₀]
      ring
  rw [e]
  convert h using 1
  ring

lemma dens_uno (H : Hy S μ r P) : Dens (-(2 * n + 1)) (2 * n + 1)
    (Ruled.dens (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) 1) (4 * (2 * n + 2) ^ 3 * (S * μ * r)) := by
  have D := H.dens (n := n)
  have D' := D.mul H.ord.cont H.q2
  obtain ⟨s0, s1, s2⟩ := H.Sμ
  have s3 := s0.trans s1
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := D.mul (f := fun s ↦ -(2 * ∫ t in (-(2 * n + 1) : ℝ)..s, ψ (chain n) P t * ql P.2 t))
      (D'.cont_prim.const_mul 2).neg (T := 4 * (2 * n + 2) ^ 2 * (S * μ * r)) fun s ↦ by
      rw [abs_neg, abs_mul, abs_two]
      have h1 := D'.prim_le s
      have h2 : (2 * (n : ℝ) + 2) * (S * μ) * (2 * n + 1 - -(2 * n + 1)) ≤
          (2 * n + 2) * (S * μ * r) * (2 * (2 * n + 2)) := by gcongr <;> linarith
      linarith
  rw [funext dens_one]
  convert h using 1
  ring

/-- The gradients of the vectors differ by at most `C μ r`. -/
lemma w_le (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < r) :
    (|w₀ (n := n) (P := P) 0 q - pc n (q 0) ^ 2| ≤ 40 * (2 * n + 2) ^ 4 * (S * μ * r) ∧
    |w₁ (n := n) (P := P) 0 q| ≤ 40 * (2 * n + 2) ^ 4 * (S * μ * r)) ∧
    |w₀ (n := n) (P := P) 1 q| ≤ 40 * (2 * n + 2) ^ 4 * (S * μ * r) ∧
    |w₁ (n := n) (P := P) 1 q| ≤ 40 * (2 * n + 2) ^ 4 * (S * μ * r) := by
  obtain ⟨s0, s1, s2⟩ := H.Sμ
  have s3 := s0.trans s1
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * n + 2 := ⟨_, rfl⟩
  have hM2 : 2 ≤ M := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = S * μ * r := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; linarith
  have he1 : e ≤ 1 / 2 := by rw [he]; exact H.sm
  have hab : (2 * (n : ℝ) + 1 - -(2 * n + 1)) ≤ 2 * M := by linarith
  have hab0 : (0 : ℝ) ≤ 2 * (n : ℝ) + 1 - -(2 * n + 1) := by linarith
  have a1 := (j_le (n := n) H hq).1
  have a2 := pc_le (n := n) (q 0)
  have D0 := dens_nil (n := n) H
  have D1 := dens_uno (n := n) H
  have d0 := (D0.mul H.ord.cont H.q2).prim_le (v P q)
  have d1 := D1.prim_le (v P q)
  have d2 := (D1.mul H.ord.cont H.q2).prim_le (v P q)
  rw [← he] at a1 D1 d1 d2 ⊢
  rw [← hM] at a2 D0 D1 d0 d1 d2 ⊢
  have M3 : 0 ≤ M ^ 3 := by positivity
  have M4 : 0 ≤ M ^ 4 := by positivity
  have hSe : S * μ ≤ e := by rw [he]; exact s1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [w₀_zero H hq]
    have e1 :
        (pc n (q 0) + j₀ n P q) ^ 2 - pc n (q 0) ^ 2 = j₀ n P q * (2 * pc n (q 0) + j₀ n P q) := by
      ring
    have a3 : |j₀ n P q| ≤ 2 * M * e := a1.trans (by gcongr; linarith)
    have a4 : |2 * pc n (q 0) + j₀ n P q| ≤ 5 * M ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      have : 2 * M * e ≤ 2 * M * (1 / 2) := by gcongr
      nlinarith
    rw [e1, abs_mul]
    calc _ ≤ 2 * M * e * (5 * M ^ 2) := mul_le_mul a3 a4 (abs_nonneg _) (by positivity)
      _ = 10 * M ^ 3 * e := by ring
      _ ≤ 40 * M ^ 4 * e := by gcongr ?_ * e; nlinarith
  · rw [w₁, g₁, abs_neg]
    refine d0.trans ?_
    calc _ ≤ 4 * M ^ 3 * e * (2 * M) := by gcongr
      _ = 8 * M ^ 4 * e := by ring
      _ ≤ _ := by gcongr; norm_num
  · rw [w₀, g₀]
    refine d1.trans ?_
    calc _ ≤ 4 * M ^ 3 * e * (2 * M) := by gcongr
      _ = 8 * M ^ 4 * e := by ring
      _ ≤ _ := by gcongr; norm_num
  · rw [w₁, g₁, abs_neg]
    refine d2.trans ?_
    calc _ ≤ 4 * M ^ 3 * e * (1 / 2) * (2 * M) := by gcongr
      _ = 4 * M ^ 4 * e := by ring
      _ ≤ _ := by gcongr; norm_num

/-- For the chain the gradient of the vector is `Φ'² e₀ ⊗ e₀`. -/
lemma w_zero (H : Hy S μ r P) {q : ℝ²}
    (hq : |q 1| < r) : w₀ (n := n) (P := 0) 0 q = pc n (q 0) ^ 2 ∧ w₁ (n := n) (P := 0) 0 q = 0 ∧
    w₀ (n := n) (P := 0) 1 q = 0 ∧ w₁ (n := n) (P := 0) 1 q = 0 := by
  have e1 : j₀ n 0 q = 0 := by simp [j₀, ql]
  refine ⟨by rw [w₀_zero H.zero hq, e1, add_zero], ?_, ?_, ?_⟩
  · rw [w₁, g₁]
    simp [ql_z']
  · rw [w₀, g₀, integral_congr (g := fun _ ↦ (0 : ℝ)) fun s _ ↦ by simp only [dens_one, ql_z]; simp]
    simp
  · rw [w₁, g₁]
    simp [ql_z']

/-! ### Outside of the middle -/

/-- On the left there is no difference. -/
theorem left (H : Hy S μ r P) {q : ℝ²} (hq : |q 1| < r) (h : q 0 ≤ -(1 / 4)) :
    Fh n P q = Fh n 0 q ∧ (∀ j, Wh n P j q = Wh n 0 j q) ∧ j₀ n P q = 0 ∧ j₁ n P q = 0 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hv := H.v_out hq (le_abs.2 (.inr (by linarith)))
  have hv0 := v_zero H hq
  have key : ∀ {x : ℝ}, x ≤ -(1 / 4) → ∀ s ∈ uIcc (-(2 * n + 1) : ℝ) x, ∀ α, ql α s = 0 :=
    fun {x} hx s hs α ↦ by
    refine Hy.ql_zero α (le_abs.2 (.inr ?_))
    rcases mem_uIcc.1 hs with h1 | h1 <;> linarith [h1.1, h1.2]
  have hR : ∀ f g : ℝ → ℝ, (∀ s ∈ uIcc (-(2 * n + 1) : ℝ) (q 0), f s = g s) →
      Ruled.F (-(2 * n + 1)) f (ql P.2) q = Ruled.F (-(2 * n + 1)) g (ql (0 : Par).2) q :=
    fun f g hfg ↦ by
    change Ruled.R _ _ _ (v P q) q = Ruled.R _ _ _ (v 0 q) q
    rw [hv, hv0, Ruled.R, Ruled.R]
    refine integral_congr fun s hs ↦ ?_
    simp only [hfg s hs, key h s hs]
  have hψ : ∀ {x : ℝ}, x ≤ -(1 / 4) →
      ∀ s ∈ uIcc (-(2 * n + 1) : ℝ) x, ψ (chain n) P s = ψ (chain n) 0 s := fun hx s hs ↦ by
    rw [ψ_zero, ψ, key hx s hs, add_zero]
  refine ⟨hR _ _ (hψ h), Fin.forall_fin_two.2 ⟨hR _ _ fun s hs ↦ ?_, hR _ _ fun s hs ↦ ?_⟩, ?_, ?_⟩
  · have hs' : s ≤ -(1 / 4) := by rcases mem_uIcc.1 hs with h1 | h1 <;> linarith [h1.1, h1.2]
    rw [Ruled.dens, Ruled.dens, ite_eq_left rfl, ite_eq_left rfl, hψ h s hs, g₀, g₀,
      integral_congr (hψ hs')]
  · have hs' : s ≤ -(1 / 4) := by rcases mem_uIcc.1 hs with h1 | h1 <;> linarith [h1.1, h1.2]
    rw [dens_one, dens_one, hψ h s hs]
    congr 3
    refine integral_congr fun t ht ↦ ?_
    simp only [key hs' t ht, mul_zero]
  · rw [j₀, hv, Hy.ql_zero _ (le_abs.2 (.inr (by linarith)) : 1 / 4 ≤ |q 0|),
      integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ key h s hs P.1]
    simp
  · rw [j₁, hv,
        integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by simp only [key h s hs P.2, mul_zero]]
    simp

/-- A function with constant gradient for `x₀ ≥ 1/4` which vanishes far away is zero. -/
lemma zero_of {f : ℝ² → ℝ} {L : ℝ² →L[ℝ] ℝ} {b : ℝ} (hr : 1 ≤ r)
    (hb : 1 / 4 ≤ b) (h : ∀ q : ℝ², |q 1| < r → 1 / 4 ≤ q 0 → HasFDerivAt f L q)
    (h0 : ∀ q : ℝ², |q 1| < r → b ≤ q 0 → f q = 0) :
    L = 0 ∧ ∀ q : ℝ², |q 1| < r → 1 / 4 ≤ q 0 → f q = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ², p = !₂[b + 1, 0] := ⟨_, rfl⟩
  have p0 : p 0 = b + 1 := by rw [hp]; rfl
  have p1 : p 1 = 0 := by rw [hp]; rfl
  have hp1 : |p 1| < r := by rw [p1, abs_zero]; linarith
  have hev : f =ᶠ[𝓝 p] fun _ ↦ 0 := by
    have h1 : ∀ᶠ z : ℝ² in 𝓝 p, |z 1| < r :=
      ((co 1).continuous.abs.continuousAt (x := p)).eventually (gt_mem_nhds hp1)
    have h2 : ∀ᶠ z : ℝ² in 𝓝 p, b < z 0 :=
      ((co 0).continuous.continuousAt (x := p)).eventually (lt_mem_nhds (by
      change b < p 0
      linarith))
    filter_upwards [h1, h2] with z hz1 hz2 using h0 z hz1 hz2.le
  have hL : L = 0 :=
    (h p hp1 (by linarith)).unique ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hev)
  refine ⟨hL, fun q hq hq0 ↦ ?_⟩
  subst hL
  rw [const_of_grad (f := f) (q := q) (q' := p) fun z hz ↦ ?_, h0 p hp1 (by linarith)]
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  refine h _ ?_ ?_
  · change |s * p 1 + t * q 1| < r
    rw [p1, mul_zero, zero_add, abs_mul, abs_of_nonneg ht]
    calc t * |q 1| ≤ 1 * |q 1| := by gcongr; linarith
      _ < r := by rwa [one_mul]
  · change 1 / 4 ≤ s * p 0 + t * q 0
    rw [p0]
    nlinarith

lemma tail {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ s, |f s| ≤ M)
    (h : ∀ s, 1 / 4 ≤ s → f s = 0) (a : ℝ) {x : ℝ} (hx : 1 / 4 ≤ x) :
    ∫ s in a..x, f s = ∫ s in a..(1 / 4 : ℝ), f s := by
  have hi := integrable_of_bdd hf hM
  have h0 : ∫ s in (1 / 4 : ℝ)..x, f s = 0 := by
    rw [integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ h s (by
      rw [uIcc_of_le hx] at hs
      exact hs.1)]
    simp
  rw [← integral_add_adjacent_intervals (hi a (1 / 4)) (hi (1 / 4) x), h0, add_zero]

/-- **On the right the difference is a change of gauge.** The values far away are the ones of
`exists_strip`. -/
theorem right (H : Hy S μ r P) {P₁ P₂ θ A C₁ C₂ : ℝ} (hR : ∀ q : ℝ², |q 1| < r → 2 * n + 1 ≤ q 0 →
    Fh n P q = P₁ * q 0 + P₂ * q 1 + A ∧ Wh n P 0 q = P₁ ^ 2 * q 0 + (P₁ * P₂ - θ) * q 1 +
    ((2 * n + 1) / 6 + C₁) ∧ Wh n P 1 q = (P₁ * P₂ + θ) * q 0 + P₂ ^ 2 * q 1 + C₂) (h0 : ∀ q : ℝ²,
    |q 1| < r → 2 * n + 1 ≤ q 0 → Fh n 0 q = 0 ∧ Wh n 0 0 q = (2 * n + 1) / 6 ∧ Wh n 0 1 q = 0)
    {q : ℝ²} (hq : |q 1| < r) (hx : 1 / 4 ≤ q 0) :
    j₀ n P q = P₁ ∧ j₁ n P q = P₂ ∧ Fh n P q = Fh n 0 q + (P₁ * q 0 + P₂ * q 1 + A) ∧
    Wh n P 0 q = Wh n 0 0 q + 2 * P₁ * Fh n 0 q + (P₁ ^ 2 * q 0 + (P₁ * P₂ - θ) * q 1 + C₁) ∧
    Wh n P 1 q = Wh n 0 1 q + 2 * P₂ * Fh n 0 q + ((P₁ * P₂ + θ) * q 0 + P₂ ^ 2 * q 1 + C₂) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hb : (1 / 4 : ℝ) ≤ 2 * n + 1 := by linarith
  have hz : ∀ s : ℝ, 1 / 4 ≤ s → ∀ α, ql α s = 0 :=
    fun s hs α ↦ Hy.ql_zero α (hs.trans (le_abs_self s))
  have hv : ∀ q : ℝ², |q 1| < r → 1 / 4 ≤ q 0 → v P q = q 0 :=
    fun q hq hx ↦ H.v_out hq (hx.trans (le_abs_self _))
  -- the gradient of the scalar
  obtain ⟨J₀, hJ₀⟩ : ∃ J, J = ∫ s in (-(2 * n + 1) : ℝ)..(1 / 4), ql P.1 s := ⟨_, rfl⟩
  obtain ⟨J₁, hJ₁⟩ :
      ∃ J, J = -∫ s in (-(2 * n + 1) : ℝ)..(1 / 4), ψ (chain n) P s * ql P.2 s := ⟨_, rfl⟩
  have D := H.dens (n := n)
  have Dz := D.mul H.ord.cont H.q2
  have hDz : ∀ s : ℝ, 1 / 4 ≤ s → ψ (chain n) P s * ql P.2 s = 0 :=
    fun s hs ↦ by rw [hz s hs, mul_zero]
  have c0 : ∀ q : ℝ², |q 1| < r → 1 / 4 ≤ q 0 → j₀ n P q = J₀ := fun q hq hx ↦ by
    rw [j₀, hv q hq hx, hz _ hx, tail (H.dens₁ (n := n)).meas H.q1 (fun s hs ↦ hz s hs _) _ hx, hJ₀]
    ring
  have c1 : ∀ q : ℝ², |q 1| < r → 1 / 4 ≤ q 0 → j₁ n P q = J₁ := fun q hq hx ↦ by
    rw [j₁, hv q hq hx, tail Dz.meas Dz.bdd hDz _ hx, hJ₁]
  have ha : ∀ (q : ℝ²) (a b c : ℝ),
      HasFDerivAt (fun z : ℝ² ↦ a * z 0 + b * z 1 + c) (a • co 0 + b • co 1) q := fun q a b c ↦
      (((hasFDerivAt_co 0 q).const_mul a).add ((hasFDerivAt_co 1 q).const_mul b)).add_const c
  have e0 : ∀ a b : ℝ, (a • co 0 + b • co 1 : ℝ² →L[ℝ] ℝ) = 0 → a = 0 ∧ b = 0 := fun a b h ↦ by
    have h1 := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (e 0)) h
    have h2 := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (e 1)) h
    exact ⟨by simpa [e] using h1, by simpa [e] using h2⟩
  have F1 := zero_of (f := fun z ↦ Fh n P z - Fh n 0 z - (P₁ * z 0 + P₂ * z 1 + A)) (L :=
      (J₀ - P₁) • co 0 + (J₁ - P₂) • co 1) H.hr hb (fun q hq hx ↦ by
      obtain ⟨h1, h2⟩ := hasF (n := n) H hq
      refine ((h2.sub h1).sub (ha q P₁ P₂ A)).congr_fderiv ?_
      rw [c0 q hq hx, c1 q hq hx]
      module) fun q hq hx ↦ by
      rw [(hR q hq hx).1, (h0 q hq hx).1]
      ring
  obtain ⟨g1, g2⟩ := e0 _ _ F1.1
  have g1 : J₀ = P₁ := by linarith
  have g2 : J₁ = P₂ := by linarith
  -- the vector
  have D0 := dens_nil (n := n) H
  have D1 := dens_uno (n := n) H
  have t0 : ∀ j, ∃ B, ∀ q : ℝ², |q 1| < r → 1 / 4 ≤ q 0 → w₁ (n := n) (P := P) j q = B := fun j ↦ by
    have key : ∀ {f : ℝ → ℝ} {M : ℝ}, Dens (-(2 * n + 1)) (2 * n + 1) f M → ∃ B, ∀ q : ℝ²,
        |q 1| < r → 1 / 4 ≤ q 0 → g₁ (-(2 * n + 1)) f (ql P.2) (v P q) = B := fun {f M} E ↦ by
      have E' := E.mul H.ord.cont H.q2
      exact ⟨_, fun q hq hx ↦ by
          rw [g₁, hv q hq hx, tail E'.meas E'.bdd (fun s hs ↦ by rw [hz s hs, mul_zero]) _ hx]⟩
    revert j
    exact Fin.forall_fin_two.2 ⟨key D0, key D1⟩
  obtain ⟨B₀, hB₀⟩ := t0 0
  obtain ⟨B₁, hB₁⟩ := t0 1
  have t1 : ∃ B,
      ∀ q : ℝ², |q 1| < r → 1 / 4 ≤ q 0 → w₀ (n := n) (P := P) 1 q = 2 * P₂ * pc n (q 0) + B := by
    have E := chain_dens n
    have hi := integrable_of_bdd E.meas E.bdd
    have hi1 := integrable_of_bdd D1.meas D1.bdd
    refine ⟨(∫ s in (-(2 * n + 1) : ℝ)..(1 / 4), Ruled.dens (-(2 * n + 1)) (ψ (chain n) P) (ql P.2)
      1 s) - 2 * P₂ * pc n (1 / 4), fun q hq hx ↦ ?_⟩
    have h1 : ∫ s in (1 / 4 : ℝ)..q 0, Ruled.dens (-(2 * n + 1)) (ψ (chain n) P) (ql P.2) 1 s =
        2 * P₂ * ∫ s in (1 / 4 : ℝ)..q 0, chain n s := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx] at hs
      have h2 : ∫ t in (-(2 * n + 1) : ℝ)..s, ψ (chain n) P t * ql P.2 t = -P₂ := by
        rw [tail Dz.meas Dz.bdd hDz _ hs.1, ← g2, hJ₁, neg_neg]
      simp only [dens_one]
      rw [h2, ψ, hz s hs.1, add_zero]
      ring
    have k1 := integral_add_adjacent_intervals (hi1 (-(2 * n + 1)) (1 / 4)) (hi1 (1 / 4) (q 0))
    have k2 := integral_add_adjacent_intervals (hi (-(2 * n + 1)) (1 / 4)) (hi (1 / 4) (q 0))
    rw [h1] at k1
    rw [w₀, g₀, hv q hq hx, ← k1, pc, pc, ← k2]
    ring
  obtain ⟨B₂, hB₂⟩ := t1
  have W0 := zero_of (f := fun z ↦
      Wh n P 0 z - Wh n 0 0 z - 2 * P₁ * Fh n 0 z - (P₁ ^ 2 * z 0 + (P₁ * P₂ - θ) * z 1 + C₁)) (L :=
      (0 : ℝ) • co 0 + (B₀ - (P₁ * P₂ - θ)) • co 1) H.hr hb (fun q hq hx ↦ by
      have h1 := hasW (n := n) H hq 0
      have h2 := hasW (n := n) H.zero hq 0
      refine (((h1.sub h2).sub ((hasF (n := n) H hq).1.const_mul (2 * P₁))).sub
          (ha q _ _ C₁)).congr_fderiv ?_
      rw [w₀_zero H hq, (w_zero H hq).1, (w_zero H hq).2.1, hB₀ q hq hx, c0 q hq hx, g1]
      module) fun q hq hx ↦ by
      rw [(hR q hq hx).2.1, (h0 q hq hx).1, (h0 q hq hx).2.1]
      ring
  have W1 := zero_of (f := fun z ↦
      Wh n P 1 z - Wh n 0 1 z - 2 * P₂ * Fh n 0 z - ((P₁ * P₂ + θ) * z 0 + P₂ ^ 2 * z 1 + C₂)) (L :=
      (B₂ - (P₁ * P₂ + θ)) • co 0 + (B₁ - P₂ ^ 2) • co 1) H.hr hb (fun q hq hx ↦ by
      have h1 := hasW (n := n) H hq 1
      have h2 := hasW (n := n) H.zero hq 1
      refine (((h1.sub h2).sub ((hasF (n := n) H hq).1.const_mul (2 * P₂))).sub
          (ha q _ _ C₂)).congr_fderiv ?_
      rw [hB₂ q hq hx, (w_zero H hq).2.2.1, (w_zero H hq).2.2.2, hB₁ q hq hx]
      module) fun q hq hx ↦ by
      rw [(hR q hq hx).2.2, (h0 q hq hx).1, (h0 q hq hx).2.2]
      ring
  refine ⟨(c0 q hq hx).trans g1, (c1 q hq hx).trans g2, ?_, ?_, ?_⟩
  · have := F1.2 q hq hx
    simp only at this
    linarith
  · have := W0.2 q hq hx
    simp only at this
    linarith
  · have := W1.2 q hq hx
    simp only at this
    linarith

end Sd

end Confinement
