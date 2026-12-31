/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Cutoff
import Confinement.Filling.Chord
import Confinement.Isotropy.Isotropy

/-!
# Joining two pairs with a cutoff function
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The function `(1 - η) g + η f`. -/
def bl (η g f : ℝ² → ℝ) (y : ℝ²) : ℝ := g y + η y * (f y - g y)

section

variable {η g f : ℝ² → ℝ} {y : ℝ²}

lemma hasFDerivAt_bl (hη : DifferentiableAt ℝ η y) (hg : DifferentiableAt ℝ g y)
    (hf : DifferentiableAt ℝ f y) : HasFDerivAt (bl η g f) (fderiv ℝ g y +
      (η y • (fderiv ℝ f y - fderiv ℝ g y) + (f y - g y) • fderiv ℝ η y)) y :=
  hg.hasFDerivAt.add (hη.hasFDerivAt.mul (hf.hasFDerivAt.sub hg.hasFDerivAt))

end

/-- [CM], Section 5.1: the defect is concave, up to the derivatives of the cutoff function. -/
theorem qs_bl_ge {η G F : ℝ² → ℝ} {Z W : Fin 2 → ℝ² → ℝ} {y : ℝ²} (hη : DifferentiableAt ℝ η y)
    (h01 : 0 ≤ η y ∧ η y ≤ 1) (hG : DifferentiableAt ℝ G y) (hF : DifferentiableAt ℝ F y)
    (hZ : ∀ j, DifferentiableAt ℝ (Z j) y) (hW : ∀ j, DifferentiableAt ℝ (W j) y)
    {P N u m : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hu : 0 ≤ u) (huN : u * N ≤ 1)
    (dG : ‖fderiv ℝ G y‖ ≤ P) (dF : ‖fderiv ℝ F y‖ ≤ P) (dη : ‖fderiv ℝ η y‖ ≤ N)
    (u₀ : |F y - G y| ≤ u) (w₀ : ∀ j, |W j y - Z j y| ≤ u) {d : ℝ²}
    (h₁ : m * ‖d‖ ^ 2 ≤ qs G Z y d) (h₂ : m * ‖d‖ ^ 2 ≤ qs F W y d) :
    (m - u * N * (3 + 2 * P)) * ‖d‖ ^ 2 ≤
      qs (bl η G F) (fun j ↦ bl η (Z j) (W j)) y d := by
  have hap : ∀ {L : ℝ² →L[ℝ] ℝ} {B : ℝ}, ‖L‖ ≤ B → |L d| ≤ B * ‖d‖ := fun {L B} h ↦
    (L.le_opNorm d).trans (mul_le_mul_of_nonneg_right h (norm_nonneg d))
  have hdj : ∀ j, |d j| ≤ ‖d‖ := fun j ↦ by simpa using PiLp.norm_apply_le d j
  have a1 := hap dG
  have a2 := hap dF
  have a3 := hap dη
  rw [qs] at h₁ h₂ ⊢
  rw [(hasFDerivAt_bl hη hG hF).fderiv, (hasFDerivAt_bl hη (hZ 0) (hW 0)).fderiv,
    (hasFDerivAt_bl hη (hZ 1) (hW 1)).fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sub_apply]
  have w0 := w₀ 0
  have w1 := w₀ 1
  have d0 := hdj 0
  have d1 := hdj 1
  set t := η y
  set a := fderiv ℝ G y d
  set a' := fderiv ℝ F y d
  set ν := fderiv ℝ η y d
  set U := F y - G y
  set u0 := W 0 y - Z 0 y
  set u1 := W 1 y - Z 1 y
  set r := ‖d‖
  have hr : 0 ≤ r := norm_nonneg _
  have b1 : |a + t * (a' - a)| ≤ P * r := by
    rw [show a + t * (a' - a) = (1 - t) * a + t * a' by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg (by linarith [h01.2])]
    nlinarith [h01.1, h01.2]
  have b2 : |U * ν| ≤ u * N * r := by
    rw [abs_mul, mul_assoc]
    gcongr
  have b3 : |u0 * ν * d 0| ≤ u * N * r * r := by
    rw [abs_mul, abs_mul, mul_assoc u]
    gcongr
  have b4 : |u1 * ν * d 1| ≤ u * N * r * r := by
    rw [abs_mul, abs_mul, mul_assoc u]
    gcongr
  have b5 : |(a + t * (a' - a)) * (U * ν)| ≤ P * r * (u * N * r) := by
    rw [abs_mul]
    gcongr
  have b6 : (U * ν) ^ 2 ≤ u * N * r ^ 2 := by
    rw [← sq_abs]
    calc _ ≤ (u * N * r) ^ 2 := by gcongr
      _ = (u * N) * (u * N) * r ^ 2 := by ring
      _ ≤ (u * N) * 1 * r ^ 2 := by gcongr
      _ = _ := by ring
  have b7 : 0 ≤ t * (1 - t) * (a - a') ^ 2 :=
    mul_nonneg (mul_nonneg h01.1 (by linarith [h01.2])) (sq_nonneg _)
  have c3 := (abs_le.1 b3).1
  have c4 := (abs_le.1 b4).1
  have c5 := (abs_le.1 b5).2
  have e1 := mul_le_mul_of_nonneg_left h₁ (by linarith [h01.2] : 0 ≤ 1 - t)
  have e2 := mul_le_mul_of_nonneg_left h₂ h01.1
  linear_combination e1 + e2 + b7 + b6 + c3 + c4 + 2 * c5

lemma qs_le_of_lip {G : ℝ² → ℝ} {Z : Fin 2 → ℝ² → ℝ} {K : ℝ≥0} (hZ : ∀ j, LipschitzWith K (Z j))
    (y d : ℝ²) : qs G Z y d ≤ 2 * K * ‖d‖ ^ 2 := by
  have h1 : ∀ j, fderiv ℝ (Z j) y d * d j ≤ K * ‖d‖ * ‖d‖ := fun j ↦ by
    have hdj : |d j| ≤ ‖d‖ := by simpa using PiLp.norm_apply_le d j
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have h2 := (fderiv ℝ (Z j) y).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ (hZ j)) d
    rw [Real.norm_eq_abs] at h2
    gcongr
  rw [qs]
  nlinarith [h1 0, h1 1, sq_nonneg (fderiv ℝ G y d)]

lemma lip_conv {g : ℝ² → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith K (conv g (kε ε)) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    ((contDiff_conv (locInt_of_lip hg) (kε_smooth ε) (kε_compact hε)).differentiable (by simp))
    fun x ↦ ?_
  refine NNReal.coe_le_coe.1 ?_
  rw [coe_nnNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ K.2 fun d ↦ ?_
  rw [fderiv_conv_lip hg hε, Real.norm_eq_abs]
  refine abs_conv_le hε (locInt_fderiv hg d) (.of_forall fun y _ ↦ ?_)
  exact (fderiv ℝ g y).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hg) d

/-- The data for joining a function `g`, given in a neighborhood of the boundary, with a function
`f`. The function `b` is the distance to the boundary. -/
structure Join (s N N₂ D K₁ u : ℝ) (b η g f : ℝ² → ℝ) : Prop where
  s_pos : 0 < s
  N_nonneg : 0 ≤ N
  N₂_nonneg : 0 ≤ N₂
  D_nonneg : 0 ≤ D
  K_nonneg : 0 ≤ K₁
  u_nonneg : 0 ≤ u
  b_lip : ∀ x y, |b x - b y| ≤ ‖x - y‖
  smooth : ContDiff ℝ ∞ η
  mem01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1
  zero : ∀ y, b y ≤ 17 / 8 * s → η y = 0
  one : ∀ y, 21 / 8 * s ≤ b y → η y = 1
  d1 : ∀ y, ‖fderiv ℝ η y‖ ≤ N
  d2 : ∀ y y', ‖fderiv ℝ η y - fderiv ℝ η y'‖ ≤ N₂ * ‖y - y'‖
  proj : ∀ q, s ≤ b q → ∃ p, b p = s ∧ ‖q - p‖ ≤ D
  lip_g : ∀ x y, |g x - g y| ≤ K₁ * ‖x - y‖
  lip_f : ∀ x y, |f x - f y| ≤ K₁ * ‖x - y‖
  close : ∀ y, s ≤ b y → b y ≤ 3 * s → |f y - g y| ≤ u

section

variable {s N N₂ D K₁ u : ℝ} {b η g f : ℝ² → ℝ}

lemma Join.continuous (J : Join s N N₂ D K₁ u b η g f) : Continuous b :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using J.b_lip x y).continuous

lemma Join.eq_g (J : Join s N N₂ D K₁ u b η g f) {y : ℝ²} (hy : b y ≤ 17 / 8 * s) :
    bl η g f y = g y := by simp [bl, J.zero y hy]

lemma Join.ev_g (J : Join s N N₂ D K₁ u b η g f) {y : ℝ²} (hy : b y < 17 / 8 * s) :
    bl η g f =ᶠ[𝓝 y] g := by
  filter_upwards [J.continuous.continuousAt.eventually_lt continuousAt_const hy] with z hz
  exact J.eq_g hz.le

lemma Join.ev_f (J : Join s N N₂ D K₁ u b η g f) {y : ℝ²} (hy : 21 / 8 * s < b y) :
    bl η g f =ᶠ[𝓝 y] f := by
  filter_upwards [continuousAt_const.eventually_lt J.continuous.continuousAt hy] with z hz
  simp [bl, J.one z hz.le]

/-- The Lipschitz constant of the function obtained by joining. -/
lemma Join.lip (J : Join s N N₂ D K₁ u b η g f) (x y : ℝ²) :
    |bl η g f x - bl η g f y| ≤ (3 * K₁ + N * (u + 2 * K₁ * D)) * ‖x - y‖ := by
  have hK := J.K_nonneg
  have hu := J.u_nonneg
  have hD := J.D_nonneg
  have hN := J.N_nonneg
  have hU : ∀ q, s ≤ b q → |f q - g q| ≤ u + 2 * K₁ * D := fun q hq ↦ by
    obtain ⟨p, hp, hqp⟩ := J.proj q hq
    have h1 := J.close p hp.ge (by linarith [J.s_pos])
    have h2 := J.lip_f q p
    have h3 := J.lip_g q p
    have h4 : f q - g q = (f p - g p) + ((f q - f p) - (g q - g p)) := by ring
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    have h5 := abs_sub (f q - f p) (g q - g p)
    nlinarith
  have hηl : ∀ q q', |η q - η q'| ≤ N * ‖q - q'‖ := fun q q' ↦ by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := η)
      (fun x _ ↦ (J.smooth.differentiable (by simp)) x) (fun x _ ↦ J.d1 x) (mem_univ q')
      (mem_univ q)
    simpa using this
  have key : ∀ q q', s ≤ b q → |η q * (f q - g q) - η q' * (f q' - g q')| ≤
      (2 * K₁ + N * (u + 2 * K₁ * D)) * ‖q - q'‖ := fun q q' hq ↦ by
    have h1 : η q * (f q - g q) - η q' * (f q' - g q') =
        (η q - η q') * (f q - g q) + η q' * ((f q - f q') - (g q - g q')) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (J.mem01 q').1]
    have h2 : |η q - η q'| * |f q - g q| ≤ N * ‖q - q'‖ * (u + 2 * K₁ * D) :=
      mul_le_mul (hηl q q') (hU q hq) (abs_nonneg _) (by positivity)
    have h3 : η q' * |(f q - f q') - (g q - g q')| ≤ 1 * (K₁ * ‖q - q'‖ + K₁ * ‖q - q'‖) :=
      mul_le_mul (J.mem01 q').2 ((abs_sub _ _).trans (add_le_add (J.lip_f q q') (J.lip_g q q')))
        (abs_nonneg _) zero_le_one
    linarith
  have h1 : |η x * (f x - g x) - η y * (f y - g y)| ≤
      (2 * K₁ + N * (u + 2 * K₁ * D)) * ‖x - y‖ := by
    rcases le_or_gt s (b x) with hx | hx
    · exact key x y hx
    · rcases le_or_gt s (b y) with hy | hy
      · rw [abs_sub_comm, norm_sub_rev]
        exact key y x hy
      · have hs := J.s_pos
        rw [J.zero x (by linarith), J.zero y (by linarith)]
        simp only [zero_mul, sub_self, abs_zero]
        positivity
  have h2 : bl η g f x - bl η g f y =
      (g x - g y) + (η x * (f x - g x) - η y * (f y - g y)) := by rw [bl, bl]; ring
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  have := J.lip_g x y
  linarith

/-- The second derivatives of the function obtained by joining. -/
theorem Join.hess (J : Join s N N₂ D K₁ u b η g f) {A A₁ : ℝ} (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁)
    (hf : Differentiable ℝ f) (hfA : ∀ q q', ‖fderiv ℝ f q - fderiv ℝ f q'‖ ≤ A₁ * ‖q - q'‖)
    {Ω : Set ℝ²} (hg : ∀ y ∈ Ω, b y ≤ 3 * s → DifferentiableAt ℝ g y)
    (hgA : ∀ q q', segment ℝ q q' ⊆ {y ∈ Ω | b y ≤ 3 * s} →
      ‖fderiv ℝ g q - fderiv ℝ g q'‖ ≤ A * ‖q - q'‖) :
    (∀ y ∈ Ω, DifferentiableAt ℝ (bl η g f) y) ∧ ∀ q q', segment ℝ q q' ⊆ Ω →
      ‖fderiv ℝ (bl η g f) q - fderiv ℝ (bl η g f) q'‖ ≤ (2 * A + A₁ + 4 * N * K₁ + u * N₂ +
        32 * (3 * K₁ + N * (u + 2 * K₁ * D)) / s) * ‖q - q'‖ := by
  have hs := J.s_pos
  have hK := J.K_nonneg
  have hu := J.u_nonneg
  have hD := J.D_nonneg
  have hN := J.N_nonneg
  have hN₂ := J.N₂_nonneg
  have hηd := J.smooth.differentiable (by simp)
  refine ⟨fun y hy ↦ ?_, fun q q' hqq ↦ ?_⟩
  · rcases le_or_gt (b y) (3 * s) with h | h
    · exact (hasFDerivAt_bl (hηd y) (hg y hy h) (hf y)).differentiableAt
    · exact (hf y).congr_of_eventuallyEq (J.ev_f (by linarith))
  have hnn := norm_nonneg (q - q')
  set K' := 3 * K₁ + N * (u + 2 * K₁ * D) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have p1 : 0 ≤ 32 * K' / s * ‖q - q'‖ := by positivity
  have p2 : 0 ≤ A * ‖q - q'‖ := by positivity
  have p3 : 0 ≤ A₁ * ‖q - q'‖ := by positivity
  have p4 : 0 ≤ N * K₁ * ‖q - q'‖ := by positivity
  have p5 : 0 ≤ u * N₂ * ‖q - q'‖ := by positivity
  have hnorm : ∀ (φ : ℝ² → ℝ) (B : ℝ), 0 ≤ B → (∀ x y, |φ x - φ y| ≤ B * ‖x - y‖) →
      ∀ y, ‖fderiv ℝ φ y‖ ≤ B := fun φ B hB hφ y ↦ by
    have h1 : LipschitzWith ⟨B, hB⟩ φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact hφ x y
    exact norm_fderiv_le_of_lipschitz ℝ h1
  rcases le_or_gt ‖q - q'‖ (s / 16) with hn | hn
  swap
  · have h1 := hnorm _ K' hK'0 J.lip
    have h2 : 2 * K' ≤ 32 * K' / s * ‖q - q'‖ := by
      calc 2 * K' = 32 * K' / s * (s / 16) := by field_simp; ring
        _ ≤ _ := by gcongr
    refine (norm_sub_le _ _).trans ?_
    linarith [h1 q, h1 q']
  have hb := abs_le.1 (J.b_lip q q')
  rcases le_or_gt (b q) (22 / 8 * s) with h1 | h1
  swap
  · rw [(J.ev_f (y := q) (by linarith)).fderiv_eq, (J.ev_f (y := q') (by linarith)).fderiv_eq]
    have := hfA q q'
    linarith
  have hseg : segment ℝ q q' ⊆ {y ∈ Ω | b y ≤ 3 * s} := fun z hz ↦ by
    refine ⟨hqq hz, ?_⟩
    have h2 : ‖z - q‖ ≤ ‖q' - q‖ := by
      have := (convex_closedBall q ‖q' - q‖).segment_subset
        (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl) hz
      exact mem_closedBall_iff_norm.1 this
    rw [norm_sub_rev q' q] at h2
    have := (abs_le.1 (J.b_lip z q)).2
    linarith
  have hgq := hgA q q' hseg
  by_cases h2 : b q < 17 / 8 * s ∧ b q' < 17 / 8 * s
  · rw [(J.ev_g h2.1).fderiv_eq, (J.ev_g h2.2).fderiv_eq]
    linarith
  have h3 : s ≤ b q ∧ s ≤ b q' := by
    rw [not_and_or, not_lt, not_lt] at h2
    rcases h2 with h2 | h2 <;> constructor <;> linarith
  have h4 := hseg (left_mem_segment ℝ q q')
  have h5 := hseg (right_mem_segment ℝ q q')
  rw [(hasFDerivAt_bl (hηd q) (hg q h4.1 h4.2) (hf q)).fderiv,
    (hasFDerivAt_bl (hηd q') (hg q' h5.1 h5.2) (hf q')).fderiv]
  have dg := hnorm g K₁ hK J.lip_g
  have df := hnorm f K₁ hK J.lip_f
  have c1 := J.close q h3.1 h4.2
  have hfq := hfA q q'
  have hηq := J.d2 q q'
  have hη1 : |η q - η q'| ≤ N * ‖q - q'‖ := by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := η)
      (fun x _ ↦ hηd x) (fun x _ ↦ J.d1 x) (mem_univ q') (mem_univ q)
    simpa using this
  have hU : |(f q - g q) - (f q' - g q')| ≤ 2 * K₁ * ‖q - q'‖ := by
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    linarith [J.lip_f q q', J.lip_g q q']
  have hdη := J.d1 q'
  have h01 := J.mem01 q
  set E := fderiv ℝ f q - fderiv ℝ g q with hE
  set E' := fderiv ℝ f q' - fderiv ℝ g q' with hE'
  have e1 : ‖E - E'‖ ≤ (A₁ + A) * ‖q - q'‖ := by
    rw [hE, hE', sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have e2 : ‖E'‖ ≤ 2 * K₁ := (norm_sub_le _ _).trans (by linarith [dg q', df q'])
  have split : fderiv ℝ g q + (η q • E + (f q - g q) • fderiv ℝ η q) -
      (fderiv ℝ g q' + (η q' • E' + (f q' - g q') • fderiv ℝ η q')) =
      (fderiv ℝ g q - fderiv ℝ g q') + (η q • (E - E') + ((η q - η q') • E' +
        ((f q - g q) • (fderiv ℝ η q - fderiv ℝ η q') +
          ((f q - g q) - (f q' - g q')) • fderiv ℝ η q'))) := by module
  rw [split]
  have n1 : ‖η q • (E - E')‖ ≤ 1 * ((A₁ + A) * ‖q - q'‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h01.1]
    exact mul_le_mul h01.2 e1 (norm_nonneg _) zero_le_one
  have n2 : ‖(η q - η q') • E'‖ ≤ N * ‖q - q'‖ * (2 * K₁) := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  have n3 : ‖(f q - g q) • (fderiv ℝ η q - fderiv ℝ η q')‖ ≤ u * (N₂ * ‖q - q'‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  have n4 : ‖((f q - g q) - (f q' - g q')) • fderiv ℝ η q'‖ ≤ 2 * K₁ * ‖q - q'‖ * N := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  refine (norm_add_le _ _).trans ((add_le_add hgq ((norm_add_le _ _).trans (add_le_add n1
    ((norm_add_le _ _).trans (add_le_add n2 ((norm_add_le _ _).trans (add_le_add n3 n4))))))).trans
    ?_)
  linarith

end

end Confinement
