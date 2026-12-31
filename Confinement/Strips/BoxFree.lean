/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.BoxPair
import Confinement.Strips.Mode

/-!
# The pair given at the free sides of the boxes

[CM], Section 6.1, assumption (H3): the bounds for the constant mode, applied to the old crease, in
the coordinates of a box.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Bx

variable {p : Par} {q : ℝ²} {s : ℝ}

lemma hasFDerivAt_gC (hs : s = 1 ∨ s = -1) (hq : q ∈ U) :
    HasFDerivAt (gC s p) ((s * q 1) • co 1 + fderiv ℝ (p.P s) q) q :=
  (hasFDerivAt_ref s q).add (p.dP s hs q hq).1.hasFDerivAt

lemma dC_eq (hs : s = 1 ∨ s = -1) (hq : q ∈ U)
    (j : Fin 2) : fderiv ℝ (gC s p) q (e j) = dC s j p q := by
  rw [(hasFDerivAt_gC hs hq).fderiv, dC]
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp

/-- The gradient of the given scalar. -/
noncomputable def dF (s : ℝ) (j : Fin 2) (p : Par) (q : ℝ²) : ℝ :=
  dC s j p q + if j = 0 then s * (bb (q 0) / 2) else 0

lemma hasFDerivAt_gF (hs : s = 1 ∨ s = -1) (hq : q ∈ U) :
    HasFDerivAt (gF s p) (fderiv ℝ (gC s p) q + (s * (bb (q 0) / 2)) • co 0) q := by
  have h1 := (((bf_deriv _).comp_hasFDerivAt q (hasFDerivAt_co 0 q)).mul_const (1 / 2)).const_mul s
  refine (((hasFDerivAt_gC (p := p) hs hq).differentiableAt.hasFDerivAt.add h1).congr_fderiv
      ?_).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · ext v
    simp
    ring
  · change gC s p y + s * (bf (y 0) / 2) = gC s p y + s * (bf (y 0) * (1 / 2))
    ring

lemma fderiv_gF (hs : s = 1 ∨ s = -1) (hq : q ∈ U) :
    fderiv ℝ (gF s p) q = dF s 0 p q • co 0 + dF s 1 p q • co 1 := by
  rw [(hasFDerivAt_gF hs hq).fderiv]
  ext v
  have := clm_co (fderiv ℝ (gC s p) q) v
  rw [dC_eq hs hq, dC_eq hs hq] at this
  change fderiv ℝ (gC s p) q v + s * (bb (q 0) / 2) * v 0 = dF s 0 p q * v 0 + dF s 1 p q * v 1
  rw [this]
  simp [dF]
  ring

/-! ### Uniform bounds -/

lemma uc_bb : UC fun _ q ↦ bb (q 0) := by
  have hl : ∀ x y : ℝ, |bb x - bb y| ≤ 8 * |x - y| := fun x y ↦ by
    have h : ∀ c, |pp (x + c) - pp (y + c)| ≤ |x - y| := fun c ↦ by
      have := abs_max_sub_max_le_abs (x + c) (y + c) 0
      rwa [add_sub_add_right_eq_sub] at this
    have h1 := abs_le.1 (h 1)
    have h2 := abs_le.1 (h (1 / 2))
    have h3 := abs_le.1 (h (-(1 / 2)))
    have h4 := abs_le.1 (h (-1))
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h3 h4
    rw [bb, bb, abs_le]
    constructor <;> linarith [abs_nonneg (x - y)]
  refine UC.of (K := |bb 0| + 16) ⟨fun q hq ↦ ?_, fun q _ q' _ ↦ ?_⟩
  · have h1 := hl (q 0) 0
    rw [sub_zero] at h1
    linarith [abs_sub_abs_le_abs_sub (bb (q 0)) (bb 0), hq.1]
  · refine (hl _ _).trans ?_
    have h1 : |q 0 - q' 0| ≤ ‖q - q'‖ := abs_coord_le (q - q') 0
    nlinarith [mul_nonneg (abs_nonneg (bb 0)) (norm_nonneg (q - q')), norm_nonneg (q - q')]

lemma uc_dF (hs : s = 1 ∨ s = -1) (j : Fin 2) : UC (dF s j) :=
  (uc_dC hs j).add (uc_ite ((UC.const s).mul (uc_bb.div 2)) j)

/-- The given vector field. -/
noncomputable def VF (s : ℝ) (p : Par) (q : ℝ²) : ℝ² := !₂[vF s 0 p q, vF s 1 p q]

lemma comps_VF (p : Par) : comps (VF s p) = fun j ↦ vF s j p := by
  funext j q
  fin_cases j <;> rfl

/-- **The defect of the given pair**, from the formula for the constant mode. -/
lemma qs_F (hs : s = 1 ∨ s = -1) (hq : q ∈ U) (d : ℝ²) :
    qs (gF s p) (fun j ↦ vF s j p) q d = qs (gC s p) (fun j ↦ vC s j p) q d +
      bf (q 0) * (d 0 ^ 2 / 2 + d 1 ^ 2 + s * fderiv ℝ (fderiv ℝ (p.P s)) q d d) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hU : ∀ᶠ z in 𝓝 q, z ∈ U := isOpen_U.mem_nhds hq
  have hT : ∀ j, HasFDerivAt (fun y ↦ fderiv ℝ (gC s p) y (e j)) ((if j = 0 then 0 else s • co 1) +
      (ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ (p.P s)) q)) q := fun j ↦ by
    have h1 : HasFDerivAt (fun q ↦ fderiv ℝ (p.P s) q (e j))
        ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ (p.P s)) q)) q :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp q (p.dP s hs q hq).2.hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ² ↦ if j = 0 then 0 else s * q 1)
        (if j = 0 then 0 else s • co 1 : ℝ² →L[ℝ] ℝ) q := by
      split_ifs
      · exact hasFDerivAt_const _ _
      · exact (hasFDerivAt_co 1 q).const_mul s
    exact (h2.add h1).congr_of_eventuallyEq (hU.mono fun y hy ↦ dC_eq hs hy j)
  have hZ : ∀ j, DifferentiableAt ℝ (vC s j p) q := fun j ↦ by
    have h : DifferentiableAt ℝ (fun q : ℝ² ↦ if j = 0 then 0 else q 1 ^ 3 / 3) q := by
      by_cases hj : j = 0
      · simp only [hj, ite_true]
        exact differentiableAt_const _
      · simp only [hj, ite_false]
        exact (hasFDerivAt_ref' q).differentiableAt
    exact h.add (p.dQ s hs j q hq)
  have key := Mode.defect (x₀ := 0) (w := 1) (l := 1) (σ := s) one_ne_zero hs2
      (hasFDerivAt_gC (p := p) hs hq).differentiableAt hT hZ d
  have hξ : ∀ y : ℝ², Mode.ξ 0 1 y = y 0 := fun y ↦ by simp [Mode.ξ]
  have eG : gF s p = fun y ↦ gC s p y + Mode.L 0 1 1 s y := funext fun y ↦ by
    rw [gF, Mode.L, hξ]
    ring
  have eV : ∀ j, vF s j p =ᶠ[𝓝 q]
      fun y ↦ vC s j p y + 2 * Mode.L 0 1 1 s y * fderiv ℝ (gC s p) y (e j) + Mode.W 0 1 1 j y :=
    fun j ↦ hU.mono fun y hy ↦ by
      dsimp only
      rw [dC_eq hs hy, vF, Mode.L, Mode.W, hξ, Box.Rm]
      split_ifs <;> ring
  rw [hξ] at key
  have e1 : qs (gF s p) (fun j ↦ vF s j p) q d = qs (fun y ↦ gC s p y + Mode.L 0 1 1 s y) (fun j y ↦
      vC s j p y + 2 * Mode.L 0 1 1 s y * fderiv ℝ (gC s p) y (e j) + Mode.W 0 1 1 j y) q d := by
    rw [qs, qs, (eV 0).fderiv_eq, (eV 1).fderiv_eq, eG]
  rw [e1, key]
  have h3 := clm_co (fderiv ℝ (fderiv ℝ (p.P s)) q d) d
  rw [h3]
  simp
  linear_combination (bf (q 0) * d 1 ^ 2) * hs2

/-- **(H3)**: the given pair has uniform bounds, and its defect is comparable to the square of the
distance to the seams. -/
theorem free : ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Par, ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ q ∈ U, |q 0| < 1 →
    Germ (1 / 16) 1 K K (1 - |q 0|) (gF s p) (VF s p) q := by
  have main : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ K : ℝ, 1 ≤ K ∧ ∀ p : Par, ∀ q ∈ U, |q 0| < 1 →
      Germ (1 / 16) 1 K K (1 - |q 0|) (gF s p) (VF s p) q := fun s hs ↦ by
    obtain ⟨A₀, hA₀, a0⟩ := uc_dF hs 0
    obtain ⟨A₁, hA₁, a1⟩ := uc_dF hs 1
    obtain ⟨B₀, hB₀, b0⟩ := uc_vF hs 0
    obtain ⟨B₁, hB₁, b1⟩ := uc_vF hs 1
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    refine ⟨A₀ + A₁ + B₀ + B₁, by linarith, fun p q hq hq1 ↦ ?_⟩
    have hU : ∀ᶠ z in 𝓝 q, z ∈ U := isOpen_U.mem_nhds hq
    refine ⟨⟨hU.mono fun z hz ↦ (hasFDerivAt_gF hs hz).differentiableAt, ?_, ?_⟩, ?_, fun _ d ↦ ?_⟩
    · rw [fderiv_gF hs hq]
      refine (norm_two_le _ _).trans ?_
      linarith [(a0 p).1.1 q hq, (a1 p).1.1 q hq]
    · filter_upwards [hU] with z hz
      rw [fderiv_gF hs hq, fderiv_gF hs hz]
      have e : (dF s 0 p z • co 0 + dF s 1 p z • co 1) - (dF s 0 p q • co 0 + dF s 1 p q • co 1) =
          ((dF s 0 p z - dF s 0 p q) • co 0 + (dF s 1 p z - dF s 1 p q) • co 1 : ℝ² →L[ℝ] ℝ) := by
        module
      rw [e]
      refine (norm_two_le _ _).trans ?_
      have m4 : 0 ≤ (B₀ + B₁) * ‖z - q‖ := by positivity
      linarith [(a0 p).1.2 z hz q hq, (a1 p).1.2 z hz q hq]
    · filter_upwards [hU] with z hz
      refine (vec_norm_le _).trans ?_
      have m4 : 0 ≤ (A₀ + A₁) * ‖z - q‖ := by positivity
      change |vF s 0 p z - vF s 0 p q| + |vF s 1 p z - vF s 1 p q| ≤ _
      linarith [(b0 p).1.2 z hz q hq, (b1 p).1.2 z hz q hq]
    · rw [comps_VF, qs_F hs hq]
      obtain ⟨f1, f2⟩ := bf_dist hq1.le
      have hδ := p.hδ
      have hδ1 := p.hδ1
      have hn : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := normSq d
      have n0 : 0 ≤ ‖d‖ ^ 2 := by positivity
      have hf := bf_nonneg (q 0)
      have hP : |s * fderiv ℝ (fderiv ℝ (p.P s)) q d d| ≤ 1 / 100 * ‖d‖ ^ 2 := by
        rw [abs_mul, hs1, one_mul]
        have h1 := (fderiv ℝ (fderiv ℝ (p.P s)) q).le_opNorm₂ d d
        rw [Real.norm_eq_abs] at h1
        have h2 : ‖fderiv ℝ (fderiv ℝ (p.P s)) q‖ * ‖d‖ ^ 2 ≤ 1 / 100 * ‖d‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ((p.bP s hs q hq).2.2.trans hδ1) n0
        linarith
      have hP' := abs_le.1 hP
      set N := d 0 ^ 2 / 2 + d 1 ^ 2 + s * fderiv ℝ (fderiv ℝ (p.P s)) q d d with hN
      have s0 := sq_nonneg (d 0)
      have s1 := sq_nonneg (d 1)
      have N1 : 49 / 100 * ‖d‖ ^ 2 ≤ N := by linarith
      have N2 : N ≤ 101 / 100 * ‖d‖ ^ 2 := by linarith
      have M1 : (1 - |q 0|) ^ 2 / 4 * (49 / 100 * ‖d‖ ^ 2) ≤ bf (q 0) * N :=
        mul_le_mul f1 N1 (by positivity) hf
      have M2 : bf (q 0) * N ≤ (1 - |q 0|) ^ 2 / 2 * (101 / 100 * ‖d‖ ^ 2) :=
        mul_le_mul f2 N2 (by linarith) (by positivity)
      have pos : 0 ≤ (1 - |q 0|) ^ 2 * ‖d‖ ^ 2 := by positivity
      obtain ⟨g1, g2⟩ := p.df s hs q hq d
      change |qs (gC s p) (fun j ↦ vC s j p) q d| ≤ _ at g1
      change _ → qs (gC s p) (fun j ↦ vC s j p) q d = 0 at g2
      rcases le_or_gt |q 0| (1 / 4) with hc | hc
      · have h9 : (9 / 16 : ℝ) ≤ (1 - |q 0|) ^ 2 := by nlinarith
        have h10 := mul_le_mul_of_nonneg_right h9 n0
        have h11 := mul_le_mul_of_nonneg_right hδ1 n0
        have g1' := abs_le.1 g1
        constructor <;> linarith
      · rw [g2 hc]
        constructor <;> linarith
  obtain ⟨K₁, h1, H1⟩ := main 1 (.inl rfl)
  obtain ⟨K₂, h2, H2⟩ := main (-1) (.inr rfl)
  refine ⟨K₁ + K₂, by linarith, ?_⟩
  rintro p s (rfl | rfl) q hq hq1
  · exact (H1 p q hq hq1).mono (by linarith) (by linarith) le_rfl le_rfl
  · exact (H2 p q hq hq1).mono (by linarith) (by linarith) le_rfl le_rfl

end Bx

end Confinement
