/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Average
import Confinement.Isotropy.Cover

/-!
# Smoothing at a variable scale

The operator `smo l θ` in the proof of [CM], Lemma 5.2: on the ball `i` one mollifies at scale
`θ hh i`, and takes the average with the partition of unity `part l c ^ 2`. The operator is linear,
preserves affine functions on `{l > 0}`, and is an average over the disk of radius `θ l`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma fderiv_mul_aux {p q : ℝ² → ℝ} {x d : ℝ²} {M w : ℝ} (hp : DifferentiableAt ℝ p x)
    (hq : DifferentiableAt ℝ q x) (h1 : |fderiv ℝ p x d| ≤ M) (h2 : |q x| ≤ w) :
    |fderiv ℝ (fun y ↦ p y * q y) x d - p x * fderiv ℝ q x d| ≤ w * M := by
  rw [show (fun y ↦ p y * q y) = p * q from rfl, (hp.hasFDerivAt.mul hq.hasFDerivAt).fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [add_sub_cancel_left, abs_mul]
  exact mul_le_mul h2 h1 (abs_nonneg _) ((abs_nonneg _).trans h2)

/-- The mollified functions. -/
noncomputable def molC (θ : ℝ) (g : ℝ² → ℝ) (i : Idx) (y : ℝ²) : ℝ := conv g (kε (θ * hh i)) y

/-- Smoothing at the variable scale `θ l`. -/
noncomputable def smo (l : ℝ² → ℝ) (θ : ℝ) (g : ℝ² → ℝ) (y : ℝ²) : ℝ :=
  ∑ c : Col, part l c y ^ 2 * glueC l c (molC θ g) y

lemma glueC_apply {E E' : Type*} [Zero E] [Zero E'] (l : ℝ² → ℝ) (c : Col) (x : ℝ²)
    (φ : E → E') (h0 : φ 0 = 0) (g : Idx → ℝ² → E) :
    glueC l c (fun i y ↦ φ (g i y)) x = φ (glueC l c g x) := by
  unfold glueC
  split_ifs
  exacts [rfl, h0.symm]

section

variable {l : ℝ² → ℝ} (hl : ∀ x y, |l x - l y| ≤ ‖x - y‖) {θ : ℝ} (hθ : 0 < θ)

lemma part_zero {c : Col} {x : ℝ²} (h : ∀ i, col i = c → ¬ Near l i x) : part l c x = 0 := by
  rw [part, glueC_zero cut h, zero_div]

include hl hθ

/-- Two functions with the same mollifications close to `x` have the same average. -/
lemma smo_le {g : ℝ² → ℝ} (hg : LocallyIntegrable g) {x : ℝ²} (hx : 0 < l x) {b : ℝ}
    (h : ∀ᵐ y, y ∈ closedBall x (θ * l x) → g y ≤ b) : smo l θ g x ≤ b := by
  calc smo l θ g x ≤ ∑ c : Col, part l c x ^ 2 * b := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        by_cases hc : ∃ i, col i = c ∧ Near l i x
        · obtain ⟨i, rfl, hi⟩ := hc
          rw [glueC_eq hl _ hi]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h1 := hh_pos i
          have h2 := (hi.bounds hl).1
          refine conv_le (by positivity) hg (h.mono fun y hy hy' ↦ hy ?_)
          exact closedBall_subset_closedBall (by gcongr; linarith) hy'
        · push Not at hc
          rw [part_zero hc]
          simp
    _ = b := by rw [← Finset.sum_mul, sum_part_sq hl hx, one_mul]

lemma smo_add {g g' : ℝ² → ℝ} (hg : LocallyIntegrable g) (hg' : LocallyIntegrable g') (x : ℝ²) :
    smo l θ (fun y ↦ g y + g' y) x = smo l θ g x + smo l θ g' x := by
  simp only [smo]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mul_add]
  by_cases hc : ∃ i, col i = c ∧ Near l i x
  · obtain ⟨i, rfl, hi⟩ := hc
    have := hh_pos i
    rw [glueC_eq hl _ hi, glueC_eq hl _ hi, glueC_eq hl _ hi]
    simp only [molC]
    rw [conv_add (by positivity) hg hg']
  · push Not at hc
    rw [part_zero hc]
    simp

omit hl hθ in
lemma smo_const_mul (a : ℝ) (g : ℝ² → ℝ) (x : ℝ²) :
    smo l θ (fun y ↦ a * g y) x = a * smo l θ g x := by
  simp only [smo]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : molC θ (fun y ↦ a * g y) = fun i y ↦ a * molC θ g i y := by
    ext i y
    exact conv_const_mul a g y
  rw [h1, glueC_apply l c x (fun t ↦ a * t) (mul_zero a) (molC θ g)]
  ring

lemma le_smo {g : ℝ² → ℝ} (hg : LocallyIntegrable g) {x : ℝ²} (hx : 0 < l x) {b : ℝ}
    (h : ∀ᵐ y, y ∈ closedBall x (θ * l x) → b ≤ g y) : b ≤ smo l θ g x := by
  have h1 := smo_le hl hθ (locInt_mul (-1) hg) hx (b := -b)
    (h.mono fun y hy hy' ↦ by linarith [hy hy'])
  rw [smo_const_mul] at h1
  linarith

lemma abs_smo_le {g : ℝ² → ℝ} (hg : LocallyIntegrable g) {x : ℝ²} (hx : 0 < l x) {b : ℝ}
    (h : ∀ᵐ y, y ∈ closedBall x (θ * l x) → |g y| ≤ b) : |smo l θ g x| ≤ b :=
  abs_le.2 ⟨le_smo hl hθ hg hx (h.mono fun _ hy hy' ↦ (abs_le.1 (hy hy')).1),
    smo_le hl hθ hg hx (h.mono fun _ hy hy' ↦ (abs_le.1 (hy hy')).2)⟩

lemma smo_affine (a : ℝ² →L[ℝ] ℝ) (b : ℝ) {x : ℝ²} (hx : 0 < l x) :
    smo l θ (fun y ↦ a y + b) x = a x + b := by
  calc smo l θ (fun y ↦ a y + b) x = ∑ c : Col, part l c x ^ 2 * (a x + b) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : ∃ i, col i = c ∧ Near l i x
        · obtain ⟨i, rfl, hi⟩ := hc
          have := hh_pos i
          rw [glueC_eq hl _ hi, molC, conv_affine (by positivity)]
        · push Not at hc
          rw [part_zero hc]
          simp
    _ = a x + b := by rw [← Finset.sum_mul, sum_part_sq hl hx, one_mul]

end

section

variable {I : Type*} {x : I → ℝ²} {l : I → ℝ² → ℝ} (hl : ∀ a x y, |l a x - l a y| ≤ ‖x - y‖)
  (hx : ∀ a, 0 < l a (x a)) {θ : ℝ} (hθ : 0 < θ)

include hl hx hθ

/-- All derivatives of the smoothed function are bounded in terms of the supremum. -/
theorem sym_smo {w : I → ℝ} {g : I → ℝ² → ℝ} (hg : ∀ a, LocallyIntegrable (g a))
    (hw : ∀ a, ∀ y ∈ closedBall (x a) (θ * l a (x a)), |g a y| ≤ w a) :
    Sym x (fun a ↦ l a (x a)) w fun a ↦ smo (l a) θ (g a) := by
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ (abs_nonneg _).trans (hw a (x a)
    (mem_closedBall_self (mul_pos hθ (hx a)).le))
  have hinv := sym_inv hl hx
  have hinv2 := hinv.mul hx (fun _ ↦ zero_le_one) hinv
  simp only [mul_one] at hinv2
  have key : ∀ c : Col, Sym x (fun a ↦ l a (x a)) w fun a y ↦
      part (l a) c y ^ 2 * glueC (l a) c (molC θ (g a)) y := by
    intro c
    -- on a ball
    have h1 : Sym (fun p : {p : I × Idx // Near (l p.1) p.2 (x p.1)} ↦ x p.1.1)
        (fun p ↦ θ * hh p.1.2) (fun p ↦ w p.1.1) fun p ↦ molC θ (g p.1.1) p.1.2 := by
      refine ⟨fun p ↦ ?_, fun n ↦ ?_⟩
      · have := hh_pos p.1.2
        exact (contDiff_conv (hg p.1.1) (kε_smooth _) (kε_compact (by positivity))).contDiffAt
      · obtain ⟨C, hC, h⟩ := exists_moll_bound ker_smooth ker_tsupport n
        refine ⟨C, hC, fun p ↦ ?_⟩
        have h1 := hh_pos p.1.2
        have h2 := (p.2.bounds (hl p.1.1)).1
        refine h _ _ _ _ (by positivity) (hg p.1.1) fun y hy ↦ hw p.1.1 y ?_
        exact closedBall_subset_closedBall (by gcongr; linarith) hy
    have h46 : ∀ p : {p : I × Idx // Near (l p.1) p.2 (x p.1)},
        l p.1.1 (x p.1.1) ≤ 46 / θ * (θ * hh p.1.2) := fun p ↦ by
      rw [← mul_assoc, div_mul_cancel₀ _ hθ.ne']
      exact (p.2.bounds (hl p.1.1)).2
    have hpos : ∀ p : {p : I × Idx // Near (l p.1) p.2 (x p.1)}, 0 < θ * hh p.1.2 :=
      fun p ↦ mul_pos hθ (hh_pos _)
    have hx1 : ∀ p : {p : I × Idx // Near (l p.1) p.2 (x p.1)}, 0 < l p.1.1 (x p.1.1) :=
      fun p ↦ hx p.1.1
    have hw1 : ∀ p : {p : I × Idx // Near (l p.1) p.2 (x p.1)}, 0 ≤ w p.1.1 := fun p ↦ hw0 p.1.1
    have h2 := h1.scale hx1 hw1 (K := 46 / θ) (by positivity) h46 hpos
    have h4 := sym_cut (fun p : {p : I × Idx // Near (l p.1) p.2 (x p.1)} ↦ x p.1.1)
      (fun p ↦ p.1.2) (fun p ↦ hx p.1.1) fun p ↦ (p.2.bounds (hl p.1.1)).2
    have h5 := h4.mul hx1 (fun _ ↦ zero_le_one) (h4.mul hx1 (fun _ ↦ zero_le_one) h2)
    simp only [one_mul] at h5
    have h7 := Sym.glueC hl hx hw0 c
      (g := fun a i y ↦ cut i y * (cut i y * molC θ (g a) i y))
      (fun a i y h ↦ by rw [cut_zero h, zero_mul]) h5
    have h8 := h7.mul hx hw0 hinv2
    simp only [mul_one] at h8
    refine h8.congr fun a ↦ .of_forall fun y ↦ ?_
    simp only [part, div_eq_mul_inv]
    unfold glueC
    split_ifs
    · ring
    · ring
  have h := Sym.sum (x := x) (l := fun a ↦ l a (x a)) (w := w) Finset.univ hx hw0 fun c _ ↦ key c
  exact h.congr fun a ↦ .of_forall fun y ↦ rfl

omit hθ in
/-- The derivative of the smoothed function is the average of the derivative, up to an error. The
constant does not depend on `θ`. -/
theorem exists_fderiv_smo : ∃ C, 0 ≤ C ∧ ∀ (a : I) (θ : ℝ) (g : ℝ² → ℝ) (K : ℝ≥0) (w : ℝ) (d : ℝ²),
    0 < θ → LipschitzWith K g → (∀ y ∈ closedBall (x a) (θ * l a (x a)), |g y| ≤ w) →
    |fderiv ℝ (smo (l a) θ g) (x a) d - smo (l a) θ (fun y ↦ fderiv ℝ g y d) (x a)| ≤
      C * w * ‖d‖ / l a (x a) := by
  have h1 : ∀ c : Col, Sym x (fun a ↦ l a (x a)) (fun _ ↦ 1) fun a y ↦ part (l a) c y ^ 2 :=
    fun c ↦ by
      have := (sym_part hl hx c).mul hx (fun _ ↦ zero_le_one) (sym_part hl hx c)
      simp only [mul_one] at this
      exact this.congr fun a ↦ .of_forall fun y ↦ sq _
  choose C hC hb using fun c ↦ (h1 c).le_one
  refine ⟨∑ c, C c, Finset.sum_nonneg fun c _ ↦ hC c, fun a θ g K w d hθ hg hw ↦ ?_⟩
  have hx' := hx a
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hw (x a) (mem_closedBall_self (mul_pos hθ hx').le))
  have key : ∀ c : Col, HasFDerivAt (fun y ↦ part (l a) c y ^ 2 * glueC (l a) c (molC θ g) y)
      (fderiv ℝ (fun y ↦ part (l a) c y ^ 2 * glueC (l a) c (molC θ g) y) (x a)) (x a) ∧
      |fderiv ℝ (fun y ↦ part (l a) c y ^ 2 * glueC (l a) c (molC θ g) y) (x a) d -
        part (l a) c (x a) ^ 2 * glueC (l a) c (molC θ fun y ↦ fderiv ℝ g y d) (x a)| ≤
      C c * w * ‖d‖ / l a (x a) := by
    intro c
    have hp : DifferentiableAt ℝ (fun y ↦ part (l a) c y ^ 2) (x a) :=
      ((h1 c).smooth a).differentiableAt (by simp)
    rcases glueC_eventually (E := ℝ) (hl a) (c := c) hx' with ⟨i, rfl, hi, h⟩ | ⟨h0, h⟩
    · have hi0 := hh_pos i
      have hε : 0 < θ * hh i := mul_pos hθ hi0
      have hm : DifferentiableAt ℝ (molC θ g i) (x a) :=
        (contDiff_conv (locInt_of_lip hg) (kε_smooth _) (kε_compact hε)).differentiable
          (by simp) _
      have he : (fun y ↦ part (l a) (col i) y ^ 2 * glueC (l a) (col i) (molC θ g) y) =ᶠ[𝓝 (x a)]
          fun y ↦ part (l a) (col i) y ^ 2 * molC θ g i y :=
        h.mono fun y hy ↦ congrArg _ (glueC_eq (hl a) (molC θ g) hy)
      have h2 : fderiv ℝ (molC θ g i) (x a) d = molC θ (fun y ↦ fderiv ℝ g y d) i (x a) :=
        fderiv_conv_lip hg hε (x a) d
      have h3 : |molC θ g i (x a)| ≤ w := by
        refine abs_conv_le hε (locInt_of_lip hg) (.of_forall fun y hy ↦ hw y ?_)
        have := (hi.bounds (hl a)).1
        exact closedBall_subset_closedBall
          (mul_le_mul_of_nonneg_left (by linarith) hθ.le) hy
      have h4 : |fderiv ℝ (fun y ↦ part (l a) (col i) y ^ 2) (x a) d| ≤
          C (col i) * 1 / l a (x a) * ‖d‖ :=
        (ContinuousLinearMap.le_opNorm _ d).trans
          (mul_le_mul_of_nonneg_right (hb _ a) (norm_nonneg d))
      have h5 := fderiv_mul_aux hp hm h4 h3
      rw [h2, ← glueC_eq (hl a) (molC θ fun y ↦ fderiv ℝ g y d) hi, ← he.fderiv_eq] at h5
      refine ⟨((hp.mul hm).congr_of_eventuallyEq he).hasFDerivAt, h5.trans (le_of_eq ?_)⟩
      ring
    · have he : (fun y ↦ part (l a) c y ^ 2 * glueC (l a) c (molC θ g) y) =ᶠ[𝓝 (x a)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [h (fun i y ↦ cut i y) fun i y hy ↦ cut_zero hy] with y hy
        have : part (l a) c y = 0 := by rw [part]; exact div_eq_zero_iff.2 (.inl hy)
        simp [this]
      have hd := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (x a)).congr_of_eventuallyEq he
      refine ⟨hd.differentiableAt.hasFDerivAt, ?_⟩
      rw [hd.fderiv, part_zero h0]
      have := hC c
      simp only [zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        sub_zero, abs_zero]
      positivity
  have hs : HasFDerivAt (smo (l a) θ g) (∑ c : Col, fderiv ℝ
      (fun y ↦ part (l a) c y ^ 2 * glueC (l a) c (molC θ g) y) (x a)) (x a) :=
    HasFDerivAt.fun_sum fun c _ ↦ (key c).1
  rw [hs.fderiv, sum_apply, smo, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ ↦ (key c).2).trans
    (le_of_eq ?_))
  simp only [Finset.sum_mul, Finset.sum_div]

end

end Confinement
