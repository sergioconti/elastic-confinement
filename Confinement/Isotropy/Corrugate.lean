/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Osc
import Confinement.Isotropy.Smooth

/-!
# One corrugation

One pass in the proof of [CM], Lemma 5.3. The frequency is chosen so large that all errors are at
most `ε`. The bounds for the change of the gradients do not depend on `ε`.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {c₁ C₁ : ℝ} {G : Dat c₁ C₁ → ℝ² → ℝ} {Z : Dat c₁ C₁ → Fin 2 → ℝ² → ℝ}

lemma Tame.smooth_G (h : Tame G Z) (a : Pnt c₁ C₁) : ContDiffAt ℝ ∞ (G a.1.1) a.x := by
  obtain ⟨p, r, E, s, -, hG, -⟩ := h
  have h1 : ContDiffAt ℝ ∞ (fun y ↦ p a y + r a) a.x := by fun_prop
  refine ((hG.smooth a).add h1).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  change G a.1.1 y = gF (p a) (r a) (G a.1.1) y + (p a y + r a)
  rw [gF]
  ring

lemma Tame.smooth_Z (h : Tame G Z) (a : Pnt c₁ C₁) (j : Fin 2) :
    ContDiffAt ℝ ∞ (Z a.1.1 j) a.x := by
  have h0 := h.smooth_G a
  obtain ⟨p, r, E, s, -, -, hZ⟩ := h
  have h1 : ContDiffAt ℝ ∞ (fun y ↦ 2 * p a (e j) * G a.1.1 y -
      ((p a (e j) • p a - E a j) y + -s a j)) a.x :=
    (contDiffAt_const.mul h0).sub (by fun_prop)
  refine (((hZ j).smooth a).add h1).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  simp only [gV]
  ring

lemma eventually_diff {f : ℝ² → ℝ} {x : ℝ²} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  obtain ⟨s, hs, hx, hf⟩ := ContDiffAt.exists_open h 1
  filter_upwards [hs.mem_nhds hx] with y hy
  exact (hf.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)

/-- The derivatives of the scalar in the gauge. -/
lemma Tame.sym_grad {p : Pnt c₁ C₁ → ℝ² →L[ℝ] ℝ} {r : Pnt c₁ C₁ → ℝ}
    (hs : ∀ a : Pnt c₁ C₁, ContDiffAt ℝ ∞ (G a.1.1) a.x)
    (hG : Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b * a.l) fun a ↦ gF (p a) (r a) (G a.1.1))
    (j : Fin 2) : Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b)
      fun a y ↦ fderiv ℝ (G a.1.1) y (e j) - p a (e j) := by
  refine ((hG.fderiv_apply (e j)).mono Pnt.l_pos zero_le_one fun a ↦ ?_).congr fun a ↦ ?_
  · rw [one_mul, mul_div_cancel_right₀ _ a.l_pos.ne']
  · filter_upwards [eventually_diff (hs a)] with y hy
    rw [fderiv_gF hy]
    rfl

lemma Tame.exists_hess (h : Tame G Z) : ∃ C, 0 ≤ C ∧ ∀ (a : Pnt c₁ C₁) (j : Fin 2),
    ∃ g : ℝ² →L[ℝ] ℝ, HasFDerivAt (fun y ↦ fderiv ℝ (G a.1.1) y (e j)) g a.x ∧
      ‖g‖ ≤ C * a.b / a.l := by
  have hs := h.smooth_G
  obtain ⟨p, r, E, s, -, hG, -⟩ := h
  choose C hC hb using fun j ↦ (Tame.sym_grad hs hG j).le_one
  refine ⟨C 0 + C 1, add_nonneg (hC 0) (hC 1), fun a j ↦
    ⟨fderiv ℝ (fun y ↦ fderiv ℝ (G a.1.1) y (e j)) a.x, ?_, ?_⟩⟩
  · have h1 : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (G a.1.1) y (e j)) a.x :=
      ((hs a).fderiv_right (by simp)).clm_apply contDiffAt_const
    exact (h1.differentiableAt (by simp)).hasFDerivAt
  · have h1 := hb j a
    rw [fderiv_sub_const] at h1
    refine h1.trans ?_
    have := a.b_pos
    have := a.l_pos
    have h2 : C j ≤ C 0 + C 1 := by
      fin_cases j
      exacts [le_add_of_nonneg_right (hC 1), le_add_of_nonneg_left (hC 0)]
    gcongr

set_option maxHeartbeats 800000 in
-- a long list of elementary estimates
/-- The estimates at one point. Here `η l` is the size of the oscillating function. -/
lemma corrugate_aux {G a σ σ' : ℝ² → ℝ} {Z : Fin 2 → ℝ² → ℝ} {v y : ℝ²} {S co : ℝ}
    {a' : ℝ² →L[ℝ] ℝ} {g : Fin 2 → ℝ² →L[ℝ] ℝ} (hG : DifferentiableAt ℝ G y)
    (hg : ∀ j, HasFDerivAt (fun y ↦ fderiv ℝ G y (e j)) (g j) y)
    (hZ : ∀ j, DifferentiableAt ℝ (Z j) y) (ha : HasFDerivAt a a' y)
    (hσ : HasFDerivAt σ (co • dotL v) y) (hσ' : HasFDerivAt σ' ((2 * co ^ 2 - 1) • dotL v) y)
    (hS : σ y = S) (hS' : σ' y = S * co) (hco : |co| ≤ 1)
    {b l η P Q R : ℝ} (hb : 0 < b) (hl : 0 < l) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 ≤ R) (hSl : |S| ≤ η * l) (haP : |a y| ≤ P * b) (haQ : ‖a'‖ ≤ Q * b / l)
    (hgR : ∀ j, ‖g j‖ ≤ R * b / l) :
    (∀ d, |qs (cG G a σ) (cZ G Z v a σ σ') y d - (qs G Z y d - (a y * dot v d) ^ 2)| ≤
      η * (6 * P * R + 2 * P * ‖v‖ * Q + 2 * Q ^ 2) * b ^ 2 * ‖d‖ ^ 2) ∧
    |cG G a σ y - G y| ≤ η * (2 * P) * (b * l) ∧
    ‖fderiv ℝ (cG G a σ) y - fderiv ℝ G y‖ ≤ 2 * |a y| * ‖v‖ + η * (2 * Q) * b ∧
    ∀ j, |cZ G Z v a σ σ' j y - Z j y| ≤
        η * (3 * P + ‖v‖ * P ^ 2) * (b * (b + ‖fderiv ℝ G y‖) * l) ∧
      ‖fderiv ℝ (cZ G Z v a σ σ' j) y - fderiv ℝ (Z j) y‖ ≤
        (4 * |a y| * ‖v‖ + η * (3 * Q) * b) * ‖fderiv ℝ G y‖ + |a y| ^ 2 * ‖v‖ ^ 2 +
          η * (3 * P * R + 2 * ‖v‖ * P * Q) * b ^ 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h20 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have h21 : √2 ≤ 3 / 2 := by nlinarith
  have hco2 : |2 * co ^ 2 - 1| ≤ 1 := by
    have h3 := (sq_le_one_iff_abs_le_one co).2 hco
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg co]
  have hSl0 : 0 ≤ η * l := by positivity
  have hv := norm_nonneg v
  have hD := norm_nonneg (fderiv ℝ G y)
  have hej : ∀ j, |fderiv ℝ G y (e j)| ≤ ‖fderiv ℝ G y‖ := fun j ↦ by
    have := (fderiv ℝ G y).le_opNorm (e j)
    simpa [e] using this
  have hvj : ∀ j, |v j| ≤ ‖v‖ := fun j ↦ by simpa using PiLp.norm_apply_le v j
  have hSa' : ∀ d, |S * a' d| ≤ η * Q * b * ‖d‖ := fun d ↦ by
    have h3 : |a' d| ≤ Q * b / l * ‖d‖ := (a'.le_opNorm d).trans (by gcongr)
    rw [abs_mul]
    calc _ ≤ η * l * (Q * b / l * ‖d‖) := by gcongr
      _ = _ := by field_simp
  have hSg : ∀ j d, |S * g j d| ≤ η * R * b * ‖d‖ := fun j d ↦ by
    have h3 : |g j d| ≤ R * b / l * ‖d‖ := ((g j).le_opNorm d).trans (by gcongr; exact hgR j)
    rw [abs_mul]
    calc _ ≤ η * l * (R * b / l * ‖d‖) := by gcongr
      _ = _ := by field_simp
  have haS : |a y * S| ≤ P * b * (η * l) := by rw [abs_mul]; gcongr
  have hvd := abs_dot_le v
  have hdj : ∀ (d : ℝ²) j, |d j| ≤ ‖d‖ := fun d j ↦ by simpa using PiLp.norm_apply_le d j
  have hX : ∀ d, |a y * (co * dot v d) + S * a' d| ≤ (|a y| * ‖v‖ + η * Q * b) * ‖d‖ := fun d ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ (hSa' d)
    rw [abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |co| * |dot v d| ≤ 1 * (‖v‖ * ‖d‖) := by gcongr; exact hvd d
      _ = _ := one_mul _
  refine ⟨fun d ↦ ?_, ?_, ?_, fun j ↦ ⟨?_, ?_⟩⟩
  · rw [qs_corrugate hG hg hZ ha hσ hσ' hS hS']
    have e1 : |2 * √2 * a y * (S * g 0 d * d 0 + S * g 1 d * d 1)| ≤
        6 * P * R * η * b ^ 2 * ‖d‖ ^ 2 := by
      have h3 : |S * g 0 d * d 0 + S * g 1 d * d 1| ≤ 2 * (η * R * b * ‖d‖ * ‖d‖) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (S * g 0 d), abs_mul (S * g 1 d), two_mul]
        gcongr
        exacts [hSg 0 d, hdj d 0, hSg 1 d, hdj d 1]
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √2)]
      calc _ ≤ 2 * (3 / 2) * (P * b) * (2 * (η * R * b * ‖d‖ * ‖d‖)) := by gcongr
        _ = _ := by ring
    have e2 : |2 * a y * co * dot v d * (S * a' d)| ≤ 2 * P * ‖v‖ * Q * η * b ^ 2 * ‖d‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
      calc _ ≤ 2 * (P * b) * 1 * (‖v‖ * ‖d‖) * (η * Q * b * ‖d‖) := by
            gcongr
            exacts [hvd d, hSa' d]
        _ = _ := by ring
    have e3 : (S * a' d) ^ 2 ≤ Q ^ 2 * η * b ^ 2 * ‖d‖ ^ 2 := by
      have h3 := abs_le.1 (hSa' d)
      calc _ ≤ (η * Q * b * ‖d‖) ^ 2 := sq_le_sq' h3.1 h3.2
        _ = η * η * (Q ^ 2 * b ^ 2 * ‖d‖ ^ 2) := by ring
        _ ≤ 1 * η * (Q ^ 2 * b ^ 2 * ‖d‖ ^ 2) := by gcongr
        _ = _ := by ring
    have e4 := abs_le.1 e1
    have e5 := abs_le.1 e2
    have e6 := sq_nonneg (S * a' d)
    rw [abs_le]
    constructor <;> nlinarith
  · rw [cG, add_sub_cancel_left, hS, abs_mul, abs_of_nonneg h20]
    calc _ ≤ 2 * (P * b * (η * l)) := by gcongr; linarith
      _ = _ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
    rw [sub_apply, fderiv_cG hG ha hσ hS, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg h20]
    calc _ ≤ 2 * ((|a y| * ‖v‖ + η * Q * b) * ‖d‖) := by
          gcongr
          exacts [by linarith, hX d]
      _ = _ := by ring
  · have h3 : cZ G Z v a σ σ' j y - Z j y =
        2 * √2 * (a y * S) * fderiv ℝ G y (e j) + v j * (a y * co * (a y * S)) := by
      rw [cZ, hS, hS']; ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (2 * √2 * (a y * S)), abs_mul (2 * √2) (a y * S), abs_mul (v j),
      abs_mul (a y * co) (a y * S), abs_mul (a y) co,
      abs_of_nonneg (by positivity : 0 ≤ 2 * √2)]
    have h4 : 2 * √2 * |a y * S| * |fderiv ℝ G y (e j)| ≤
        2 * (3 / 2) * (P * b * (η * l)) * ‖fderiv ℝ G y‖ := by
      gcongr
      exact hej j
    have h5 : |v j| * (|a y| * |co| * |a y * S|) ≤ ‖v‖ * (P * b * 1 * (P * b * (η * l))) := by
      gcongr
      exact hvj j
    refine (add_le_add h4 h5).trans ?_
    have h6 : 0 ≤ η * (3 * P) * (b * b * l) := by positivity
    have h7 : 0 ≤ η * (‖v‖ * P ^ 2) * (b * ‖fderiv ℝ G y‖ * l) := by positivity
    nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
    rw [sub_apply, fderiv_cZ hg hZ ha hσ hσ' hS hS', add_assoc, add_sub_cancel_left,
      Real.norm_eq_abs]
    have h4 : |(a y * (co * dot v d) + S * a' d) * fderiv ℝ G y (e j)| ≤
        (|a y| * ‖v‖ + η * Q * b) * ‖d‖ * ‖fderiv ℝ G y‖ := by
      rw [abs_mul]
      gcongr
      exacts [hX d, hej j]
    have h5 : |a y * (S * g j d)| ≤ P * b * (η * R * b * ‖d‖) := by
      rw [abs_mul]
      gcongr
      exact hSg j d
    have h6 : |a y ^ 2 * ((2 * co ^ 2 - 1) * dot v d)| ≤ |a y| ^ 2 * (1 * (‖v‖ * ‖d‖)) := by
      rw [abs_mul, abs_mul, abs_pow]
      gcongr
      exact hvd d
    have h7 : |2 * a y * co * (S * a' d)| ≤ 2 * (P * b) * 1 * (η * Q * b * ‖d‖) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      gcongr
      exact hSa' d
    have h8 : |2 * √2 * ((a y * (co * dot v d) + S * a' d) * fderiv ℝ G y (e j) +
        a y * S * g j d)| ≤ 2 * (3 / 2) * ((|a y| * ‖v‖ + η * Q * b) * ‖d‖ * ‖fderiv ℝ G y‖ +
          P * b * (η * R * b * ‖d‖)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √2)]
      gcongr
      refine (abs_add_le _ _).trans (add_le_add h4 ?_)
      rw [mul_assoc (a y)]
      exact h5
    have h9 : |v j * (a y ^ 2 * ((2 * co ^ 2 - 1) * dot v d) + 2 * a y * a' d * (S * co))| ≤
        ‖v‖ * (|a y| ^ 2 * (1 * (‖v‖ * ‖d‖)) + 2 * (P * b) * 1 * (η * Q * b * ‖d‖)) := by
      rw [abs_mul]
      gcongr
      · exact hvj j
      · refine (abs_add_le _ _).trans (add_le_add h6 ?_)
        rw [show 2 * a y * a' d * (S * co) = 2 * a y * co * (S * a' d) by ring]
        exact h7
    refine (abs_add_le _ _).trans ((add_le_add h8 h9).trans ?_)
    have h10 : 0 ≤ |a y| * ‖v‖ * ‖d‖ * ‖fderiv ℝ G y‖ := by positivity
    linarith

lemma part_le_one {l : ℝ² → ℝ} (hl : ∀ x y, |l x - l y| ≤ ‖x - y‖) (c : Col) {x : ℝ²}
    (hx : 0 < l x) : |part l c x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, ← sum_part_sq hl hx]
  exact Finset.single_le_sum (f := fun c ↦ part l c x ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ _)

/-- Close to a point the glued oscillating functions can be replaced by one of them. -/
lemma exists_osc {l : ℝ² → ℝ} (hl : ∀ x y, |l x - l y| ≤ ‖x - y‖) (c : Col) {x : ℝ²}
    (hx : 0 < l x) (v : ℝ²) (Λ : ℝ) : ∃ i, hh i ≤ l x ∧ ∀ᶠ y in 𝓝 x,
      part l c y * glueC l c (osc Λ v) y = part l c y * osc Λ v i y ∧
      part l c y * glueC l c (osc (2 * Λ) v) y = part l c y * osc (2 * Λ) v i y := by
  rcases glueC_eventually (E := ℝ) hl (c := c) hx with ⟨i, rfl, hi, h⟩ | ⟨-, h⟩
  · refine ⟨i, by linarith [(hi.bounds hl).1, hh_pos i], h.mono fun y hy ↦ ?_⟩
    rw [glueC_eq hl _ hy, glueC_eq hl _ hy]
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, hi, -⟩ := exists_near hl hx
    refine ⟨i, by linarith [(hi.bounds hl).1, hh_pos i], ?_⟩
    filter_upwards [h (fun i y ↦ cut i y) fun i y hy ↦ cut_zero hy] with y hy
    have : part l c y = 0 := by rw [part]; exact div_eq_zero_iff.2 (.inl hy)
    simp [this]

/-- **One corrugation**, for all pairs at the same time. -/
theorem exists_corrugate (hT : Tame G Z) (c : Col) (v : ℝ²) {b : Dat c₁ C₁ → ℝ² → ℝ}
    (hb : Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b) fun a ↦ b a.1.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G' : Dat c₁ C₁ → ℝ² → ℝ) (Z' : Dat c₁ C₁ → Fin 2 → ℝ² → ℝ), Tame G' Z' ∧
      ∀ a : Pnt c₁ C₁,
        (∀ d, |qs (G' a.1.1) (Z' a.1.1) a.x d - (qs (G a.1.1) (Z a.1.1) a.x d -
          (part a.1.1.l c a.x * b a.1.1 a.x * dot v d) ^ 2)| ≤ ε * a.b ^ 2 * ‖d‖ ^ 2) ∧
        |G' a.1.1 a.x - G a.1.1 a.x| ≤ ε * (a.b * a.l) ∧
        ‖fderiv ℝ (G' a.1.1) a.x - fderiv ℝ (G a.1.1) a.x‖ ≤
          2 * |b a.1.1 a.x| * ‖v‖ + ε * a.b ∧
        ∀ j, |Z' a.1.1 j a.x - Z a.1.1 j a.x| ≤
            ε * (a.b * (a.b + ‖fderiv ℝ (G a.1.1) a.x‖) * a.l) ∧
          ‖fderiv ℝ (Z' a.1.1 j) a.x - fderiv ℝ (Z a.1.1 j) a.x‖ ≤
            (4 * |b a.1.1 a.x| * ‖v‖ + ε * a.b) * ‖fderiv ℝ (G a.1.1) a.x‖ +
              |b a.1.1 a.x| ^ 2 * ‖v‖ ^ 2 + ε * a.b ^ 2 := by
  have hl : ∀ (a : Pnt c₁ C₁) (x y : ℝ²), |a.1.1.l x - a.1.1.l y| ≤ ‖x - y‖ :=
    fun a ↦ a.1.1.h.scale_lip
  have hx : ∀ a : Pnt c₁ C₁, 0 < a.1.1.l a.x := fun a ↦ a.l_pos
  have hb0 : ∀ a : Pnt c₁ C₁, 0 ≤ a.b := fun a ↦ a.b_pos.le
  -- the amplitude
  have hA : Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b)
      fun a y ↦ part a.1.1.l c y * b a.1.1 y := by
    have := (sym_part hl hx c).mul hx (fun _ ↦ zero_le_one) hb
    simp only [one_mul] at this
    exact this
  obtain ⟨P, hP, hAP⟩ := hA.le_zero
  obtain ⟨Q, hQ, hAQ⟩ := hA.le_one
  obtain ⟨R, hR, hGR⟩ := hT.exists_hess
  -- the frequency
  have hv := norm_nonneg v
  set K := 1 + (6 * P * R + 2 * P * ‖v‖ * Q + 2 * Q ^ 2) + 2 * P + 3 * Q + (3 * P + ‖v‖ * P ^ 2) +
    (3 * P * R + 2 * ‖v‖ * P * Q) with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ (6 * P * R + 2 * P * ‖v‖ * Q + 2 * Q ^ 2) + 2 * P + 3 * Q +
      (3 * P + ‖v‖ * P ^ 2) + (3 * P * R + 2 * ‖v‖ * P * Q) := by positivity
    linarith
  set η := min 1 (ε / K) with hη
  have hη0 : 0 < η := by positivity
  have hηK : ∀ t, 0 ≤ t → t ≤ K → η * t ≤ ε := fun t ht htK ↦ by
    calc η * t ≤ ε / K * K := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  set Λ := η⁻¹ with hΛ
  have hΛ0 : 0 < Λ := by positivity
  let A : Dat c₁ C₁ → ℝ² → ℝ := fun D y ↦ part D.l c y * b D y
  let σ : Dat c₁ C₁ → ℝ² → ℝ := fun D ↦ glueC D.l c (osc Λ v)
  let σ' : Dat c₁ C₁ → ℝ² → ℝ := fun D ↦ glueC D.l c (osc (2 * Λ) v)
  refine ⟨fun D ↦ cG (G D) (A D) (σ D), fun D ↦ cZ (G D) (Z D) v (A D) (σ D) (σ' D), ?_,
    fun a ↦ ?_⟩
  · -- the estimates for all derivatives
    have hs := hT.smooth_G
    obtain ⟨p, r, E, s, hE, hGs, hZs⟩ := hT
    have h1 : Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b * a.l)
        fun a y ↦ A a.1.1 y * σ a.1.1 y := by
      refine (hb.mul hx hb0 (sym_part_osc hl hx c hΛ0 v)).congr fun a ↦ .of_forall fun y ↦ ?_
      simp only [A, σ]
      ring
    have h2 : Sym Pnt.x Pnt.l (fun a : Pnt c₁ C₁ ↦ a.b ^ 2 * a.l)
        fun a y ↦ A a.1.1 y ^ 2 * σ' a.1.1 y := by
      have h3 := hA.mul hx hb0 (hb.mul hx hb0
        (sym_part_osc hl hx c (by positivity : 0 < 2 * Λ) v))
      refine (h3.mono hx zero_le_one fun a ↦ le_of_eq (by ring)).congr
        fun a ↦ .of_forall fun y ↦ ?_
      simp only [A, σ']
      ring
    have hw1 : ∀ a : Pnt c₁ C₁, 0 ≤ a.b * a.l := fun a ↦ (mul_pos a.b_pos a.l_pos).le
    have hw2 : ∀ a : Pnt c₁ C₁, 0 ≤ a.b ^ 2 * a.l := fun a ↦
      (mul_pos (pow_pos a.b_pos 2) a.l_pos).le
    refine ⟨p, r, E, s, hE, ?_, fun j ↦ ?_⟩
    · have h3 := hGs.add (h1.const_smul hx (c := fun _ ↦ √2) (Real.sqrt_nonneg 2)
        fun a ↦ by rw [abs_of_nonneg (Real.sqrt_nonneg 2)])
      refine h3.congr fun a ↦ .of_forall fun y ↦ ?_
      simp only [gF, cG, smul_eq_mul]
      ring
    · have h3 := (h1.mul hx hw1 (Tame.sym_grad hs hGs j)).const_smul hx
        (w' := fun a ↦ a.b ^ 2 * a.l) (c := fun _ ↦ 2 * √2) (K := 2 * √2) (by positivity) fun a ↦ by
          rw [abs_of_nonneg (by positivity)]
          exact le_of_eq (by ring)
      have h4 := h2.const_smul hx (c := fun _ ↦ v j) (abs_nonneg (v j)) fun a ↦ le_rfl
      refine (((hZs j).add h3).add h4).congr fun a ↦ .of_forall fun y ↦ ?_
      simp only [gV, cG, cZ, smul_eq_mul]
      ring
  · -- the estimates at one point
    beta_reduce
    have hla := a.l_pos
    have hba := a.b_pos
    obtain ⟨i, hi, he⟩ := exists_osc (hl a) c (hx a) v Λ
    have hi0 := hh_pos i
    have e1 : cG (G a.1.1) (A a.1.1) (σ a.1.1) =ᶠ[𝓝 a.x] cG (G a.1.1) (A a.1.1) (osc Λ v i) := by
      filter_upwards [he] with y hy
      simp only [cG, A, σ]
      linear_combination √2 * b a.1.1 y * hy.1
    have e2 : ∀ j, cZ (G a.1.1) (Z a.1.1) v (A a.1.1) (σ a.1.1) (σ' a.1.1) j =ᶠ[𝓝 a.x]
        cZ (G a.1.1) (Z a.1.1) v (A a.1.1) (osc Λ v i) (osc (2 * Λ) v i) j := fun j ↦ by
      filter_upwards [he] with y hy
      simp only [cZ, A, σ, σ']
      linear_combination 2 * √2 * b a.1.1 y * fderiv ℝ (G a.1.1) y (e j) * hy.1 +
        v j * b a.1.1 y ^ 2 * part a.1.1.l c y * hy.2
    choose g hg hgR using hGR a
    have hco : HasFDerivAt (osc (2 * Λ) v i)
        ((2 * Real.cos (Λ / hh i * dotL v a.x) ^ 2 - 1) • dotL v) a.x := by
      have h := hasFDerivAt_osc (by positivity : 0 < 2 * Λ) v i a.x
      rwa [show 2 * Λ / hh i * dotL v a.x = 2 * (Λ / hh i * dotL v a.x) by ring,
        Real.cos_two_mul] at h
    have hS : |osc Λ v i a.x| ≤ η * a.l := by
      refine (abs_osc_le hΛ0 v i a.x).trans ?_
      rw [hΛ, div_inv_eq_mul, mul_comm]
      gcongr
    obtain ⟨k1, k2, k3, k4⟩ := corrugate_aux (v := v)
      ((hT.smooth_G a).differentiableAt (by simp)) hg
      (fun j ↦ (hT.smooth_Z a j).differentiableAt (by simp))
      ((hA.smooth a).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_osc hΛ0 v i a.x) hco
      rfl (osc_two v i a.x) (Real.abs_cos_le_one _) hba hla hη0.le (min_le_left _ _) hP hQ hR hS
      (hAP a) (hAQ a) hgR
    have hAb : |part a.1.1.l c a.x * b a.1.1 a.x| ≤ |b a.1.1 a.x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (part_le_one (hl a) c (hx a))
    have hqs : ∀ d, qs (cG (G a.1.1) (A a.1.1) (σ a.1.1))
        (cZ (G a.1.1) (Z a.1.1) v (A a.1.1) (σ a.1.1) (σ' a.1.1)) a.x d =
        qs (cG (G a.1.1) (A a.1.1) (osc Λ v i))
        (cZ (G a.1.1) (Z a.1.1) v (A a.1.1) (osc Λ v i) (osc (2 * Λ) v i)) a.x d := fun d ↦ by
      rw [qs, qs, e1.fderiv_eq, (e2 0).fderiv_eq, (e2 1).fderiv_eq]
    have p1 : 0 ≤ 6 * P * R + 2 * P * ‖v‖ * Q + 2 * Q ^ 2 := by positivity
    have p2 : 0 ≤ 3 * P + ‖v‖ * P ^ 2 := by positivity
    have p3 : 0 ≤ 3 * P * R + 2 * ‖v‖ * P * Q := by positivity
    refine ⟨fun d ↦ ?_, ?_, ?_, fun j ↦ ⟨?_, ?_⟩⟩
    · rw [hqs d]
      refine (k1 d).trans ?_
      gcongr
      exact hηK _ p1 (by linarith)
    · rw [e1.eq_of_nhds]
      refine k2.trans ?_
      gcongr
      exact hηK _ (by positivity) (by linarith)
    · rw [e1.fderiv_eq]
      refine k3.trans ?_
      gcongr
      exact hηK _ (by positivity) (by linarith)
    · rw [(e2 j).eq_of_nhds]
      refine (k4 j).1.trans ?_
      gcongr
      exact hηK _ p2 (by linarith)
    · rw [(e2 j).fderiv_eq]
      refine (k4 j).2.trans ?_
      gcongr
      · exact hηK _ (by positivity) (by linarith)
      · exact hηK _ p3 (by linarith)

end Confinement
