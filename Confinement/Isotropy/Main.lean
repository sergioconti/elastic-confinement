/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Isotropy.Isotropy

/-!
# The isotropy lemma

[CM], Lemma 5.3, with the properties of the new pair which are needed in Section 7.
-/

open Set Metric Filter Topology
open scoped ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The components of the derivative of a vector field given by its components. -/
lemma hasFDerivAt_vec {Z : Fin 2 → ℝ² → ℝ} {y : ℝ²} (h : ∀ j, DifferentiableAt ℝ (Z j) y) :
    DifferentiableAt ℝ (fun y ↦ (!₂[Z 0 y, Z 1 y] : ℝ²)) y ∧
      ∀ d j, fderiv ℝ (fun y ↦ (!₂[Z 0 y, Z 1 y] : ℝ²)) y d j = fderiv ℝ (Z j) y d := by
  have h1 : DifferentiableAt ℝ (fun y ↦ (!₂[Z 0 y, Z 1 y] : ℝ²)) y := by
    rw [differentiableAt_euclidean]
    intro j
    fin_cases j
    exacts [h 0, h 1]
  refine ⟨h1, fun d j ↦ ?_⟩
  have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y h1.hasFDerivAt).fderiv
  have h3 : (EuclideanSpace.proj (𝕜 := ℝ) j : ℝ² → ℝ) ∘
      (fun y ↦ (!₂[Z 0 y, Z 1 y] : ℝ²)) = Z j := by
    fin_cases j <;> rfl
  rw [h3] at h2
  rw [h2]
  rfl

open Classical in
/-- **[CM], Lemma 5.3 (Isotropy).** The pair `(F,V)` has a defect between `c₁ β² Id` and `C₁ β² Id`.
There is an admissible pair on the same set, with `β'` comparable to `β` and `A' = Cδ A`. The
constant `C` does not depend on `δ`. The difference `F' - F` is in `W^{2,∞}(ℝ²)` and `V' - V` is
Lipschitz, both vanish outside of `Ω`. -/
theorem isotropy {c₁ C₁ : ℝ} (hc : 0 < c₁) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ Cδ : ℝ, 1 ≤ Cδ ∧
      ∀ (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region), TwoSided c₁ C₁ F V R →
      ∃ (F' : ℝ² → ℝ) (V' : ℝ² → ℝ²) (R' : Region), Admissible δ Cδ F' V' R' ∧
        R'.Ω = R.Ω ∧ R'.A = Cδ * R.A ∧ (∀ q, R'.β q ≤ C * R.β q ∧ R.β q ≤ C * R'.β q) ∧
        (∀ q ∉ R.Ω, F' q = F q ∧ V' q = V q) ∧
        (∀ q, |F' q - F q| ≤ C * (R.β q ^ 2 / R.A)) ∧
        (∀ q, DifferentiableAt ℝ (fun x ↦ F' x - F x) q ∧
          ‖fderiv ℝ (fun x ↦ F' x - F x) q‖ ≤ C * R.β q) ∧
        LipschitzWith (Cδ * R.A).toNNReal (fderiv ℝ fun x ↦ F' x - F x) ∧
        ∀ (K : ℝ≥0) (M B : ℝ), LipschitzWith K V → (∀ q ∈ R.Ω, ‖fderiv ℝ F q‖ ≤ M) →
          (∀ q, R.β q ≤ B) →
          LipschitzWith (C * (K + B * (M + B))).toNNReal fun q ↦ V' q - V q := by
  obtain ⟨C₀, ι, hC₀, hι, hfam⟩ := exists_iso_family hc hC₁
  obtain ⟨Cb, hCb, hbar⟩ := (sym_bar (c₁ := c₁) (C₁ := C₁)).le_one
  set r := √ι with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hι
  have hr2 : r ^ 2 = ι := Real.sq_sqrt hι.le
  refine ⟨3 * C₀ + 2 * r + 2 / r, by
    have : 0 < 2 * r + 2 / r := by positivity
    linarith, fun δ hδ ↦ ?_⟩
  set C := 3 * C₀ + 2 * r + 2 / r with hC
  obtain ⟨G, Z, hT, hG⟩ := hfam (min 1 (δ * ι / 8)) (by positivity) (min_le_left _ _)
  obtain ⟨CH, hCH, hHess⟩ := hT.exists_hess
  choose CS hCS hSm using fun i j ↦ (hT.sym_Sm i j).le_one
  set S := ∑ i, ∑ j, CS i j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCS i j
  have hSle : ∀ i j, CS i j ≤ S := fun i j ↦
    (Finset.single_le_sum (f := fun j ↦ CS i j) (fun j _ ↦ hCS i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, CS i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCS i j) (Finset.mem_univ i))
  set Cδ := 1 + C₀ + 2 * CH + r * (Cb + 2) + S * (2 / r) with hCδ
  have t1 : 0 ≤ r * (Cb + 2) := by positivity
  have t2 : 0 ≤ S * (2 / r) := by positivity
  have hCδ1 : 1 ≤ Cδ := by linarith
  refine ⟨Cδ, hCδ1, fun F V R h ↦ ?_⟩
  set D : Dat c₁ C₁ := ⟨F, V, R, h⟩ with hD
  have hA : 0 < R.A := h.A_pos
  have hl : ∀ x y, |D.l x - D.l y| ≤ ‖x - y‖ := h.scale_lip
  have hl0 : ∀ x ∉ R.Ω, D.l x = 0 := fun x hx ↦ by
    change R.β x / R.A = 0
    rw [h.β_zero x hx, zero_div]
  have hβl : ∀ x, R.β x = R.A * D.l x := fun x ↦ by
    change R.β x = R.A * (R.β x / R.A)
    field_simp
  have hβ0 : ∀ x, 0 ≤ R.β x := fun x ↦ by
    by_cases hx : x ∈ R.Ω
    exacts [(h.β_pos x hx).le, (h.β_zero x hx).ge]
  -- the point `q` as an index
  let pn : ∀ q, q ∈ R.Ω → Pnt c₁ C₁ := fun q hq ↦ ⟨(D, q), hq⟩
  have hbl : ∀ q (hq : q ∈ R.Ω) (t : ℝ), t * (pn q hq).b / (pn q hq).l = t * R.A := by
    intro q hq t
    have h1 : 0 < R.β q := h.β_pos q hq
    change t * R.β q / (R.β q / R.A) = t * R.A
    field_simp
  have hGd : ∀ q ∈ R.Ω, DifferentiableAt ℝ (G D) q := fun q hq ↦
    (hT.smooth_G (pn q hq)).differentiableAt (by simp)
  have hZd : ∀ q ∈ R.Ω, ∀ j, DifferentiableAt ℝ (Z D j) q := fun q hq j ↦
    (hT.smooth_Z (pn q hq) j).differentiableAt (by simp)
  -- the new pair
  set F' : ℝ² → ℝ := fun q ↦ if q ∈ R.Ω then G D q else F q with hF'
  set V' : ℝ² → ℝ² := fun q ↦ if q ∈ R.Ω then !₂[Z D 0 q, Z D 1 q] else V q with hV'
  have eF : ∀ q ∈ R.Ω, F' =ᶠ[𝓝 q] G D := fun q hq ↦ by
    filter_upwards [h.isOpen.mem_nhds hq] with y hy
    simp [hF', hy]
  have eV : ∀ q ∈ R.Ω, V' =ᶠ[𝓝 q] fun y ↦ !₂[Z D 0 y, Z D 1 y] := fun q hq ↦ by
    filter_upwards [h.isOpen.mem_nhds hq] with y hy
    simp [hV', hy]
  have oF : ∀ q ∉ R.Ω, F' q = F q := fun q hq ↦ by simp [hF', hq]
  have oV : ∀ q ∉ R.Ω, V' q = V q := fun q hq ↦ by simp [hV', hq]
  have dV : ∀ q ∈ R.Ω, ∀ d j, fderiv ℝ V' q d j = fderiv ℝ (Z D j) q d := fun q hq d j ↦ by
    rw [(eV q hq).fderiv_eq]
    exact (hasFDerivAt_vec (hZd q hq)).2 d j
  have hdef : ∀ q ∈ R.Ω, ∀ i j, defect F' V' q i j = Sm (G D) (Z D) q i j := fun q hq i j ↦ by
    rw [defect, Sm, dV q hq, dV q hq, (eF q hq).fderiv_eq]
  -- the function `β'`
  set β' : ℝ² → ℝ := fun q ↦ r * bar D q with hβ'
  have b1 : ∀ q ∈ R.Ω, 3 / 4 * R.β q ≤ bar D q ∧ bar D q ≤ 5 / 4 * R.β q := fun q hq ↦
    bar_mem (pn q hq)
  have b2 : ∀ q ∈ R.Ω, R.β q ≤ 2 / r * β' q := fun q hq ↦ by
    have h1 := (b1 q hq).1
    have h2 := h.β_pos q hq
    rw [show 2 / r * β' q = 2 * bar D q by simp only [hβ']; field_simp]
    linarith
  have hβ'l : LipschitzWith (Cδ * R.A).toNNReal β' := by
    refine lip_ext hl hl0 (by positivity) (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun x y hxy ↦ ?_
    · simp only [hβ', bar_off D hq, mul_zero]
    · have h1 := b1 q hq
      have h2 := h.β_pos q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr0.le (by linarith)), mul_assoc, ← hβl]
      calc r * bar D q ≤ r * (5 / 4 * R.β q) := by gcongr; exact h1.2
        _ = r * (5 / 4) * R.β q := by ring
        _ ≤ Cδ * R.β q := by
          gcongr
          nlinarith [mul_nonneg hr0.le hCb]
    · have hbd : ∀ z ∈ R.Ω, DifferentiableAt ℝ (bar D) z := fun z hz ↦
        (sym_bar.smooth (pn z hz)).differentiableAt (by simp)
      have h3 := seg_le (K := Cb * R.A) hbd (fun z hz ↦ (hbar (pn z hz)).trans_eq (hbl z hz _)) hxy
      rw [Real.norm_eq_abs, show β' x - β' y = r * (bar D x - bar D y) by simp only [hβ']; ring,
        abs_mul, abs_of_pos hr0]
      calc _ ≤ r * (Cb * R.A * ‖x - y‖) := by gcongr
        _ = r * Cb * (R.A * ‖x - y‖) := by ring
        _ ≤ Cδ * (R.A * ‖x - y‖) := by gcongr; nlinarith
        _ = _ := by ring
  -- the second derivatives
  have hD2 : ∀ q (hq : q ∈ R.Ω) j, ∃ g : ℝ² →L[ℝ] ℝ,
      HasFDerivAt (fun y ↦ fderiv ℝ (G D) y (e j)) g q ∧ ‖g‖ ≤ CH * R.A := fun q hq j ↦ by
    obtain ⟨g, h1, h2⟩ := hHess (pn q hq) j
    exact ⟨g, h1, h2.trans_eq (hbl q hq _)⟩
  have hej : ∀ j, ‖(e j : ℝ²)‖ = 1 := fun j ↦ by simp [e]
  -- the scalar
  have hu1 : ∀ q ∈ R.Ω, |F' q - F q| ≤ C₀ * (R.β q * D.l q) := fun q hq ↦ by
    rw [(eF q hq).eq_of_nhds]
    exact (hG (pn q hq)).2.1
  have hud : ∀ q ∈ R.Ω, DifferentiableAt ℝ (fun x ↦ F' x - F x) q := fun q hq ↦
    ((hGd q hq).congr_of_eventuallyEq (eF q hq)).sub (h.diff_F q hq)
  have hu2 : ∀ q ∈ R.Ω, fderiv ℝ (fun x ↦ F' x - F x) q = fderiv ℝ (G D) q - fderiv ℝ F q :=
    fun q hq ↦ by
      rw [fderiv_fun_sub ((hGd q hq).congr_of_eventuallyEq (eF q hq)) (h.diff_F q hq),
        (eF q hq).fderiv_eq]
  have hu3 : ∀ q ∉ R.Ω, HasFDerivAt (fun x ↦ F' x - F x) (0 : ℝ² →L[ℝ] ℝ) q := fun q hq ↦ by
    refine Asymptotics.IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two
    refine Asymptotics.IsBigO.of_bound (C₀ * R.A) (.of_forall fun y ↦ ?_)
    rw [norm_pow, norm_norm, Real.norm_eq_abs]
    by_cases hy : y ∈ R.Ω
    · refine (hu1 y hy).trans ?_
      have h1 := hl y q
      rw [hl0 q hq, sub_zero] at h1
      have h2 : D.l y ≤ ‖y - q‖ := (le_abs_self _).trans h1
      have h3 : 0 ≤ D.l y := div_nonneg (hβ0 y) hA.le
      rw [hβl y]
      calc _ = C₀ * R.A * (D.l y * D.l y) := by ring
        _ ≤ C₀ * R.A * (‖y - q‖ * ‖y - q‖) := by gcongr
        _ = _ := by ring
    · rw [oF y hy, sub_self, abs_zero]
      positivity
  have hu4 : ∀ q ∈ R.Ω, ‖fderiv ℝ (fun x ↦ F' x - F x) q‖ ≤ C₀ * R.β q := fun q hq ↦ by
    rw [hu2 q hq]
    exact (hG (pn q hq)).2.2.1
  have hC0C : C₀ ≤ C := by
    have : 0 < 2 * r + 2 / r := by positivity
    linarith
  have hul : LipschitzWith (Cδ * R.A).toNNReal (fderiv ℝ fun x ↦ F' x - F x) := by
    refine lip_ext hl hl0 (by positivity) (fun q hq ↦ (hu3 q hq).fderiv) (fun q hq ↦ ?_)
      fun x y hxy ↦ ?_
    · refine (hu4 q hq).trans ?_
      rw [mul_assoc, ← hβl]
      exact mul_le_mul_of_nonneg_right (by linarith) (hβ0 q)
    · have hx := hxy (left_mem_segment ℝ x y)
      have hy := hxy (right_mem_segment ℝ x y)
      have h1 : ∀ j, |(fderiv ℝ (G D) x - fderiv ℝ (G D) y) (e j)| ≤ CH * R.A * ‖x - y‖ :=
        fun j ↦ seg_le (f := fun z ↦ fderiv ℝ (G D) z (e j))
          (fun z hz ↦ by
            obtain ⟨g, hg, -⟩ := hD2 z hz j
            exact hg.differentiableAt)
          (fun z hz ↦ by
            obtain ⟨g, hg, hg'⟩ := hD2 z hz j
            rwa [hg.fderiv]) hxy
      have h2 := (clm_norm_le _).trans (add_le_add (h1 0) (h1 1))
      have h3 := h.hess_F x y hxy
      rw [hu2 x hx, hu2 y hy, sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ((add_le_add h2 h3).trans ?_)
      calc _ = (2 * CH + 1) * (R.A * ‖x - y‖) := by ring
        _ ≤ Cδ * (R.A * ‖x - y‖) := by gcongr; linarith
        _ = _ := by ring
  refine ⟨F', V', ⟨R.Ω, β', Cδ * R.A⟩, ?_, rfl, rfl, fun q ↦ ?_, fun q hq ↦ ⟨oF q hq, oV q hq⟩,
    fun q ↦ ?_, fun q ↦ ?_, hul, fun K M B hK hM hB ↦ ?_⟩
  · -- the new pair is admissible
    have hβ'0 : ∀ q ∈ R.Ω, 0 < β' q := fun q hq ↦
      mul_pos hr0 (by have := (b1 q hq).1; have := h.β_pos q hq; linarith)
    refine ⟨h.isOpen, fun q hq ↦ ?_, fun q hq ↦ ?_, by positivity, hβ'0, fun q hq ↦ ?_,
      fun q q' ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq i j ↦ ?_⟩
    · exact ((hT.smooth_G (pn q hq)).congr_of_eventuallyEq (eF q hq)).contDiffWithinAt
    · refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ (eV q hq))
      rw [contDiffAt_euclidean]
      intro j
      fin_cases j
      exacts [hT.smooth_Z (pn q hq) 0, hT.smooth_Z (pn q hq) 1]
    · simp only [hβ', bar_off D hq, mul_zero]
    · have h1 := hβ'l.dist_le_mul q q'
      rwa [Real.coe_toNNReal _ (by positivity), dist_eq_norm] at h1
    · -- the Hessian
      have h1 : ∀ i j, |hess F' q i j| ≤ CH * R.A := fun i j ↦ by
        obtain ⟨g, hg, hg'⟩ := hD2 q hq i
        have h2 : (fun x ↦ fderiv ℝ F' x (e i)) =ᶠ[𝓝 q] fun x ↦ fderiv ℝ (G D) x (e i) :=
          (eF q hq).fderiv.mono fun y hy ↦ congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (e i)) hy
        rw [hess, h2.fderiv_eq, hg.fderiv]
        refine (g.le_opNorm (e j)).trans ?_
        rw [hej, mul_one]
        exact hg'
      have h3 : frob (hess F' q) ≤ 2 * (CH * R.A) := by
        rw [frob, Real.sqrt_le_left (by positivity)]
        have h4 : ∀ i j, hess F' q i j ^ 2 ≤ (CH * R.A) ^ 2 := fun i j ↦
          sq_le_sq' (abs_le.1 (h1 i j)).1 (abs_le.1 (h1 i j)).2
        simp only [Fin.sum_univ_two]
        linarith [h4 0 0, h4 0 1, h4 1 0, h4 1 1]
      refine h3.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hA.le
    · -- the defect
      set ε := min 1 (δ * ι / 8) with hε
      have hε0 : 0 < ε := by positivity
      have h1 := (hG (pn q hq)).1
      have h2 : frob (fun i j ↦ defect F' V' q i j - if i = j then β' q ^ 2 else 0) ≤
          4 * (ε * R.β q ^ 2) := by
        refine frob_le (by positivity) ?_ fun d ↦ ?_
        · simp only [hdef q hq, Sm]
          norm_num
          ring
        · refine le_trans (le_of_eq ?_) (h1 d)
          congr 1
          change _ = qs (G D) (Z D) q d - ι * bar D q ^ 2 * ‖d‖ ^ 2
          rw [qs_eq_Qf, normSq]
          simp only [hdef q hq, Qf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            hβ', mul_pow, hr2]
          norm_num
          ring
      refine h2.trans ?_
      have h3 := (b1 q hq).1
      have h4 : R.β q ^ 2 ≤ 2 * bar D q ^ 2 := by nlinarith [hβ0 q]
      change _ ≤ δ * (r * bar D q) ^ 2
      rw [mul_pow, hr2]
      calc _ ≤ 4 * (δ * ι / 8 * (2 * bar D q ^ 2)) := by gcongr; exact min_le_right _ _
        _ = _ := by ring
    · -- the derivative of the defect
      have h1 : (fun x ↦ defect F' V' x i j) =ᶠ[𝓝 q] fun x ↦ Sm (G D) (Z D) x i j := by
        filter_upwards [h.isOpen.mem_nhds hq] with y hy
        exact hdef y hy i j
      rw [h1.fderiv_eq]
      have h2 := hSm i j (pn q hq)
      have h3 : CS i j * (pn q hq).b ^ 2 / (pn q hq).l = CS i j * R.β q * R.A := by
        rw [← hbl q hq (CS i j * R.β q)]
        change CS i j * R.β q ^ 2 / _ = CS i j * R.β q * R.β q / _
        ring
      have hβ'q := (hβ'0 q hq).le
      have h4 : CS i j * R.β q ≤ Cδ * β' q := by
        calc _ ≤ S * (2 / r * β' q) := mul_le_mul (hSle i j) (b2 q hq) (hβ0 q) hS0
          _ = S * (2 / r) * β' q := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hβ'q
      refine h2.trans (h3.le.trans ?_)
      change _ ≤ Cδ * β' q * (Cδ * R.A)
      calc _ ≤ Cδ * β' q * R.A := by gcongr
        _ ≤ Cδ * β' q * (Cδ * R.A) := by
          gcongr
          exact le_mul_of_one_le_left hA.le hCδ1
  · -- comparison of `β` and `β'`
    change β' q ≤ C * R.β q ∧ R.β q ≤ C * β' q
    by_cases hq : q ∈ R.Ω
    · have h1 := b1 q hq
      have h2 := b2 q hq
      have h3 := h.β_pos q hq
      have h5 : 0 ≤ β' q := mul_nonneg hr0.le (by linarith)
      have h6 : 0 < 2 / r := by positivity
      constructor
      · calc β' q ≤ r * (5 / 4 * R.β q) := by simp only [hβ']; gcongr; exact h1.2
          _ = r * (5 / 4) * R.β q := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h3.le
      · exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) h5)
    · simp only [hβ', bar_off D hq, h.β_zero q hq, mul_zero, le_refl, and_self]
  · by_cases hq : q ∈ R.Ω
    · refine (hu1 q hq).trans ?_
      change C₀ * (R.β q * (R.β q / R.A)) ≤ _
      rw [show R.β q * (R.β q / R.A) = R.β q ^ 2 / R.A by ring]
      gcongr
    · rw [oF q hq, sub_self, abs_zero]
      positivity
  · by_cases hq : q ∈ R.Ω
    · exact ⟨hud q hq, (hu4 q hq).trans (mul_le_mul_of_nonneg_right hC0C (hβ0 q))⟩
    · refine ⟨(hu3 q hq).differentiableAt, ?_⟩
      rw [(hu3 q hq).fderiv, norm_zero]
      exact mul_nonneg (by linarith) (hβ0 q)
  · -- the vector field
    by_cases hne : R.Ω.Nonempty
    swap
    · have h1 : (fun q ↦ V' q - V q) = fun _ ↦ 0 := by
        ext1 q
        rw [oV q fun hq ↦ hne ⟨q, hq⟩, sub_self]
      rw [h1]
      exact LipschitzWith.const' 0
    obtain ⟨q₀, hq₀⟩ := hne
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM q₀ hq₀)
    have hB0 : 0 ≤ B := (hβ0 q₀).trans (hB q₀)
    have hK0 : (0 : ℝ) ≤ K := K.2
    set W := (K : ℝ) + B * (M + B) with hW
    have hW0 : 0 ≤ W := by positivity
    have hKW : (K : ℝ) ≤ W := le_add_of_nonneg_right (by positivity)
    have hWq : ∀ q, (K : ℝ) + R.β q * (M + R.β q) ≤ W := fun q ↦ by
      have h1 := hB q
      have h2 := hβ0 q
      rw [hW]
      gcongr
    have hZ1 : ∀ q (hq : q ∈ R.Ω) j, |Z D j q - V q j| ≤ C₀ * W * D.l q ∧
        ‖fderiv ℝ (Z D j) q‖ ≤ C₀ * W := fun q hq j ↦ by
      obtain ⟨h1, h2⟩ := (hG (pn q hq)).2.2.2 K M hK (hM q hq) j
      have h3 : C₀ * (K + R.β q * (M + R.β q)) ≤ C₀ * W := by gcongr; exact hWq q
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right h3 (div_nonneg (hβ0 q) hA.le)), h2.trans h3⟩
    have hVq : ∀ q ∈ R.Ω, V' q = !₂[Z D 0 q, Z D 1 q] := fun q hq ↦ (eV q hq).eq_of_nhds
    have hCW : 2 * (C₀ * W) + W ≤ C * W := by
      have : 0 ≤ (2 * r + 2 / r) * W := by positivity
      nlinarith
    refine lip_ext hl hl0 (by positivity) (fun q hq ↦ by rw [oV q hq, sub_self]) (fun q hq ↦ ?_)
      fun x y hxy ↦ ?_
    · refine (vec_norm_le _).trans ?_
      rw [hVq q hq]
      have h1 := (hZ1 q hq 0).1
      have h2 := (hZ1 q hq 1).1
      have h3 : 0 ≤ D.l q := div_nonneg (hβ0 q) hA.le
      calc _ ≤ C₀ * W * D.l q + C₀ * W * D.l q := add_le_add h1 h2
        _ = 2 * (C₀ * W) * D.l q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h3
    · have hx := hxy (left_mem_segment ℝ x y)
      have hy := hxy (right_mem_segment ℝ x y)
      have h1 : ∀ j, |Z D j x - Z D j y| ≤ C₀ * W * ‖x - y‖ := fun j ↦
        seg_le (fun z hz ↦ hZd z hz j) (fun z hz ↦ (hZ1 z hz j).2) hxy
      have h2 : ‖V' x - V' y‖ ≤ C₀ * W * ‖x - y‖ + C₀ * W * ‖x - y‖ := by
        refine (vec_norm_le _).trans ?_
        rw [hVq x hx, hVq y hy]
        exact add_le_add (h1 0) (h1 1)
      have h3 : ‖V x - V y‖ ≤ W * ‖x - y‖ := by
        have := hK.dist_le_mul x y
        rw [dist_eq_norm, dist_eq_norm] at this
        exact this.trans (by gcongr)
      rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ((add_le_add h2 h3).trans ?_)
      calc _ = (2 * (C₀ * W) + W) * ‖x - y‖ := by ring
        _ ≤ _ := by gcongr

end Confinement
