/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.Differences
import Confinement.Reduction.Isometry
import Confinement.Reduction.WeakChange
import Rigidity.PiolaSplit

/-!
# The periodic isometry

Corollary 1.4 of the paper. If `(F, V)` is a solution of the von Kármán equation as in Theorem 1.3,
then `X(q) = (q + V(q)) / 2` is bi-Lipschitz, and `U = Y ∘ X⁻¹`, with
`Y(q) = ((q - V(q)) / 2, F(q))`, is an isometry, since `(∇X)ᵀ ∇X = (∇Y)ᵀ ∇Y`. The components of `∇U`
are rational functions of those of `∇F` and `∇V`, composed with `X⁻¹`; hence `|∇²U| ∘ X ≤ C |∇²F|`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma det_eq (T : ℝ² →L[ℝ] ℝ²) :
    T.det = T (e 0) 0 * T (e 1) 1 - T (e 1) 0 * T (e 0) 1 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, e]

/-! ### Algebra -/

/-- The entries `δᵢⱼ`. -/
private def kr (i j : Fin 2) : ℝ := if i = j then 1 else 0

/-- `∂ₖXⱼ`. -/
private noncomputable def dX (W : Fin 2 → Fin 2 → ℝ² → ℝ) (k j : Fin 2) (q : ℝ²) : ℝ :=
  1 / 2 * kr k j + 1 / 2 * W k j q

/-- The determinant of `∇X`. -/
private noncomputable def jac (W : Fin 2 → Fin 2 → ℝ² → ℝ) (q : ℝ²) : ℝ :=
  1 * (dX W 0 0 q * dX W 1 1 q) + -1 * (dX W 0 1 q * dX W 1 0 q)

/-- The cofactors of `∇X`. -/
private noncomputable def cofX (W : Fin 2 → Fin 2 → ℝ² → ℝ) (l k : Fin 2) (q : ℝ²) : ℝ :=
  (if l = k then 1 else -1) * dX W (1 - k) (1 - l) q + 0 * 0

/-- `∂ₖY_α`. -/
private noncomputable def dY (W : Fin 2 → Fin 2 → ℝ² → ℝ) (z : Fin 2 → ℝ² → ℝ) (k : Fin 2)
    (α : Fin 3) (q : ℝ²) : ℝ :=
  ![1 / 2 * kr k 0 + -(1 / 2) * W k 0 q, 1 / 2 * kr k 1 + -(1 / 2) * W k 1 q, z k q] α

/-- `∂_lU_α ∘ X`. -/
private noncomputable def dU (W : Fin 2 → Fin 2 → ℝ² → ℝ) (z : Fin 2 → ℝ² → ℝ) (α : Fin 3)
    (l : Fin 2) (q : ℝ²) : ℝ :=
  (jac W q)⁻¹ * (1 * (cofX W l 0 q * dY W z 0 α q) + 1 * (cofX W l 1 q * dY W z 1 α q))

section Algebra

variable {W : Fin 2 → Fin 2 → ℝ² → ℝ} {z : Fin 2 → ℝ² → ℝ}

private lemma jac_ge {q : ℝ²} (h : ∀ i j, W i j q + W j i q = 2 * (z i q * z j q)) :
    1 / 4 ≤ jac W q := by
  have h00 := h 0 0
  have h11 := h 1 1
  have h01 := h 0 1
  have e0 : W 0 0 q = z 0 q ^ 2 := by linarith
  have e1 : W 1 1 q = z 1 q ^ 2 := by linarith
  have e2 : W 0 1 q * W 1 0 q ≤ z 0 q ^ 2 * z 1 q ^ 2 := by
    have : z 0 q * z 1 q = (W 0 1 q + W 1 0 q) / 2 := by linarith
    rw [← mul_pow, this]
    nlinarith [sq_nonneg (W 0 1 q - W 1 0 q)]
  simp only [jac, dX, kr, e0, e1, Fin.isValue, ite_true, ite_false, one_ne_zero, zero_ne_one]
  nlinarith [sq_nonneg (z 0 q), sq_nonneg (z 1 q)]

private lemma cof_dX (l j : Fin 2) (q : ℝ²) :
    cofX W l 0 q * dX W 0 j q + cofX W l 1 q * dX W 1 j q = kr l j * jac W q := by
  fin_cases l <;> fin_cases j <;> simp [cofX, jac, kr] <;> ring

private lemma dY_dY {q : ℝ²} (h : ∀ i j, W i j q + W j i q = 2 * (z i q * z j q)) (k m : Fin 2) :
    ∑ α, dY W z k α q * dY W z m α q = dX W k 0 q * dX W m 0 q + dX W k 1 q * dX W m 1 q := by
  have h1 := h k m
  rw [Fin.sum_univ_three]
  simp only [dY, dX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e1 : z k q * z m q = (W k m q + W m k q) / 2 := by linarith
  rw [e1]
  fin_cases k <;> fin_cases m <;> simp [kr] <;> ring

/-- `(∇U)ᵀ ∇U = Id`. -/
private lemma dU_dU {q : ℝ²} (h : ∀ i j, W i j q + W j i q = 2 * (z i q * z j q)) (i j : Fin 2) :
    ∑ α, dU W z α i q * dU W z α j q = if i = j then 1 else 0 := by
  have hJ : jac W q ≠ 0 := by have := jac_ge h; positivity
  have h1 : ∑ α, dU W z α i q * dU W z α j q = (jac W q)⁻¹ ^ 2 *
      (cofX W i 0 q * cofX W j 0 q * ∑ α, dY W z 0 α q * dY W z 0 α q +
        cofX W i 0 q * cofX W j 1 q * ∑ α, dY W z 0 α q * dY W z 1 α q +
        cofX W i 1 q * cofX W j 0 q * ∑ α, dY W z 1 α q * dY W z 0 α q +
        cofX W i 1 q * cofX W j 1 q * ∑ α, dY W z 1 α q * dY W z 1 α q) := by
    simp only [Fin.sum_univ_three, dU]
    ring
  rw [h1, dY_dY h, dY_dY h, dY_dY h, dY_dY h]
  have h2 : (jac W q)⁻¹ ^ 2 * ((kr i 0 * jac W q) * (kr j 0 * jac W q) +
      (kr i 1 * jac W q) * (kr j 1 * jac W q)) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [kr] <;> field_simp
  rw [← h2, ← cof_dX, ← cof_dX, ← cof_dX, ← cof_dX]
  ring

end Algebra

/-! ### The gradient of `U` as a function of `q` -/

section Sobolev

variable {N : ℝ² → ℝ} {W : Fin 2 → Fin 2 → ℝ² → ℝ} {z : Fin 2 → ℝ² → ℝ}

private lemma sob_dX (hN : LocallyIntegrable N) (hW : ∀ i j, ∃ h, BdSob N (W i j) h) (k j) :
    ∃ h, BdSob N (dX W k j) h := by
  obtain ⟨h, hh⟩ := hW k j
  exact ⟨_, (BdSob.const (kr k j)).add hN hh _ _⟩

private lemma sob_jac (hN : LocallyIntegrable N) (hW : ∀ i j, ∃ h, BdSob N (W i j) h) :
    ∃ h, BdSob N (jac W) h := by
  choose h hh using sob_dX hN hW
  exact ⟨_, ((hh 0 0).mul hN (hh 1 1)).add hN ((hh 0 1).mul hN (hh 1 0)) _ _⟩

private lemma sob_cof (hN : LocallyIntegrable N) (hW : ∀ i j, ∃ h, BdSob N (W i j) h) (l k) :
    ∃ h, BdSob N (cofX W l k) h := by
  obtain ⟨h, hh⟩ := sob_dX hN hW (1 - k) (1 - l)
  exact ⟨_, hh.add hN (BdSob.const 0) _ _⟩

private lemma sob_dU (hN : LocallyIntegrable N) (hW : ∀ i j, ∃ h, BdSob N (W i j) h)
    (hz : ∀ i, ∃ h, BdSob N (z i) h) (hJ : ∀ q, 1 / 4 ≤ jac W q) (α l) :
    ∃ h, BdSob N (dU W z α l) h := by
  have hY : ∀ k, ∃ h, BdSob N (dY W z k α) h := fun k ↦ by
    obtain ⟨h0, hh0⟩ := hW k 0
    obtain ⟨h1, hh1⟩ := hW k 1
    obtain ⟨h2, hh2⟩ := hz k
    fin_cases α
    · exact ⟨_, (BdSob.const (kr k 0)).add hN hh0 _ _⟩
    · exact ⟨_, (BdSob.const (kr k 1)).add hN hh1 _ _⟩
    · exact ⟨_, hh2⟩
  choose hy hhy using hY
  choose hc hhc using sob_cof hN hW
  obtain ⟨hj, hhj⟩ := sob_jac hN hW
  exact ⟨_, (hhj.inv hN (by norm_num) hJ).mul hN
    (((hhc l 0).mul hN (hhy 0)).add hN ((hhc l 1).mul hN (hhy 1)) _ _)⟩

end Sobolev

/-! ### Weak `L²` -/

/-- The weak `L²` norm on the unit cell under the change of variables. -/
private lemma weakL2_comp {K : ℝ≥0} {X Z : ℝ² → ℝ²} (h : BiLip K X Z) {N : ℝ² → ℝ}
    (hNm : Measurable N) (hper : ∀ i : Fin 2, ∀ᵐ x, N (x + EuclideanSpace.single i 1) = N x)
    {C : ℝ} (hC : ∀ s, 0 < s → volume (cell ∩ {q | s < N q}) ≤ ENNReal.ofReal (C / s ^ 2)) :
    ∃ C', ∀ s, 0 < s → volume (cell ∩ {x | s < N (Z x)}) ≤ ENNReal.ofReal (C' / s ^ 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖Z 0‖ + 4)
  refine ⟨(K : ℝ) ^ 2 * ((2 * n) ^ 2 * C), fun s hs ↦ ?_⟩
  have hS : MeasurableSet {q | s < N q} := measurableSet_lt measurable_const hNm
  have h1 : cell ∩ {x | s < N (Z x)} ⊆
      Z ⁻¹' ({q | s < N q} ∩ {q : ℝ² | ∀ i, q i ∈ Ico (-n : ℝ) n}) := by
    rintro x ⟨hx, hx'⟩
    refine ⟨hx', fun i ↦ ?_⟩
    have h2 : ‖x‖ ≤ 2 := by
      simpa using norm_le_of_apply (C := 1) fun i ↦ abs_le.2
        ⟨by linarith [(hx i).1], (hx i).2.le⟩
    have h3 : ‖Z x‖ < n := by
      have h4 := h.lip'.dist_le_mul x 0
      rw [dist_eq_norm, dist_zero_right] at h4
      have h5 := norm_le_norm_add_norm_sub' (Z x) (Z 0)
      push_cast at h4
      linarith
    have h4 := abs_lt.1 ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (Z x) i).trans_lt h3)
    exact ⟨h4.1.le, h4.2⟩
  have h2 := setLIntegral_box_le (g := {q | s < N q}.indicator fun _ ↦ 1) (fun i ↦ by
    filter_upwards [hper i] with x hx
    simp only [indicator, mem_ofPred_eq, hx]) n
  rw [setLIntegral_indicator hS, setLIntegral_indicator hS] at h2
  simp only [setLIntegral_one] at h2
  refine (measure_mono h1).trans ((h.volume_image_le _).trans ?_)
  rw [inter_comm _ cell] at h2
  calc _ ≤ (K : ℝ≥0∞) ^ 2 * ((2 * n) ^ 2 * ENNReal.ofReal (C / s ^ 2)) := by
        gcongr
        exact h2.trans (by gcongr; exact hC s hs)
    _ = _ := by
      rw [mul_div_assoc, mul_div_assoc, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num)]
      simp

/-! ### The proof -/

/-- The periodic isometry, with the conditions in terms of indices. -/
private theorem exists_isometry (h : VonKarmanSolution) :
    ∃ U : ℝ² → ℝ³, (∃ K, LipschitzWith K U) ∧ (∀ x i, U (x + e i) = U x) ∧
      (∀ᵐ x, ∀ i j, ∑ α, fderiv ℝ U x (e i) α * fderiv ℝ U x (e j) α = if i = j then 1 else 0) ∧
      ∃ H : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ,
        (∀ α i j, LocallyIntegrable (H α i j)) ∧
        (∀ α i j, HasWeakPartialDeriv j (H α i j) (fun x ↦ fderiv ℝ U x (e i) α) univ) ∧
        ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ^ 2 * volume.real {x : ℝ² | (∀ i, x i ∈ Ioo 0 1) ∧
          t < √(∑ α, ∑ i, ∑ j, H α i j x ^ 2)} ≤ C := by
  obtain ⟨F, V, hE⟩ := h.exists_exact_pair
  obtain ⟨KF, hF⟩ := hE.lip_F
  obtain ⟨KV, hV⟩ := hE.lip_V
  obtain ⟨H₀, hHl, hHw, C₀, hC₀⟩ := hE.hess
  -- a measurable representative of the Hessian
  let H : Fin 2 → Fin 2 → ℝ² → ℝ := fun i j ↦ (hHl i j).aestronglyMeasurable.mk (H₀ i j)
  have hHm : ∀ i j, Measurable (H i j) := fun i j ↦
    (hHl i j).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hHe : ∀ i j, H₀ i j =ᵐ[volume] H i j := fun i j ↦ (hHl i j).aestronglyMeasurable.ae_eq_mk
  have hHl' : ∀ i j, LocallyIntegrable (H i j) := fun i j ↦ (hHl i j).congr (hHe i j)
  let N : ℝ² → ℝ := fun x ↦ ∑ i, ∑ j, |H i j x|
  have hNm : Measurable N := by
    simp only [N]
    fun_prop
  have hN : LocallyIntegrable N := by
    have h1 : ∀ i j, LocallyIntegrable fun x ↦ |H i j x| := fun i j ↦
      (hHl' i j).mono (hHm i j).norm.aestronglyMeasurable (.of_forall fun x ↦ by simp)
    simp only [N, Fin.sum_univ_two]
    exact ((h1 0 0).add (h1 0 1)).add ((h1 1 0).add (h1 1 1))
  have hN0 : ∀ x, 0 ≤ N x := fun x ↦ by positivity
  have hHN : ∀ i j x, |H i j x| ≤ N x := fun i j x ↦
    (Finset.single_le_sum (f := fun j ↦ |H i j x|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, |H i j x|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i))
  -- the gradients of `F` and `V`
  let z : Fin 2 → ℝ² → ℝ := fun i q ↦ fderiv ℝ F q (e i)
  let W : Fin 2 → Fin 2 → ℝ² → ℝ := fun i j q ↦ fderiv ℝ V q (e i) j
  have hz : ∀ i, BdSob N (z i) (H i) := fun i ↦ by
    refine ⟨measurable_fderiv_apply_const ℝ F (e i),
      ⟨KF, fun x ↦ Sobolev.LipschitzWith.abs_fderiv_single_le hF x i⟩, hHm i,
      ⟨1, zero_le_one, fun l x ↦ by rw [one_mul]; exact hHN i l x⟩, fun l φ h1 h2 h3 ↦ ?_⟩
    rw [hHw i l φ h1 h2 h3]
    congr 1
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hHe i l] with x hx
    rw [hx]
  have hWm : ∀ i j, Measurable (W i j) := fun i j ↦ by
    have := measurable_fderiv_apply_const ℝ V (e i)
    simp only [W]
    fun_prop
  have hWb : ∀ i j x, |W i j x| ≤ KV := fun i j x ↦ by
    refine (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (fderiv ℝ V x (e i)) j).trans ?_
    refine ((fderiv ℝ V x).le_opNorm _).trans ?_
    simpa [e] using norm_fderiv_le_of_lipschitz ℝ hV
  have hWe : ∀ i j, ∀ᵐ x, W i j x + W j i x = 2 * (z i x * z j x) := fun i j ↦ by
    filter_upwards [hE.exact] with x hx
    have := hx i j
    rw [defect] at this
    simp only [W, z]
    linarith
  have hW : ∀ i j, ∃ h, BdSob N (W i j) h := fun i j ↦
    BdSob.grad_V hN hWm hWb (V := fun j x ↦ V x j)
      (fun i j ↦ Rigidity.PiolaSplit.lipschitz_hasWeakPartialDeriv isOpen_univ hV j i) hz hWe i j
  -- the points where everything holds
  let D : Set ℝ² := {q | DifferentiableAt ℝ F q ∧ DifferentiableAt ℝ V q ∧
    ∀ i j, W i j q + W j i q = 2 * (z i q * z j q)}
  have hDm : MeasurableSet D := by
    have h1 : MeasurableSet {q | ∀ i j, W i j q + W j i q = 2 * (z i q * z j q)} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
        ((hWm i j).add (hWm j i)) (((hz i).meas.mul (hz j).meas).const_mul 2)
    exact (measurableSet_of_differentiableAt ℝ F).inter
      ((measurableSet_of_differentiableAt ℝ V).inter h1)
  have hD : ∀ᵐ q, q ∈ D := by
    filter_upwards [hF.ae_differentiableAt, hV.ae_differentiableAt,
      ae_all_iff.2 fun i ↦ ae_all_iff.2 (hWe i)] with q h1 h2 h3 using ⟨h1, h2, h3⟩
  let z' : Fin 2 → ℝ² → ℝ := fun i ↦ D.indicator (z i)
  let W' : Fin 2 → Fin 2 → ℝ² → ℝ := fun i j ↦ D.indicator (W i j)
  have ind : ∀ g : ℝ² → ℝ, D.indicator g =ᵐ[volume] g := fun g ↦ by
    filter_upwards [hD] with q hq using indicator_of_mem hq g
  have indb : ∀ {g : ℝ² → ℝ}, (∃ K, ∀ x, |g x| ≤ K) → ∃ K, ∀ x, |D.indicator g x| ≤ K := by
    rintro g ⟨K, hK⟩
    refine ⟨K, fun x ↦ ?_⟩
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact hK x
    · rw [indicator_of_notMem hx, abs_zero]
      exact (abs_nonneg _).trans (hK x)
  have hz' : ∀ i, ∃ h, BdSob N (z' i) h := fun i ↦
    ⟨_, (hz i).congr ((hz i).meas.indicator hDm) (indb (hz i).bdd) (ind _)⟩
  have hW' : ∀ i j, ∃ h, BdSob N (W' i j) h := fun i j ↦ by
    obtain ⟨h, hh⟩ := hW i j
    exact ⟨h, hh.congr (hh.meas.indicator hDm) (indb hh.bdd) (ind _)⟩
  have heq : ∀ q i j, W' i j q + W' j i q = 2 * (z' i q * z' j q) := fun q i j ↦ by
    by_cases hq : q ∈ D
    · simp only [W', z', indicator_of_mem hq]
      exact hq.2.2 i j
    · simp [W', z', indicator_of_notMem hq]
  have hJ : ∀ q, 1 / 4 ≤ jac W' q := fun q ↦ jac_ge (heq q)
  have hJ0 : ∀ q, 0 < jac W' q := fun q ↦ by linarith [hJ q]
  -- the change of variables
  have hX : LipschitzWith (1 + KV) (chX V) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    have h1 := hV.dist_le_mul p q
    rw [dist_eq_norm, dist_eq_norm] at h1 ⊢
    have e1 : chX V p - chX V q = (1 / 2 : ℝ) • ((p - q) + (V p - V q)) := by
      simp only [chX]
      module
    rw [e1, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h2 := norm_add_le (p - q) (V p - V q)
    have h3 : 0 ≤ KV * ‖p - q‖ := by positivity
    push_cast
    linarith [norm_nonneg (p - q)]
  obtain ⟨Z, hZ⟩ := exists_lipschitz_inverse hX fun p q ↦ by
    have e1 : chX V q - chX V p = (1 / 2 : ℝ) • ((q - p) + (V q - V p)) := by
      simp only [chX]
      module
    rw [e1, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
    linarith [hE.mono p q]
  let X' : ℝ² → ℝ² →L[ℝ] ℝ² := fun q ↦ (1 / 2 : ℝ) • (.id ℝ ℝ² + fderiv ℝ V q)
  have hX' : ∀ q ∈ D, HasFDerivAt (chX V) (X' q) q := fun q hq ↦
    ((hasFDerivAt_id q).add hq.2.1.hasFDerivAt).const_smul (1 / 2 : ℝ)
  have hXe : ∀ q ∈ D, ∀ k j, X' q (e k) j = dX W' k j q := fun q hq k j ↦ by
    simp only [dX, W', indicator_of_mem hq]
    simp [X', W, kr, e, eq_comm]
  have hdet : ∀ q ∈ D, (X' q).det = jac W' q := fun q hq ↦ by
    rw [det_eq, hXe q hq, hXe q hq, hXe q hq, hXe q hq, jac]
    ring
  have hdet' : ∀ q ∈ D, |(X' q).det| = jac W' q := fun q hq ↦ by
    rw [hdet q hq, abs_of_pos (hJ0 q)]
  have hc : ∀ q ∈ D, ∀ l, jac W' q • e l = ∑ k, cofX W' l k q • X' q (e k) := fun q hq l ↦ by
    ext j
    have h1 := cof_dX (W := W') l j q
    rw [Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hXe q hq, h1]
    fin_cases l <;> fin_cases j <;> simp [kr, e]
  -- the map `U` and its gradient
  let U : ℝ² → ℝ³ := chY F V ∘ Z
  have hU : ∀ᵐ x, ∀ α l, fderiv ℝ U x (e l) α = dU W' z' α l (Z x) := by
    filter_upwards [hZ.ae_comp hD] with x hx α l
    set q := Z x
    have hY : HasFDerivAt (chY F V) _ q :=
      (incl.hasFDerivAt.comp q (((hasFDerivAt_id q).sub hx.2.1.hasFDerivAt).const_smul
        (1 / 2 : ℝ))).add (hx.1.hasFDerivAt.smul_const e3)
    have h1 := hZ.hasFDerivAt_comp (hX' q hx) hY (by rw [hdet q hx]; exact (hJ0 q).ne')
    rw [hZ.right] at h1
    have h2 : ∀ k, fderiv ℝ U x (X' q (e k)) α = dY W' z' k α q := fun k ↦ by
      rw [h1]
      simp only [dY, W', z', indicator_of_mem hx, W, z]
      fin_cases α <;> simp [incl, e3, kr, e, eq_comm, sub_eq_add_neg]
    have h3 := congrArg (fun v ↦ fderiv ℝ U x v α) (hc q hx l)
    simp only [map_smul, Fin.sum_univ_two, map_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      h2] at h3
    have h4 := (hJ0 q).ne'
    rw [dU, one_mul, one_mul, ← h3]
    field_simp
  -- its weak derivative
  have hA : ∀ α i j k, ∃ B, BdSob N (fun q ↦ dU W' z' α i q * cofX W' j k q) B := by
    intro α i j k
    obtain ⟨_, h1⟩ := sob_dU hN hW' hz' hJ α i
    obtain ⟨_, h2⟩ := sob_cof hN hW' j k
    exact ⟨_, h1.mul hN h2⟩
  choose B hB using hA
  choose C hC hCB using fun α i j k ↦ (hB α i j k).bdd'
  have hw := fun α i j ↦ hZ.weak_comp hN hN0 hDm hD hX' hdet' hJ0 (fun q hq l T ↦ by
    have := congrArg T (hc q hq l)
    simpa only [map_smul, map_sum, smul_eq_mul] using this) (hB α i j)
  let H' : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ := fun α i j x ↦
    (jac W' (Z x))⁻¹ * ∑ k, B α i j k k (Z x)
  let M : ℝ := ∑ α, ∑ i, ∑ j, ∑ k, 4 * C α i j k
  have p : ∀ α i j k, 0 ≤ 4 * C α i j k := fun α i j k ↦ by linarith [hC α i j k]
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ p _ _ _ _
  have hH' : ∀ α i j x, |H' α i j x| ≤ M * N (Z x) := fun α i j x ↦ by
    have h1 : |(jac W' (Z x))⁻¹| ≤ 4 := by
      rw [abs_of_pos (inv_pos.2 (hJ0 _))]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [hJ (Z x)])
    have h2 : |∑ k, B α i j k k (Z x)| ≤ ∑ k, C α i j k * N (Z x) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hCB α i j k k _)
    have h3 : ∑ k, 4 * C α i j k ≤ M := by
      refine (Finset.single_le_sum (f := fun j ↦ ∑ k, 4 * C α i j k)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ p _ _ _ _) (Finset.mem_univ j)).trans ?_
      refine (Finset.single_le_sum (f := fun i ↦ ∑ j, ∑ k, 4 * C α i j k) (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ p _ _ _ _)
          (Finset.mem_univ i)).trans ?_
      exact Finset.single_le_sum (f := fun α ↦ ∑ i, ∑ j, ∑ k, 4 * C α i j k) (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          p _ _ _ _) (Finset.mem_univ α)
    rw [abs_mul]
    calc _ ≤ 4 * ∑ k, C α i j k * N (Z x) := by gcongr
      _ = (∑ k, 4 * C α i j k) * N (Z x) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (hN0 _)
  obtain ⟨hj, hhj⟩ := sob_jac hN hW'
  obtain ⟨Mj, hMj⟩ := hhj.bdd
  have hNZ := hZ.locInt_comp hN hDm hD hX' hdet' hhj.meas hMj
  have hZm : Measurable Z := hZ.lip'.continuous.measurable
  -- the weak `L²` bound for `N`
  have hNw : ∀ s, 0 < s →
      volume (cell ∩ {q | s < N q}) ≤ ENNReal.ofReal (4 * C₀ / s ^ 2) := fun s hs ↦ by
    have h1 := hC₀ (s / 2) (by positivity)
    set S := {q : ℝ² | (∀ i, q i ∈ Ioo (0 : ℝ) 1) ∧ s / 2 < √(∑ i, ∑ j, H₀ i j q ^ 2)}
    have hS : volume S ≠ ∞ := by
      have h2 : S ⊆ cell := fun q hq ↦ hq.1
      exact ((measure_mono h2).trans_lt (by rw [volume_cell]; exact ENNReal.one_lt_top)).ne
    have h2 : volume (cell ∩ {q | s < N q}) ≤ volume S := by
      refine measure_mono_ae ?_
      filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hHe i)] with q hq hq'
      refine ⟨hq'.1, ?_⟩
      have h3 : s < N q := hq'.2
      simp only [hq]
      refine Real.lt_sqrt_of_sq_lt ?_
      have h4 : N q ^ 2 ≤ 4 * ∑ i, ∑ j, H i j q ^ 2 := by
        simp only [N, Fin.sum_univ_two]
        rw [← sq_abs (H 0 0 q), ← sq_abs (H 0 1 q), ← sq_abs (H 1 0 q), ← sq_abs (H 1 1 q)]
        nlinarith [sq_nonneg (|H 0 0 q| - |H 0 1 q|), sq_nonneg (|H 0 0 q| - |H 1 0 q|),
          sq_nonneg (|H 0 0 q| - |H 1 1 q|), sq_nonneg (|H 0 1 q| - |H 1 0 q|),
          sq_nonneg (|H 0 1 q| - |H 1 1 q|), sq_nonneg (|H 1 0 q| - |H 1 1 q|)]
      nlinarith
    refine h2.trans ?_
    rw [← ENNReal.ofReal_toReal hS]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity)]
    change (s / 2) ^ 2 * (volume S).toReal ≤ C₀ at h1
    linarith
  have hNp : ∀ i : Fin 2, ∀ᵐ x, N (x + EuclideanSpace.single i 1) = N x := fun i ↦ by
    have h1 : ∀ a b, ∀ᵐ x, H a b (x + e i) = H a b x := fun a b ↦
      ae_periodic_of_hasWeakPartialDeriv (hHl' a b) ((hz a).weak b) fun x ↦ by
        simp only [z]
        rw [← fderiv_comp_add_right]
        simp only [hE.per_F]
    filter_upwards [ae_all_iff.2 fun a ↦ ae_all_iff.2 (h1 a)] with x hx
    simp only [N]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [← hx a b]
  obtain ⟨C₁, hC₁⟩ := weakL2_comp hZ hNm hNp hNw
  refine ⟨U, ?_, ?_, ?_, H', fun α i j ↦ ?_, fun α i j φ h1 h2 h3 ↦ ?_, ?_⟩
  · have hY : ∃ K, LipschitzWith K (chY F V) := by
      have h1 := (lipschitzWith_smul (1 / 2 : ℝ)).comp (LipschitzWith.id.sub hV)
      have h2 := (LipschitzWith.of_dist_le_mul (K := KF * ‖e3‖₊) (f := fun q ↦ F q • e3)
        fun p q ↦ by
          rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
          have := mul_le_mul_of_nonneg_right (hF.dist_le_mul p q) (norm_nonneg e3)
          push_cast
          linarith)
      exact ⟨_, (incl.lipschitzWith.comp h1).add h2⟩
    obtain ⟨K, hK⟩ := hY
    exact ⟨_, hK.comp hZ.lip'⟩
  · intro x i
    have h1 : chX V (Z x + e i) = x + e i := by
      conv_rhs => rw [← hZ.right x]
      simp only [chX, hE.per_V, one_smul]
      module
    have h2 : Z (x + e i) = Z x + e i := by rw [← h1, hZ.left]
    simp only [U, Function.comp_apply, h2, chY, hE.per_V, hE.per_F, one_smul,
      add_sub_add_right_eq_sub]
  · filter_upwards [hU] with x hx i j
    simp only [hx]
    exact dU_dU (heq (Z x)) i j
  · refine (hNZ.smul M).mono ?_ (.of_forall fun x ↦ ?_)
    · have h1 := fun k ↦ ((hB α i j k).meas' k).comp hZm
      have h2 := (hhj.meas.comp hZm).inv
      exact (h2.mul (Finset.measurable_sum _ fun k _ ↦ h1 k)).aestronglyMeasurable
    · exact (hH' α i j x).trans (le_abs_self _)
  · refine Eq.trans ?_ (hw α i j φ h1 h2 h3)
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hU] with x hx
    rw [hx]
  · refine ⟨max (C₁ * (4 * M + 1) ^ 2) 0, fun t ht ↦ ?_⟩
    have hM1 : 0 < 4 * M + 1 := by positivity
    have h1 := hC₁ (t / (4 * M + 1)) (by positivity)
    have h2 : {x : ℝ² | (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧ t < √(∑ α, ∑ i, ∑ j, H' α i j x ^ 2)} ⊆
        cell ∩ {x | t / (4 * M + 1) < N (Z x)} := by
      rintro x ⟨hx, hx'⟩
      refine ⟨hx, ?_⟩
      have h3 : √(∑ α, ∑ i, ∑ j, H' α i j x ^ 2) ≤ 4 * (M * N (Z x)) := by
        have h4 : 0 ≤ M * N (Z x) := mul_nonneg hM (hN0 _)
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        calc _ ≤ ∑ _α : Fin 3, ∑ _i : Fin 2, ∑ _j : Fin 2, (M * N (Z x)) ^ 2 := by
              refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun i _ ↦
                Finset.sum_le_sum fun j _ ↦ ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hH' α i j x) 2
          _ ≤ _ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              nlinarith [sq_nonneg (M * N (Z x))]
      change t / (4 * M + 1) < N (Z x)
      rw [div_lt_iff₀ hM1]
      linarith [hN0 (Z x)]
    have h3 : volume.real {x : ℝ² | (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧
        t < √(∑ α, ∑ i, ∑ j, H' α i j x ^ 2)} ≤ max (C₁ / (t / (4 * M + 1)) ^ 2) 0 := by
      rw [← ENNReal.toReal_ofReal']
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono h2).trans h1)
    calc _ ≤ t ^ 2 * max (C₁ / (t / (4 * M + 1)) ^ 2) 0 := by gcongr
      _ = _ := by
        rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
        congr 1
        field_simp

theorem periodicIsometry_of_solution (h : VonKarmanSolution) : PeriodicIsometry := by
  obtain ⟨U, ⟨K, hK⟩, hper, hiso, H, hH, hw, C, hC⟩ := exists_isometry h
  refine ⟨U, ⟨K, hK⟩, hper, hiso.mono fun x hx ↦ isometry_iff.2 hx, fun α ↦
    ⟨fun x ↦ .of fun i j ↦ H α i j x, hH α, fun i j φ h1 h2 h3 ↦ ?_, C, fun t ht ↦ ?_⟩⟩
  · refine Eq.trans ?_ (hw α i j φ h1 h2 h3)
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hK.ae_differentiableAt] with x hx
    have h4 := ((EuclideanSpace.proj (𝕜 := ℝ) α : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x
      hx.hasFDerivAt).fderiv
    exact congrArg (· * _) (congrArg (fun L ↦ L (e i)) h4)
  · refine le_trans ?_ (hC t ht)
    gcongr
    · refine ((measure_mono fun x hx ↦ ?_).trans_lt
        (volume_cell.trans_lt ENNReal.one_lt_top)).ne
      exact hx.1
    · exact Finset.single_le_sum (f := fun α ↦ ∑ i, ∑ j, H α i j _ ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ α)

end Confinement
