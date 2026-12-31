/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Reduction.Diffeo
import Confinement.Reduction.Hessian
import Confinement.Reduction.MollifyBasic
import Confinement.Tools.Index
import Sobolev.LipschitzWeak

/-!
# Smooth periodic pairs

[CM], Lemma 2.2. The mollification at scale `σ` of a solution `(F, V)` of the von Kármán equation,
with `F` and `V(q) - α q` periodic. All estimates in [CM], Section 2, are obtained from the pair
`(f, v)` in `IsExactPair.exists_smooth_pair` by smooth changes of variables. For the solution in
Theorem 1.3 we have `α = 1` (`exists_smooth_pair`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The squared second derivatives of the pair. -/
noncomputable def hessSq (f : ℝ² → ℝ) (v : ℝ² → ℝ²) (q : ℝ²) : ℝ :=
  (∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) q (e i) (e j) ^ 2) +
    ∑ i, ∑ j, ∑ k, fderiv ℝ (fderiv ℝ v) q (e i) (e j) k ^ 2

/-- A Lipschitz pair with defect zero, such that `F` and `V(q) - α q` are `ℤ²`-periodic, and with
Hessian of `F` in weak `L²`. -/
structure IsExactPair (α : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) : Prop where
  lip_F : ∃ K, LipschitzWith K F
  lip_V : ∃ K, LipschitzWith K V
  exact : ∀ᵐ q, ∀ i j, defect F V q i j = 0
  per_F : ∀ q i, F (q + e i) = F q
  per_V : ∀ q i, V (q + e i) = V q + α • e i
  hess : HasWeakL2Hessian F 1

/-- A smooth pair, such that `f` and `v(q) - α q` are `ℤ²`-periodic, with bounds uniform in `σ`: it
is short, the defect is of order `σ` in `L²`, and the second derivatives are of order
`(1 + log (1/σ))^{1/2}` in `L²` and `1/σ` in `L^∞`. -/
structure IsSmoothPair (C σ α : ℝ) (f : ℝ² → ℝ) (v : ℝ² → ℝ²) : Prop where
  smooth_f : ContDiff ℝ ∞ f
  smooth_v : ContDiff ℝ ∞ v
  bdd_f : ∀ q, |f q| ≤ C
  bdd_v : ∀ q, ‖v q - α • q‖ ≤ C
  per_f : ∀ q i, f (q + e i) = f q
  per_v : ∀ q i, v (q + e i) = v q + α • e i
  grad_f : ∀ q, ‖fderiv ℝ f q‖ ≤ C
  grad_v : ∀ q, ‖fderiv ℝ v q‖ ≤ C
  short : ∀ q d, fderiv ℝ f q d ^ 2 ≤ ⟪fderiv ℝ v q d, d⟫
  defect_le : ∫⁻ q in cell, ENNReal.ofReal (∑ i, ∑ j, defect f v q i j ^ 2) ≤
    ENNReal.ofReal (C * σ ^ 2)
  hess_le : ∫⁻ q in cell, ENNReal.ofReal (hessSq f v q) ≤
    ENNReal.ofReal (C * (1 + Real.log (1 / σ)))
  hess_sup : ∀ q, hessSq f v q ≤ C / σ ^ 2

/-- In every disk of radius `σ` the gradient of `F` is within `η` of a constant. -/
def SmallOsc (F : ℝ² → ℝ) (η σ : ℝ) : Prop :=
  ∀ q, ∃ c : Fin 2 → ℝ, ∀ᵐ x, x ∈ Metric.ball q σ → ∀ i, |fderiv ℝ F x (e i) - c i| ≤ η

/-- The data on which the construction is based, by components: `ζᵢ = ∂ᵢF`, `Wᵢⱼ = ∂ᵢVⱼ`. -/
private structure Data (F : ℝ² → ℝ) (V : Fin 2 → ℝ² → ℝ) (ζ : Fin 2 → ℝ² → ℝ)
    (W : Fin 2 → Fin 2 → ℝ² → ℝ) (K A α : ℝ) : Prop where
  cF : Continuous F
  cV : ∀ j, Continuous (V j)
  wF : ∀ i, DeGiorgi.HasWeakPartialDeriv i (ζ i) F univ
  wV : ∀ i j, DeGiorgi.HasWeakPartialDeriv i (W i j) (V j) univ
  osc : ∀ i, WeakOsc (ζ i) K A
  mW : ∀ i j, Measurable (W i j)
  bW : ∀ i j x, |W i j x| ≤ K
  eq : ∀ i j, ∀ᵐ x, W i j x + W j i x = 2 * (ζ i x * ζ j x)
  bF : ∀ x, |F x| ≤ K
  bV : ∀ j x, |V j x - α * x j| ≤ K
  pF : ∀ x i, F (x + e i) = F x
  pV : ∀ j x i, V j (x + e i) = V j x + α * e i j

private lemma exists_data {α : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} (h : IsExactPair α F V) :
    ∃ K A, Data F (fun j x ↦ V x j) (fun i q ↦ fderiv ℝ F q (e i))
      (fun i j q ↦ fderiv ℝ (fun x ↦ V x j) q (e i)) K A α ∧
      ∀ᵐ q, ∀ i j, fderiv ℝ (fun x ↦ V x j) q (e i) = fderiv ℝ V q (e i) j := by
  obtain ⟨⟨KF, hF⟩, ⟨KV, hV⟩, heq, hpF, hpV, hH⟩ := h
  obtain ⟨K, A, hosc⟩ := weakOsc_of_hessian ⟨KF, hF⟩ hpF hH
  have hVj : ∀ j, LipschitzWith KV fun x ↦ V x j := fun j ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ (hV.dist_le_mul x y).trans' ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact PiLp.norm_apply_le (V x - V y) j
  obtain ⟨CF, hCF, hbF⟩ := exists_bound_of_periodic hF.continuous hpF
  obtain ⟨CV, hCV, hbV⟩ := exists_bound_of_periodic (g := fun q ↦ V q - α • q)
    (hV.continuous.sub (continuous_const_smul α)) fun q i ↦ by rw [hpV, smul_add]; abel
  have hA := (hosc 0).C_nonneg
  have hK := (hosc 0).K_pos
  set K' := K + KV + CF + CV
  have hKV : (0 : ℝ) ≤ KV := KV.2
  have h1 : ∀ᵐ q, ∀ i j, fderiv ℝ (fun x ↦ V x j) q (e i) = fderiv ℝ V q (e i) j := by
    filter_upwards [hV.ae_differentiableAt] with x hd i j
    have := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    exact congrArg (fun L ↦ L (e i)) this
  refine ⟨K', A, ⟨hF.continuous, fun j ↦ (hVj j).continuous,
    fun i ↦ Sobolev.LipschitzWith.hasWeakPartialDeriv_fderiv hF isOpen_univ i,
    fun i j ↦ Sobolev.LipschitzWith.hasWeakPartialDeriv_fderiv (hVj j) isOpen_univ i,
    fun i ↦ ⟨(hosc i).meas, fun x ↦ ((hosc i).bdd x).trans (by linarith), by positivity,
      hA, (hosc i).osc⟩,
    fun i j ↦ measurable_fderiv_apply_const ℝ _ (e i),
    fun i j x ↦ (Sobolev.LipschitzWith.abs_fderiv_single_le (hVj j) x i).trans (by linarith),
    fun i j ↦ ?_, fun x ↦ (hbF x).trans (by linarith),
    fun j x ↦ ((PiLp.norm_apply_le (V x - α • x) j).trans (hbV x)).trans (by linarith),
    hpF, fun j x i ↦ by simp [hpV x i]⟩, h1⟩
  filter_upwards [heq, h1] with x hx hd
  rw [hd, hd]
  have h2 := hx i j
  rw [defect] at h2
  linarith

namespace Data

variable {F : ℝ² → ℝ} {V ζ : Fin 2 → ℝ² → ℝ} {W : Fin 2 → Fin 2 → ℝ² → ℝ} {K A α σ : ℝ}

private noncomputable def vec (V : Fin 2 → ℝ² → ℝ) (σ : ℝ) (q : ℝ²) : ℝ² :=
  WithLp.toLp 2 fun j ↦ mol σ (V j) q

private lemma smooth_vec (h : Data F V ζ W K A α) (hσ : 0 < σ) : ContDiff ℝ ∞ (vec V σ) := by
  rw [contDiff_euclidean]
  exact fun j ↦ contDiff_mol hσ (h.cV j).locallyIntegrable

private lemma smooth_mol (h : Data F V ζ W K A α) (hσ : 0 < σ) : ContDiff ℝ ∞ (mol σ F) :=
  contDiff_mol hσ h.cF.locallyIntegrable

private lemma pd_f (h : Data F V ζ W K A α) (hσ : 0 < σ) (q : ℝ²) (i : Fin 2) :
    fderiv ℝ (mol σ F) q (e i) = mol σ (ζ i) q :=
  pd_mol hσ h.cF.locallyIntegrable (h.wF i) q

private lemma pd_v (h : Data F V ζ W K A α) (hσ : 0 < σ) (q : ℝ²) (i j : Fin 2) :
    fderiv ℝ (vec V σ) q (e i) j = mol σ (W i j) q := by
  have hd := ((h.smooth_vec hσ).differentiable (by simp) q).hasFDerivAt
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp q hd).fderiv
  rw [← pd_mol hσ (h.cV j).locallyIntegrable (h.wV i j) q]
  exact (congrArg (fun L ↦ L (e i)) h1).symm

private lemma bdd_mul (h : Data F V ζ W K A α) (i j : Fin 2) (x : ℝ²) :
    |ζ i x * ζ j x| ≤ K ^ 2 := ((h.osc i).mul (h.osc j)).bdd x

/-- The symmetrized gradient of the mollified field. -/
private lemma sym_v (h : Data F V ζ W K A α) (hσ : 0 < σ) (q : ℝ²) (i j : Fin 2) :
    mol σ (W i j) q + mol σ (W j i) q = 2 * mol σ (fun x ↦ ζ i x * ζ j x) q := by
  have h1 := mol_combination hσ (h.mW i j) (h.bW i j) (h.mW j i) (h.bW j i) 1 1 q
  have h2 := mol_combination hσ ((h.osc i).mul (h.osc j)).meas (h.bdd_mul i j)
    ((h.osc i).mul (h.osc j)).meas (h.bdd_mul i j) 2 0 q
  have h3 : (fun x ↦ 1 * W i j x + 1 * W j i x) =ᵐ[volume]
      fun x ↦ 2 * (ζ i x * ζ j x) + 0 * (ζ i x * ζ j x) := by
    filter_upwards [h.eq i j] with x hx
    simp only [one_mul, zero_mul, add_zero, hx]
  rw [mol_congr_ae h3, h2] at h1
  linarith

private lemma defect_eq (h : Data F V ζ W K A α) (hσ : 0 < σ) (q : ℝ²) (i j : Fin 2) :
    defect (mol σ F) (vec V σ) q i j =
      mol σ (fun x ↦ ζ i x * ζ j x) q - mol σ (ζ i) q * mol σ (ζ j) q := by
  rw [defect, h.pd_v hσ, h.pd_v hσ, h.sym_v hσ, h.pd_f hσ, h.pd_f hσ]
  ring

private lemma short (h : Data F V ζ W K A α) (hσ : 0 < σ) (q d : ℝ²) :
    fderiv ℝ (mol σ F) q d ^ 2 ≤ ⟪fderiv ℝ (vec V σ) q d, d⟫ := by
  have hd : d = d 0 • e 0 + d 1 • e 1 := by ext i; fin_cases i <;> simp [e]
  have hK := (h.osc 0).K_pos
  have m0 := (h.osc 0).meas
  have m1 := (h.osc 1).meas
  have b0 := (h.osc 0).bdd
  have b1 := (h.osc 1).bdd
  have h1 : fderiv ℝ (mol σ F) q d = mol σ (fun x ↦ d 0 * ζ 0 x + d 1 * ζ 1 x) q := by
    rw [mol_combination hσ m0 b0 m1 b1, ← h.pd_f hσ, ← h.pd_f hσ]
    conv_lhs => rw [hd, map_add, map_smul, map_smul]
    rfl
  have h2 : ⟪fderiv ℝ (vec V σ) q d, d⟫ = d 0 ^ 2 * mol σ (W 0 0) q +
      d 0 * d 1 * (mol σ (W 0 1) q + mol σ (W 1 0) q) + d 1 ^ 2 * mol σ (W 1 1) q := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have h3 : ∀ j, fderiv ℝ (vec V σ) q d j = d 0 * mol σ (W 0 j) q + d 1 * mol σ (W 1 j) q := by
      intro j
      rw [← h.pd_v hσ, ← h.pd_v hσ]
      conv_lhs => rw [hd, map_add, map_smul, map_smul]
      rfl
    rw [h3, h3]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have h00 := h.sym_v hσ q 0 0
  have h11 := h.sym_v hσ q 1 1
  have hb : ∀ x, |d 0 * ζ 0 x + d 1 * ζ 1 x| ≤ |d 0| * K + |d 1| * K := fun x ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    · exact b0 x
    · exact b1 x
  have h4 := sq_mol_le hσ (by fun_prop) hb q
  have h5 : (fun x ↦ (d 0 * ζ 0 x + d 1 * ζ 1 x) ^ 2) = fun x ↦ 1 *
      (d 0 ^ 2 * (ζ 0 x * ζ 0 x) + 2 * d 0 * d 1 * (ζ 0 x * ζ 1 x)) +
        d 1 ^ 2 * (ζ 1 x * ζ 1 x) := by
    ext x; ring
  have hb2 : ∀ x, |d 0 ^ 2 * (ζ 0 x * ζ 0 x) + 2 * d 0 * d 1 * (ζ 0 x * ζ 1 x)| ≤
      |d 0 ^ 2| * K ^ 2 + |2 * d 0 * d 1| * K ^ 2 + K ^ 2 := fun x ↦ by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (d 0 ^ 2), abs_mul (2 * d 0 * d 1)]
    have := h.bdd_mul 0 0 x
    have := h.bdd_mul 0 1 x
    have : |d 0 ^ 2| * |ζ 0 x * ζ 0 x| ≤ |d 0 ^ 2| * K ^ 2 := by gcongr
    have : |2 * d 0 * d 1| * |ζ 0 x * ζ 1 x| ≤ |2 * d 0 * d 1| * K ^ 2 := by gcongr
    nlinarith [sq_nonneg K]
  have hb3 : ∀ x, |ζ 1 x * ζ 1 x| ≤ |d 0 ^ 2| * K ^ 2 + |2 * d 0 * d 1| * K ^ 2 + K ^ 2 :=
    fun x ↦ (h.bdd_mul 1 1 x).trans (by
      have : 0 ≤ |d 0 ^ 2| * K ^ 2 := by positivity
      have : 0 ≤ |2 * d 0 * d 1| * K ^ 2 := by positivity
      linarith)
  rw [h5, mol_combination hσ (by fun_prop) hb2 (by fun_prop) hb3,
    mol_combination hσ (by fun_prop) (h.bdd_mul 0 0) (by fun_prop) (h.bdd_mul 0 1)] at h4
  rw [h1, h2, h.sym_v hσ]
  refine h4.trans (le_of_eq ?_)
  linear_combination (-(d 0 ^ 2) / 2) * h00 + (-(d 1 ^ 2) / 2) * h11

end Data

/-! ### Second derivatives -/

lemma fderiv_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ² → E} (hg : ContDiff ℝ ∞ g) (q a b : ℝ²) :
    fderiv ℝ (fderiv ℝ g) q a b = fderiv ℝ (fun y ↦ fderiv ℝ g y b) q a := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ g) q :=
    ((hg.fderiv_right (m := 1) (by simp)).differentiable (by simp)) q
  rw [fderiv_clm_apply h1 (differentiableAt_const b)]
  simp

namespace Data

variable {F : ℝ² → ℝ} {V ζ : Fin 2 → ℝ² → ℝ} {W : Fin 2 → Fin 2 → ℝ² → ℝ} {K A α σ : ℝ}

private lemma hess_f (h : Data F V ζ W K A α) (hσ : 0 < σ) (q : ℝ²) (i j : Fin 2) :
    fderiv ℝ (fderiv ℝ (mol σ F)) q (e i) (e j) = fderiv ℝ (mol σ (ζ j)) q (e i) := by
  rw [fderiv_fderiv_apply (h.smooth_mol hσ), funext fun y ↦ h.pd_f hσ y j]

/-- The second derivatives of the vector field, in terms of those of the products. -/
private lemma hess_v (h : Data F V ζ W K A α) (hσ : 0 < σ) (q : ℝ²) (i j k : Fin 2) :
    fderiv ℝ (fderiv ℝ (vec V σ)) q (e i) (e j) k =
      fderiv ℝ (mol σ fun x ↦ ζ j x * ζ k x) q (e i) +
      fderiv ℝ (mol σ fun x ↦ ζ i x * ζ k x) q (e j) -
      fderiv ℝ (mol σ fun x ↦ ζ i x * ζ j x) q (e k) := by
  have hs := h.smooth_vec hσ
  have hW : ∀ i j, LocallyIntegrable (W i j) := fun i j ↦
    (locallyIntegrable_const K).mono (h.mW i j).aestronglyMeasurable
      (.of_forall fun x ↦ (h.bW i j x).trans (le_abs_self K))
  have hdW : ∀ i j, DifferentiableAt ℝ (mol σ (W i j)) q := fun i j ↦
    (contDiff_mol hσ (hW i j)).differentiable (by simp) q
  have h1 : ∀ i j k : Fin 2, fderiv ℝ (fderiv ℝ (vec V σ)) q (e i) (e j) k =
      fderiv ℝ (mol σ (W j k)) q (e i) := by
    intro i j k
    have hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (vec V σ) y (e j)) q :=
      (((hs.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable
        (by simp)) q
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
    rw [fderiv_fderiv_apply hs, ← funext fun y ↦ h.pd_v hσ y j k]
    exact (congrArg (fun L ↦ L (e i)) h2).symm
  have hsym : ∀ i j k : Fin 2, fderiv ℝ (fderiv ℝ (vec V σ)) q (e i) (e j) k =
      fderiv ℝ (fderiv ℝ (vec V σ)) q (e j) (e i) k := fun i j k ↦ by
    rw [(hs.contDiffAt.isSymmSndFDerivAt (by simp)).eq]
  have hS : ∀ i j k : Fin 2, fderiv ℝ (mol σ (W j k)) q (e i) + fderiv ℝ (mol σ (W k j)) q (e i) =
      2 * fderiv ℝ (mol σ fun x ↦ ζ j x * ζ k x) q (e i) := by
    intro i j k
    have hd : DifferentiableAt ℝ (mol σ fun x ↦ ζ j x * ζ k x) q :=
      (contDiff_mol hσ ((h.osc j).mul (h.osc k)).locallyIntegrable).differentiable (by simp) q
    have h3 : fderiv ℝ (fun y ↦ mol σ (W j k) y + mol σ (W k j) y) q (e i) =
        fderiv ℝ (fun y ↦ 2 * mol σ (fun x ↦ ζ j x * ζ k x) y) q (e i) := by
      rw [funext fun y ↦ h.sym_v hσ y j k]
    rw [fderiv_fun_add (hdW j k) (hdW k j), fderiv_const_mul hd] at h3
    simpa using h3
  have t1 := hS i j k
  have t2 := hS j i k
  have t3 := hS k i j
  rw [← h1, ← h1] at t1 t2 t3
  linarith [hsym i j k, hsym i k j, hsym j k i]

end Data

/-! ### Integration over the cell -/

private def Bd (w : ℝ → ℝ) (G : ℝ → ℝ² → ℝ) : Prop :=
  (∀ σ, 0 < σ → Measurable (G σ)) ∧ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    ∫⁻ q in cell, ENNReal.ofReal (G σ q) ≤ c * ENNReal.ofReal (w σ)

private lemma Bd.add {w : ℝ → ℝ} {G G' : ℝ → ℝ² → ℝ} (h : Bd w G) (h' : Bd w G') :
    Bd w fun σ q ↦ G σ q + G' σ q := by
  obtain ⟨m, c, hc, h⟩ := h
  obtain ⟨m', c', hc', h'⟩ := h'
  refine ⟨fun σ hσ ↦ (m σ hσ).add (m' σ hσ), c + c', by finiteness, fun σ hσ hσ1 ↦ ?_⟩
  refine (lintegral_mono fun q ↦ ENNReal.ofReal_add_le).trans ?_
  rw [lintegral_add_left (m σ hσ).ennreal_ofReal, add_mul]
  exact add_le_add (h σ hσ hσ1) (h' σ hσ hσ1)

private lemma Bd.sum {w : ℝ → ℝ} {G : Fin 2 → ℝ → ℝ² → ℝ} (h : ∀ i, Bd w (G i)) :
    Bd w fun σ q ↦ ∑ i, G i σ q := by
  simp_rw [Fin.sum_univ_two]
  exact (h 0).add (h 1)

private lemma Bd.const_mul {w : ℝ → ℝ} {G : ℝ → ℝ² → ℝ} (h : Bd w G) {k : ℝ} (hk : 0 ≤ k) :
    Bd w fun σ q ↦ k * G σ q := by
  obtain ⟨m, c, hc, h⟩ := h
  refine ⟨fun σ hσ ↦ (m σ hσ).const_mul k, ENNReal.ofReal k * c, by finiteness,
    fun σ hσ hσ1 ↦ ?_⟩
  simp_rw [ENNReal.ofReal_mul hk]
  rw [lintegral_const_mul _ (m σ hσ).ennreal_ofReal, mul_assoc]
  gcongr
  exact h σ hσ hσ1

private lemma Bd.pd {g : ℝ² → ℝ} {K A : ℝ} (hg : WeakOsc g K A) (i : Fin 2) :
    Bd (fun σ ↦ 1 + Real.log (1 / σ)) fun σ q ↦ fderiv ℝ (mol σ g) q (e i) ^ 2 :=
  ⟨fun _ _ ↦ (measurable_fderiv_apply_const ℝ _ (e i)).pow_const 2, hg.lintegral_pd_mol_sq_le i⟩

namespace Data

variable {F : ℝ² → ℝ} {V ζ : Fin 2 → ℝ² → ℝ} {W : Fin 2 → Fin 2 → ℝ² → ℝ} {K A α : ℝ}

private lemma bd_defect (h : Data F V ζ W K A α) : Bd (fun σ ↦ σ ^ 2) fun σ q ↦
    ∑ i, ∑ j, (mol σ (fun x ↦ ζ i x * ζ j x) q - mol σ (ζ i) q * mol σ (ζ j) q) ^ 2 := by
  refine Bd.sum fun i ↦ Bd.sum fun j ↦ ⟨fun σ hσ ↦ ?_, (h.osc i).lintegral_cov_sq_le (h.osc j)⟩
  have h1 := (contDiff_mol hσ ((h.osc i).mul (h.osc j)).locallyIntegrable).continuous.measurable
  have h2 := (contDiff_mol hσ (h.osc i).locallyIntegrable).continuous.measurable
  have h3 := (contDiff_mol hσ (h.osc j).locallyIntegrable).continuous.measurable
  exact (h1.sub (h2.mul h3)).pow_const 2

private lemma bd_hess (h : Data F V ζ W K A α) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    ∫⁻ q in cell, ENNReal.ofReal (hessSq (mol σ F) (vec V σ) q) ≤
      c * ENNReal.ofReal (1 + Real.log (1 / σ)) := by
  have h1 : Bd (fun σ ↦ 1 + Real.log (1 / σ)) fun σ q ↦
      ∑ i, ∑ j, fderiv ℝ (mol σ (ζ j)) q (e i) ^ 2 :=
    Bd.sum fun i ↦ Bd.sum fun j ↦ Bd.pd (h.osc j) i
  have h2 : Bd (fun σ ↦ 1 + Real.log (1 / σ)) fun σ q ↦
      ∑ i, ∑ j, ∑ k, 3 * (fderiv ℝ (mol σ fun x ↦ ζ j x * ζ k x) q (e i) ^ 2 +
        fderiv ℝ (mol σ fun x ↦ ζ i x * ζ k x) q (e j) ^ 2 +
        fderiv ℝ (mol σ fun x ↦ ζ i x * ζ j x) q (e k) ^ 2) :=
    Bd.sum fun i ↦ Bd.sum fun j ↦ Bd.sum fun k ↦ Bd.const_mul
      (((Bd.pd ((h.osc j).mul (h.osc k)) i).add (Bd.pd ((h.osc i).mul (h.osc k)) j)).add
        (Bd.pd ((h.osc i).mul (h.osc j)) k)) (by norm_num)
  obtain ⟨-, c, hc, h3⟩ := h1.add h2
  refine ⟨c, hc, fun σ hσ hσ1 ↦ (lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal ?_).trans
    (h3 σ hσ hσ1)⟩
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [h.hess_f hσ]
  · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    rw [h.hess_v hσ]
    set a := fderiv ℝ (mol σ fun x ↦ ζ j x * ζ k x) q (e i)
    set b := fderiv ℝ (mol σ fun x ↦ ζ i x * ζ k x) q (e j)
    set c := fderiv ℝ (mol σ fun x ↦ ζ i x * ζ j x) q (e k)
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]

end Data

private lemma le_ofReal {c : ℝ≥0∞} (hc : c ≠ ⊤) {C w : ℝ} (hC : c.toReal ≤ C) (hw : 0 ≤ w) :
    c * ENNReal.ofReal w ≤ ENNReal.ofReal (C * w) := by
  rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by gcongr)

/-- The gradient of a mollification at scale `σ` is of order `1/σ`. -/
private lemma exists_pd_mol_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : ℝ² → ℝ) (K σ : ℝ), Measurable g →
    (∀ x, |g x| ≤ K) → 0 < σ → ∀ q i, fderiv ℝ (mol σ g) q (e i) ^ 2 ≤ B * K ^ 2 / σ ^ 2 := by
  set I : Fin 2 → ℝ := fun i ↦ ∫ y, |fderiv ℝ eta y (e i)|
  have hI : ∀ i, 0 ≤ I i := fun i ↦ integral_nonneg fun y ↦ abs_nonneg _
  refine ⟨(I 0 + I 1) ^ 2, by positivity, fun g K σ hgm hg hσ q i ↦ ?_⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (hg 0)
  have hgl : LocallyIntegrable g := (locallyIntegrable_const K).mono hgm.aestronglyMeasurable
    (.of_forall fun x ↦ (hg x).trans (le_abs_self K))
  have hi : Integrable fun y ↦ |fderiv ℝ eta y (e i)| :=
    ((continuous_pd_eta i).integrable_of_hasCompactSupport (hasCompactSupport_pd_eta i)).abs
  have h1 : |∫ y, fderiv ℝ eta y (e i) * g (q - σ • y)| ≤ I i * K := by
    rw [← integral_mul_const, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.mul_const K) (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)
  have h2 : I i ≤ I 0 + I 1 := by
    revert i
    exact Fin.forall_fin_two.2 ⟨fun _ _ ↦ by linarith [hI 1], fun _ _ ↦ by linarith [hI 0]⟩
  have h3 : |∫ y, fderiv ℝ eta y (e i) * g (q - σ • y)| ≤ (I 0 + I 1) * K := h1.trans (by gcongr)
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs, mul_pow] at h4
  rw [e, pd_mol_eq' hσ hgl i q, mul_pow, inv_pow, inv_mul_eq_div]
  gcongr

private lemma Data.hess_sup {F : ℝ² → ℝ} {V ζ : Fin 2 → ℝ² → ℝ}
    {W : Fin 2 → Fin 2 → ℝ² → ℝ} {K A α : ℝ} (h : Data F V ζ W K A α) :
    ∃ c, 0 ≤ c ∧ ∀ σ, 0 < σ → ∀ q, hessSq (mol σ F) (Data.vec V σ) q ≤ c / σ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := exists_pd_mol_le
  have hK := (h.osc 0).K_pos
  refine ⟨4 * (B * K ^ 2) + 72 * (B * (K ^ 2) ^ 2), by positivity, fun σ hσ q ↦ ?_⟩
  have h1 : ∀ i j, fderiv ℝ (mol σ (ζ j)) q (e i) ^ 2 ≤ B * K ^ 2 / σ ^ 2 := fun i j ↦
    hb _ _ σ (h.osc j).meas (h.osc j).bdd hσ q i
  have h2 : ∀ i j k, fderiv ℝ (mol σ fun x ↦ ζ i x * ζ j x) q (e k) ^ 2 ≤
      B * (K ^ 2) ^ 2 / σ ^ 2 := fun i j k ↦
    hb _ _ σ ((h.osc i).mul (h.osc j)).meas (h.bdd_mul i j) hσ q k
  have h3 : ∀ i j k, fderiv ℝ (fderiv ℝ (Data.vec V σ)) q (e i) (e j) k ^ 2 ≤
      9 * (B * (K ^ 2) ^ 2 / σ ^ 2) := by
    intro i j k
    rw [h.hess_v hσ]
    have a1 := h2 j k i
    have a2 := h2 i k j
    have a3 := h2 i j k
    set a := fderiv ℝ (mol σ fun x ↦ ζ j x * ζ k x) q (e i)
    set b := fderiv ℝ (mol σ fun x ↦ ζ i x * ζ k x) q (e j)
    set c := fderiv ℝ (mol σ fun x ↦ ζ i x * ζ j x) q (e k)
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
  have h4 : ∀ i j, fderiv ℝ (fderiv ℝ (mol σ F)) q (e i) (e j) ^ 2 ≤ B * K ^ 2 / σ ^ 2 :=
    fun i j ↦ by rw [h.hess_f hσ]; exact h1 i j
  rw [add_div, mul_div_assoc (4 : ℝ), mul_div_assoc (72 : ℝ), hessSq]
  simp only [Fin.sum_univ_two]
  linarith [h4 0 0, h4 0 1, h4 1 0, h4 1 1, h3 0 0 0, h3 0 0 1, h3 0 1 0, h3 0 1 1, h3 1 0 0,
    h3 1 0 1, h3 1 1 0, h3 1 1 1]

/-- Linear inequalities are preserved by mollification. -/
private lemma sum_mol_le {σ K β : ℝ} (hσ : 0 < σ) {g : Fin 2 → Fin 2 → ℝ² → ℝ}
    (hm : ∀ i j, Measurable (g i j)) (hb : ∀ i j x, |g i j x| ≤ K) (a : Fin 2 → Fin 2 → ℝ)
    (h : ∀ᵐ x, ∑ i, ∑ j, a i j * g i j x ≤ β) (q : ℝ²) :
    ∑ i, ∑ j, a i j * mol σ (g i j) q ≤ β := by
  have hi : ∀ i j, Integrable fun y ↦ a i j * (eta y * g i j (q - σ • y)) := fun i j ↦
    (integrable_eta_mul (hm i j) (hb i j) σ q).const_mul (a i j)
  have h1 : ∑ i, ∑ j, a i j * mol σ (g i j) q =
      ∫ y, ∑ i, ∑ j, a i j * (eta y * g i j (q - σ • y)) := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hi i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, mol_eq hσ]
  have h2 : ∀ᵐ y : ℝ², ∑ i, ∑ j, a i j * g i j (q - σ • y) ≤ β := by
    have h4 : ∀ᵐ t : ℝ², ∑ i, ∑ j, a i j * g i j (q - t) ≤ β :=
      (Measure.measurePreserving_sub_left volume q).quasiMeasurePreserving.ae
        (p := fun x ↦ ∑ i, ∑ j, a i j * g i j x ≤ β) h
    exact (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ²) hσ.ne').ae
      (p := fun t ↦ ∑ i, ∑ j, a i j * g i j (q - t) ≤ β) h4
  rw [h1]
  calc _ ≤ ∫ y, eta y * β := by
        refine integral_mono_ae (integrable_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hi i j) (integrable_eta.mul_const β) ?_
        filter_upwards [h2] with y hy
        have h3 := mul_le_mul_of_nonneg_left hy (eta_nonneg y)
        refine le_trans (le_of_eq ?_) h3
        simp only [Fin.sum_univ_two]
        ring
    _ = β := by rw [integral_mul_const, integral_eta, one_mul]

/-- The mollification of a product, if both factors are close to constants. -/
private lemma abs_cov_le {σ K a b η : ℝ} (hσ : 0 < σ) {g u : ℝ² → ℝ} (hgm : Measurable g)
    (hg : ∀ x, |g x| ≤ K) (hum : Measurable u) (hu : ∀ x, |u x| ≤ K)
    (hgu : ∀ x, |g x * u x| ≤ K ^ 2) {q : ℝ²}
    (h : ∀ᵐ x, x ∈ Metric.ball q σ → |g x - a| ≤ η ∧ |u x - b| ≤ η) :
    |mol σ (fun x ↦ g x * u x) q - mol σ g q * mol σ u q| ≤ 2 * η ^ 2 := by
  have h' : ∀ᵐ y : ℝ², y ∈ Metric.ball (0 : ℝ²) 1 →
      |g (q - σ • y) - a| ≤ η ∧ |u (q - σ • y) - b| ≤ η := by
    have h4 : ∀ᵐ t : ℝ², q - t ∈ Metric.ball q σ → |g (q - t) - a| ≤ η ∧ |u (q - t) - b| ≤ η :=
      (Measure.measurePreserving_sub_left volume q).quasiMeasurePreserving.ae
        (p := fun x ↦ x ∈ Metric.ball q σ → |g x - a| ≤ η ∧ |u x - b| ≤ η) h
    have h5 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ²) hσ.ne').ae
      (p := fun t ↦ q - t ∈ Metric.ball q σ → |g (q - t) - a| ≤ η ∧ |u (q - t) - b| ≤ η) h4
    filter_upwards [h5] with y hy hy1
    refine hy ?_
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hσ]
    exact mul_lt_of_lt_one_right hσ (mem_ball_zero_iff.1 hy1)
  have key : ∀ (G : ℝ² → ℝ) (M : ℝ), (∀ᵐ y, y ∈ Metric.ball (0 : ℝ²) 1 → |G y| ≤ M) →
      |∫ y, eta y * G y| ≤ M := by
    intro G M hG
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_eta.mul_const M) ?_).trans (le_of_eq ?_)
    · filter_upwards [hG] with y hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (eta_nonneg y)]
      by_cases hy1 : y ∈ Metric.ball (0 : ℝ²) 1
      · exact mul_le_mul_of_nonneg_left (hy hy1) (eta_nonneg y)
      · simp [eta_eq_zero hy1]
    · rw [integral_mul_const, integral_eta, one_mul]
  have I1 := integrable_eta_mul hgm hg σ q
  have I2 := integrable_eta_mul hum hu σ q
  have I3 := integrable_eta_mul (hgm.mul hum) hgu σ q
  have s1 : ∀ (p : ℝ² → ℝ) (c : ℝ), (Integrable fun y ↦ eta y * p (q - σ • y)) →
      ∫ y, eta y * (p (q - σ • y) - c) = mol σ p q - c := fun p c hp ↦ by
    simp_rw [mul_sub]
    rw [integral_sub hp (integrable_eta.mul_const _), integral_mul_const, integral_eta, one_mul,
      mol_eq hσ]
  have s2 : ∫ y, eta y * ((g (q - σ • y) - a) * (u (q - σ • y) - b)) =
      mol σ (fun x ↦ g x * u x) q - a * mol σ u q - b * mol σ g q + a * b := by
    have e0 : ∀ y, eta y * ((g (q - σ • y) - a) * (u (q - σ • y) - b)) =
        eta y * (g (q - σ • y) * u (q - σ • y)) - a * (eta y * u (q - σ • y)) -
          b * (eta y * g (q - σ • y)) + eta y * (a * b) := fun y ↦ by ring
    simp_rw [e0]
    have J1 : Integrable fun y ↦ eta y * (g (q - σ • y) * u (q - σ • y)) := I3
    have J2 : Integrable fun y ↦ eta y * (g (q - σ • y) * u (q - σ • y)) -
        a * (eta y * u (q - σ • y)) := J1.sub (I2.const_mul a)
    have J3 : Integrable fun y ↦ eta y * (g (q - σ • y) * u (q - σ • y)) -
        a * (eta y * u (q - σ • y)) - b * (eta y * g (q - σ • y)) := J2.sub (I1.const_mul b)
    rw [integral_add J3 (integrable_eta.mul_const _),
      integral_sub J2 (I1.const_mul b), integral_sub J1 (I2.const_mul a),
      integral_const_mul, integral_const_mul, integral_mul_const, integral_eta, one_mul,
      mol_eq hσ, mol_eq hσ, mol_eq hσ]
  have b1 := key (fun y ↦ g (q - σ • y) - a) η (h'.mono fun y hy hy1 ↦ (hy hy1).1)
  have b2 := key (fun y ↦ u (q - σ • y) - b) η (h'.mono fun y hy hy1 ↦ (hy hy1).2)
  have hη : 0 ≤ η := (abs_nonneg _).trans b1
  have b3 := key (fun y ↦ (g (q - σ • y) - a) * (u (q - σ • y) - b)) (η * η)
    (h'.mono fun y hy hy1 ↦ by
      rw [abs_mul]
      exact mul_le_mul (hy hy1).1 (hy hy1).2 (abs_nonneg _) hη)
  rw [s1 g a I1] at b1
  rw [s1 u b I2] at b2
  rw [s2] at b3
  have b4 : |(mol σ g q - a) * (mol σ u q - b)| ≤ η * η := by
    rw [abs_mul]
    exact mul_le_mul b1 b2 (abs_nonneg _) hη
  have e1 : mol σ (fun x ↦ g x * u x) q - mol σ g q * mol σ u q =
      (mol σ (fun x ↦ g x * u x) q - a * mol σ u q - b * mol σ g q + a * b) -
        (mol σ g q - a) * (mol σ u q - b) := by ring
  rw [e1]
  refine (abs_sub _ _).trans ((add_le_add b3 b4).trans (le_of_eq ?_))
  ring

/-- The mollification of an exact pair. Linear inequalities for the gradient of `V` are
preserved. The defect is bounded by the square of the oscillation of `DF` at the scale `σ`. -/
theorem IsExactPair.exists_smooth_pair {α : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²}
    (h : IsExactPair α F V) : ∃ C, 0 < C ∧ ∀ σ, 0 < σ → σ ≤ 1 → ∃ f v, IsSmoothPair C σ α f v ∧
      (∀ (a : Fin 2 → Fin 2 → ℝ) (β : ℝ), (∀ᵐ q, ∑ i, ∑ j, a i j * fderiv ℝ V q (e i) j ≤ β) →
        ∀ q, ∑ i, ∑ j, a i j * fderiv ℝ v q (e i) j ≤ β) ∧
      ∀ η, SmallOsc F η σ → ∀ q i j, |defect f v q i j| ≤ 2 * η ^ 2 := by
  obtain ⟨K, A, h, hV⟩ := exists_data h
  obtain ⟨-, c₁, hc₁, h₁⟩ := h.bd_defect
  obtain ⟨c₂, hc₂, h₂⟩ := h.bd_hess
  obtain ⟨c₃, hc₃, h₃⟩ := h.hess_sup
  have hK := (h.osc 0).K_pos
  have t1 : 0 ≤ c₁.toReal := ENNReal.toReal_nonneg
  have t2 : 0 ≤ c₂.toReal := ENNReal.toReal_nonneg
  have t3 := abs_nonneg α
  refine ⟨4 * K + 2 + 2 * |α| + c₁.toReal + c₂.toReal + c₃, by positivity, fun σ hσ hσ1 ↦
    ⟨mol σ F, Data.vec (fun j x ↦ V x j) σ, ?_, ?_, ?_⟩⟩
  · have hl : 0 ≤ Real.log (1 / σ) := Real.log_nonneg (one_le_one_div hσ hσ1)
    constructor
    · exact h.smooth_mol hσ
    · exact h.smooth_vec hσ
    · exact fun q ↦ (abs_mol_le hσ h.bF q).trans (by linarith)
    · intro q
      refine (norm_le_of_apply (C := K + |α|) fun j ↦ ?_).trans (by linarith)
      change |mol σ (fun x ↦ V x j) q - α * q j| ≤ K + |α|
      refine abs_mol_sub_le hσ (h.cV j) fun z hz ↦ ?_
      have h1 := h.bV j (q - z)
      have h2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z j).trans (hz.trans hσ1)
      have h3 : |α * z j| ≤ |α| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right t3 h2
      rw [PiLp.sub_apply] at h1
      rw [abs_le] at h1 h3 ⊢
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
    · exact fun q i ↦ by
        simpa using mol_add_const hσ h.cF (c := 0) (fun x ↦ by rw [h.pF, add_zero]) q
    · intro q i
      ext j
      exact mol_add_const hσ (h.cV j) (fun x ↦ h.pV j x i) q
    · refine fun q ↦ (norm_le_of_basis _ (C := K) fun i ↦ ?_).trans (by linarith)
      rw [h.pd_f hσ]
      exact abs_mol_le hσ (h.osc i).bdd q
    · refine fun q ↦ (norm_le_of_basis _ (C := 2 * K) fun i ↦ norm_le_of_apply fun j ↦ ?_).trans
        (by linarith)
      rw [h.pd_v hσ]
      exact abs_mol_le hσ (h.bW i j) q
    · exact h.short hσ
    · simp_rw [h.defect_eq hσ]
      exact (h₁ σ hσ hσ1).trans (le_ofReal hc₁ (by linarith) (by positivity))
    · exact (h₂ σ hσ hσ1).trans (le_ofReal hc₂ (by linarith) (by positivity))
    · exact fun q ↦ (h₃ σ hσ q).trans (by gcongr; linarith)
  · intro a β hβ q
    simp_rw [h.pd_v hσ]
    refine sum_mol_le hσ h.mW h.bW a ?_ q
    filter_upwards [hβ, hV] with x hx hx'
    simpa only [hx'] using hx
  · intro η hη q i j
    obtain ⟨c, hc⟩ := hη q
    rw [h.defect_eq hσ]
    exact abs_cov_le hσ (h.osc i).meas (h.osc i).bdd (h.osc j).meas (h.osc j).bdd (h.bdd_mul i j)
      (hc.mono fun x hx hx1 ↦ ⟨hx hx1 i, hx hx1 j⟩)

/-- The map `V` of an exact pair is monotone. -/
theorem IsExactPair.mono {α : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} (h : IsExactPair α F V) (p q : ℝ²) :
    0 ≤ ⟪V q - V p, q - p⟫ := by
  obtain ⟨K, A, h, -⟩ := exists_data h
  have hs : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : ∀ x, Tendsto (fun n : ℕ ↦ Data.vec (fun j x ↦ V x j) (1 / ((n : ℝ) + 1)) x) atTop
      (𝓝 (V x)) := fun x ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hV⟩ := Metric.continuousAt_iff.1
      (((continuous_pi fun j ↦ h.cV j).continuousAt (x := x))) (ε / 4) (by positivity)
    obtain ⟨n₀, hn⟩ := Metric.tendsto_atTop.1 hs δ hδ
    refine ⟨n₀, fun n hn' ↦ ?_⟩
    have hσ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 := hn n hn'
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ] at h2
    rw [Real.dist_eq, sub_zero, abs_norm]
    refine (norm_le_of_apply (C := ε / 4) fun j ↦ ?_).trans_lt (by linarith)
    refine abs_mol_sub_le hσ (h.cV j) fun z hz ↦ ?_
    have h3 := hV (x := x - z) (by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hz.trans_lt h2)
    exact ((dist_le_pi_dist (fun j ↦ V (x - z) j) (fun j ↦ V x j) j).trans h3.le)
  refine ge_of_tendsto' (((h1 q).sub (h1 p)).inner tendsto_const_nhds) fun n ↦ ?_
  have hσ : 0 < 1 / ((n : ℝ) + 1) := by positivity
  simpa using mono_of_fderiv ((h.smooth_vec hσ).differentiable (by simp)) (c := 0)
    (fun x d ↦ by simpa using (sq_nonneg _).trans (h.short hσ x d)) p q

theorem VonKarmanSolution.exists_exact_pair (h : VonKarmanSolution) : ∃ F V, IsExactPair 1 F V := by
  obtain ⟨F, V, hF, hV, heq, hper, hH⟩ := h
  refine ⟨F, V, hF, hV, ?_, fun q i ↦ (hper q i).1, fun q i ↦ by rw [(hper q i).2, one_smul],
    hessianInWeakL2_iff.1 hH⟩
  filter_upwards [heq] with q hq
  exact sym_eq_iff.1 hq

theorem exists_smooth_pair (h : VonKarmanSolution) :
    ∃ C, 0 < C ∧ ∀ σ, 0 < σ → σ ≤ 1 → ∃ f v, IsSmoothPair C σ 1 f v := by
  obtain ⟨F, V, hE⟩ := h.exists_exact_pair
  obtain ⟨C, hC, h1⟩ := hE.exists_smooth_pair
  refine ⟨C, hC, fun σ hσ hσ1 ↦ ?_⟩
  obtain ⟨f, v, h2, -⟩ := h1 σ hσ hσ1
  exact ⟨f, v, h2⟩

end Confinement
