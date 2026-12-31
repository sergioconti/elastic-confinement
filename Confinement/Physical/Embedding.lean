/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Statement
import Confinement.Reduction.Free

/-!
# Embeddings from monotone pairs

[CM], Section 2.3, "Separation", with a different condition on `v`. If `q ↦ q - v(q)` is strictly
monotone, up to a weight, then the projection onto the plane of the map `U = Y ∘ X⁻¹` is injective,
with a linear lower bound for the distances. We work in the variable `q`, since the map `X` is
Lipschitz.
-/

open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The gradient of `q ↦ q - v(q)` is positive definite, up to the weight `Λ`. -/
def Expands (c Λ : ℝ) (v : ℝ² → ℝ²) : Prop := ∀ q z : ℝ², c * ‖z‖ ^ 2 ≤
  z 0 * (z 0 - fderiv ℝ v q z 0) + Λ * (z 1 * (z 1 - fderiv ℝ v q z 1))

private lemma le_sub_of_fderiv {ψ : ℝ² → ℝ} (hψ : Differentiable ℝ ψ) {q q' : ℝ²} {a : ℝ}
    (h : ∀ p, a ≤ fderiv ℝ ψ p (q' - q)) : a ≤ ψ q' - ψ q := by
  obtain ⟨z, -, hz⟩ := domain_mvt (f := ψ) (s := univ)
    (fun x _ ↦ (hψ x).hasFDerivAt.hasFDerivWithinAt) convex_univ (mem_univ q) (mem_univ q')
  rw [hz]
  exact h z

/-- The expansion for finite distances. -/
private lemma Expands.le {c Λ : ℝ} {v : ℝ² → ℝ²} (h : Expands c Λ v) (hv : Differentiable ℝ v)
    (hΛ : 1 ≤ Λ) (q q' : ℝ²) : c * ‖q' - q‖ ≤ (1 + Λ) * ‖(q' - v q') - (q - v q)‖ := by
  set d := q' - q with hd
  set g := (q' - v q') - (q - v q) with hg
  have hvj : ∀ (j : Fin 2) p, HasFDerivAt (fun p ↦ p j - v p j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j : ℝ² →L[ℝ] ℝ) -
        (EuclideanSpace.proj (𝕜 := ℝ) j : ℝ² →L[ℝ] ℝ).comp (fderiv ℝ v p)) p := fun j p ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j : ℝ² →L[ℝ] ℝ).hasFDerivAt.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) j : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp p (hv p).hasFDerivAt)
  have hψ : ∀ p, HasFDerivAt (fun p ↦ d 0 * (p 0 - v p 0) + Λ * d 1 * (p 1 - v p 1)) _ p :=
    fun p ↦ ((hvj 0 p).const_mul (d 0)).add ((hvj 1 p).const_mul (Λ * d 1))
  have h1 := le_sub_of_fderiv (q := q) (q' := q') (a := c * ‖d‖ ^ 2)
    (fun p ↦ (hψ p).differentiableAt) (fun p ↦ by
      rw [(hψ p).fderiv]
      refine (h p d).trans (le_of_eq ?_)
      simp [d]
      ring)
  have h2 : c * ‖d‖ ^ 2 ≤ d 0 * g 0 + Λ * (d 1 * g 1) := by
    refine h1.trans (le_of_eq ?_)
    simp [g]
    ring
  have h3 : ∀ j : Fin 2, d j * g j ≤ ‖d‖ * ‖g‖ := fun j ↦ by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le d j)
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le g j) (abs_nonneg _) (norm_nonneg _)
  have h4 : Λ * (d 1 * g 1) ≤ Λ * (‖d‖ * ‖g‖) :=
    mul_le_mul_of_nonneg_left (h3 1) (by linarith)
  rcases eq_or_lt_of_le (norm_nonneg d) with h0 | h0
  · rw [← h0]
    have : 0 ≤ (1 + Λ) * ‖g‖ := by positivity
    simpa using this
  · refine le_of_mul_le_mul_left ?_ h0
    linarith [h3 0]

/-- A lower bound for distances implies one for the gradient. -/
private lemma le_norm_fderiv {U : ℝ² → ℝ³} (hU : Differentiable ℝ U) {c : ℝ}
    (h : ∀ x y, c * ‖y - x‖ ≤ ‖U y - U x‖) (x z : ℝ²) : c * ‖z‖ ≤ ‖fderiv ℝ U x z‖ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x
  have h2 : HasDerivAt (fun t : ℝ ↦ U (x + t • z)) (fderiv ℝ U x z) 0 := by
    have h3 : HasFDerivAt U (fderiv ℝ U x) (x + (0 : ℝ) • z) := by
      rw [zero_smul, add_zero]
      exact (hU x).hasFDerivAt
    exact h3.comp_hasDerivAt 0 h1
  refine ge_of_tendsto h2.tendsto_slope_zero.norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < |t| := abs_pos.2 ht
  have h4 := h (x + (0 : ℝ) • z) (x + (0 + t) • z)
  have h5 : x + (0 + t) • z - (x + (0 : ℝ) • z) = t • z := by module
  rw [h5, norm_smul, Real.norm_eq_abs] at h4
  rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_eq_div, le_div_iff₀ ht0]
  linarith

namespace IsSmoothPair

variable {C σ α : ℝ} {f : ℝ² → ℝ} {v Z : ℝ² → ℝ²}

/-- The lower bound for the distances between points in the image of `U`. -/
lemma chord_le (h : IsSmoothPair C σ α f v) (hXZ : ∀ x, chX v (Z x) = x) {c Λ : ℝ} (hc : 0 < c)
    (hΛ : 1 ≤ Λ) (hexp : Expands c Λ v) (x y : ℝ²) :
    c / (2 * (1 + Λ) * (1 + C)) * ‖y - x‖ ≤ ‖chY f v (Z y) - chY f v (Z x)‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.grad_v 0)
  have h1 := hexp.le (h.smooth_v.differentiable (by simp)) hΛ (Z x) (Z y)
  have h2 : ‖y - x‖ ≤ (1 + C) * ‖Z y - Z x‖ := by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := chX v)
      (fun q _ ↦ h.smooth_X.differentiable (by simp) q) (fun q _ ↦ h.norm_fderiv_X q)
      (mem_univ (Z x)) (mem_univ (Z y))
    rwa [hXZ, hXZ] at this
  have h3 : ‖(Z y - v (Z y)) - (Z x - v (Z x))‖ ≤ 2 * ‖chY f v (Z y) - chY f v (Z x)‖ := by
    have h4 : chY f v (Z y) - chY f v (Z x) =
        incl ((1 / 2 : ℝ) • ((Z y - v (Z y)) - (Z x - v (Z x)))) +
          (f (Z y) - f (Z x)) • e3 := by
      simp only [chY, map_smul, map_sub, sub_smul]
      module
    have h5 := norm_split_sq ((1 / 2 : ℝ) • ((Z y - v (Z y)) - (Z x - v (Z x))))
      (f (Z y) - f (Z x))
    rw [← h4, norm_smul] at h5
    have h6 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [h6] at h5
    have h7 := abs_le_of_sq_le_sq' (a := 1 / 2 * ‖(Z y - v (Z y)) - (Z x - v (Z x))‖)
      (b := ‖chY f v (Z y) - chY f v (Z x)‖)
      (by rw [h5]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
    linarith [h7.2]
  have h0 : 0 < 1 + Λ := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc c * ‖y - x‖ ≤ c * ((1 + C) * ‖Z y - Z x‖) := by gcongr
    _ = (1 + C) * (c * ‖Z y - Z x‖) := by ring
    _ ≤ (1 + C) * ((1 + Λ) * (2 * ‖chY f v (Z y) - chY f v (Z x)‖)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        gcongr
    _ = _ := by ring

/-- The preimage of a ball under `X` is bounded. -/
lemma norm_le_X (h : IsSmoothPair C σ α f v) (q : ℝ²) : ‖q‖ ≤ 2 * ‖chX v q‖ + C := by
  have hX := h.smooth_X.differentiable (by simp)
  have h1 := le_sub_of_fderiv (ψ := fun p ↦ ⟪q, chX v p⟫) (q := 0) (q' := q) (a := ‖q‖ ^ 2 / 2)
    (fun p ↦ ((innerSL ℝ q).hasFDerivAt.comp p (hX p).hasFDerivAt).differentiableAt) (fun p ↦ by
      have h2 := ((innerSL ℝ q).hasFDerivAt.comp p (hX p).hasFDerivAt).fderiv
      refine (h.mono_X p q).trans (le_of_eq ?_)
      rw [real_inner_comm, sub_zero]
      exact (congrArg (fun L ↦ L q) h2).symm)
  have h3 : ‖chX v 0‖ ≤ C / 2 := by
    have := h.bdd_v 0
    rw [smul_zero, sub_zero] at this
    rw [chX, zero_add, norm_smul]
    norm_num
    linarith
  rw [← inner_sub_right] at h1
  have h4 := h1.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg q)))
  rcases eq_or_lt_of_le (norm_nonneg q) with h0 | h0
  · rw [← h0]
    have : 0 ≤ C := (norm_nonneg _).trans (h.grad_v 0)
    positivity
  · have h5 : ‖q‖ / 2 ≤ ‖chX v q‖ + ‖chX v 0‖ := by
      refine le_of_mul_le_mul_left ?_ h0
      linarith
    linarith

/-- The map `U` grows slowly. -/
lemma norm_U_le (h : IsSmoothPair C σ α f v) (hXZ : ∀ x, chX v (Z x) = x) {m : ℝ}
    (hα : |1 - α| ≤ m) (hm : m ≤ 1) (x : ℝ²) : ‖chY f v (Z x)‖ ≤ m * ‖x‖ + 2 * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.grad_v 0)
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hα
  have h1 := h.norm_le_X (Z x)
  rw [hXZ] at h1
  have h2 : ‖Z x - v (Z x)‖ ≤ m * ‖Z x‖ + C := by
    have h3 : Z x - v (Z x) = (1 - α) • Z x - (v (Z x) - α • Z x) := by module
    rw [h3]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (h.bdd_v _))
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  have h4 : ‖e3‖ = 1 := by
    have := norm_split_sq 0 1
    rw [map_zero, zero_add, one_smul] at this
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using this)
  have h5 : ‖incl ((1 / 2 : ℝ) • (Z x - v (Z x)))‖ = 1 / 2 * ‖Z x - v (Z x)‖ := by
    have := norm_split_sq ((1 / 2 : ℝ) • (Z x - v (Z x))) 0
    rw [zero_smul, add_zero, zero_pow two_ne_zero, add_zero] at this
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this, norm_smul]
    norm_num
  rw [chY]
  refine (norm_add_le _ _).trans ?_
  rw [h5, norm_smul, h4, mul_one, Real.norm_eq_abs]
  have h6 : m * ‖Z x‖ ≤ m * (2 * ‖x‖ + C) := by gcongr
  have h7 : m * C ≤ C := mul_le_of_le_one_left hC hm
  linarith [h.bdd_f (Z x)]

/-- The pointwise bound for the second derivatives of `U`. -/
lemma norm_hess_U_le (h : IsSmoothPair C σ α f v) (hσ : 0 < σ) (hZ : ContDiff ℝ ∞ Z)
    (hZX : ∀ q, Z (chX v q) = q) (hXZ : ∀ x, chX v (Z x) = x) (x : ℝ²) :
    ‖fderiv ℝ (fderiv ℝ fun x ↦ chY f v (Z x)) x‖ ≤ 4 * (32 * C + 1) / σ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.grad_v 0)
  have h1 : ∀ i j : Fin 2,
      ‖fderiv ℝ (fderiv ℝ fun x ↦ chY f v (Z x)) x (e i) (e j)‖ ≤ (32 * C + 1) / σ := by
    intro i j
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    refine (h.hess_U_le hZ hZX hXZ x i j).trans ?_
    calc _ ≤ 32 * (C / σ ^ 2) := by gcongr; exact h.hess_sup _
      _ = 32 * C / σ ^ 2 := by ring
      _ ≤ (32 * C + 1) ^ 2 / σ ^ 2 := by gcongr; nlinarith
      _ = _ := by rw [div_pow]
  refine (norm_le_of_basis _ fun i ↦ norm_le_of_basis _ fun j ↦ h1 i j).trans (le_of_eq ?_)
  ring

end IsSmoothPair

/-- The Taylor formula. -/
private lemma taylor {U : ℝ² → ℝ³} (hU : ContDiff ℝ ∞ U) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ K) (x y : ℝ²) :
    ‖U y - U x - fderiv ℝ U x (y - x)‖ ≤ K * ‖y - x‖ ^ 2 := by
  have hd : Differentiable ℝ (fderiv ℝ U) :=
    (hU.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h1 : ∀ w ∈ segment ℝ x y, ‖fderiv ℝ U w - fderiv ℝ U x‖ ≤ K * ‖y - x‖ := fun w hw ↦ by
    refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun p _ ↦ hd p)
      (fun p _ ↦ h p) (mem_univ x) (mem_univ w)).trans ?_
    gcongr
    obtain ⟨t, ht, rfl⟩ := segment_eq_image_lineMap ℝ x y ▸ hw
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  refine ((convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun p _ ↦ hU.differentiable (by simp) p) h1 (left_mem_segment ℝ x y)
    (right_mem_segment ℝ x y)).trans (le_of_eq ?_)
  ring

private lemma inner_cross (A : ℝ² →L[ℝ] ℝ³) (z : ℝ²) :
    ⟪cross (A (e 0)) (A (e 1)), A z⟫ = 0 := by
  have hz : z = z 0 • e 0 + z 1 • e 1 := by ext i; fin_cases i <;> simp [e]
  have h1 : A z = z 0 • A (e 0) + z 1 • A (e 1) := by
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  rw [h1]
  generalize A (e 0) = a
  generalize A (e 1) = b
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Two balls of radius `h` which are tangent to the surface at `u(x)` do not meet it. -/
theorem tangent_balls {u : ℝ² → ℝ³} (hu : ContDiff ℝ ∞ u) {K c h : ℝ} (hK : 0 ≤ K)
    (hc : 0 < c) (hh : 0 ≤ h) (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K)
    (h1 : ∀ x y, c * ‖y - x‖ ≤ ‖u y - u x‖) (hKc : 2 * h * K ≤ c ^ 2) (x y : ℝ²) :
    2 * h * |⟪cross (fderiv ℝ u x (e 0)) (fderiv ℝ u x (e 1)), u y - u x⟫| ≤
      ‖cross (fderiv ℝ u x (e 0)) (fderiv ℝ u x (e 1))‖ * ‖u y - u x‖ ^ 2 := by
  set N := cross (fderiv ℝ u x (e 0)) (fderiv ℝ u x (e 1))
  have h3 : ⟪N, u y - u x⟫ = ⟪N, u y - u x - fderiv ℝ u x (y - x)⟫ := by
    rw [inner_sub_right N (u y - u x), inner_cross, sub_zero]
  have h4 : |⟪N, u y - u x⟫| ≤ ‖N‖ * (K * ‖y - x‖ ^ 2) := by
    rw [h3]
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    exact taylor hu hK h2 x y
  calc _ ≤ 2 * h * (‖N‖ * (K * ‖y - x‖ ^ 2)) := by gcongr
    _ = ‖N‖ * (2 * h * K * ‖y - x‖ ^ 2) := by ring
    _ ≤ ‖N‖ * (c ^ 2 * ‖y - x‖ ^ 2) := by gcongr
    _ = ‖N‖ * (c * ‖y - x‖) ^ 2 := by ring
    _ ≤ _ := by gcongr; exact h1 x y

/-- **The condition for physical disks**, from the bound `K` on the second derivatives and the
lower bound for the distances. -/
theorem isPhysicalDisk_of_bounds {u : ℝ² → ℝ³} (hu : ContDiff ℝ ∞ u) {K c h : ℝ} (hK : 0 ≤ K)
    (hc : 0 < c) (hh : 0 ≤ h) (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K)
    (h1 : ∀ x y, c * ‖y - x‖ ≤ ‖u y - u x‖) (hKc : 2 * h * K ≤ c ^ 2) : IsPhysicalDisk 1 h u := by
  have hinj : ∀ z : ℝ², c * ‖z‖ ≤ 0 → z = 0 := fun z hz ↦ norm_le_zero_iff.1 (by nlinarith)
  refine ⟨hu, ⟨univ, isOpen_univ, subset_univ _, fun x _ y _ hxy ↦ ?_, fun x _ ↦ ?_⟩,
    fun x _ y _ ↦ ?_⟩
  · have := h1 y x
    rw [hxy, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (hinj _ this)
  · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ hinj z ?_
    have := le_norm_fderiv (hu.differentiable (by simp)) h1 x z
    rwa [hz, norm_zero] at this
  · exact mul_abs_inner_normal_le (tangent_balls hu hK hc hh h2 h1 hKc x y)

end Confinement
