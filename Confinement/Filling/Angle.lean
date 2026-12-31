/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Side
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Polar coordinates in the upper half plane

[CM], proof of Lemma 5.1. Estimates for pairs of the form `G = r² g(φ)`, `V = r³ (m₁ e_r + m₂ e_φ)`.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The angle, for points with `0 < q 1`. -/
noncomputable def ang (q : ℝ²) : ℝ := Real.pi / 2 - Real.arctan (q 0 / q 1)

variable {q : ℝ²}

lemma ang_spec (hq : 0 < q 1) : 0 < ‖q‖ ∧ ang q ∈ Ioo 0 Real.pi ∧
    q 0 = ‖q‖ * Real.cos (ang q) ∧ q 1 = ‖q‖ * Real.sin (ang q) := by
  have hn : 0 < ‖q‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hq
  have h2 := normSq q
  have h1 : √(1 + (q 0 / q 1) ^ 2) = ‖q‖ / q 1 := by
    rw [show 1 + (q 0 / q 1) ^ 2 = (‖q‖ / q 1) ^ 2 by rw [div_pow, div_pow, h2]; field_simp; ring,
      Real.sqrt_sq (by positivity)]
  have h3 := Real.neg_pi_div_two_lt_arctan (q 0 / q 1)
  have h4 := Real.arctan_lt_pi_div_two (q 0 / q 1)
  refine ⟨hn, ⟨by rw [ang]; linarith, by rw [ang]; linarith⟩, ?_, ?_⟩
  · rw [ang, Real.cos_pi_div_two_sub, Real.sin_arctan, h1]
    field_simp
  · rw [ang, Real.sin_pi_div_two_sub, Real.cos_arctan, h1]
    field_simp

lemma ang_unique {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo 0 Real.pi) (h0 : q 0 = r * Real.cos t)
    (h1 : q 1 = r * Real.sin t) : ang q = t := by
  have hs := Real.sin_pos_of_mem_Ioo ht
  have h2 : q 0 / q 1 = Real.tan (Real.pi / 2 - t) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, h0, h1,
      mul_div_mul_left _ _ hr.ne']
  rw [ang, h2, Real.arctan_tan (by linarith [ht.2]) (by linarith [ht.1])]
  ring

lemma ang_deriv (hq : 0 < q 1) :
    HasFDerivAt ang ((q 0 ^ 2 + q 1 ^ 2)⁻¹ • (q 0 • co 1 - q 1 • co 0)) q := by
  have h1 := (hasDerivAt_inv hq.ne').comp_hasFDerivAt q (hasFDerivAt_co 1 q)
  have h2 := ((Real.hasDerivAt_arctan (q 0 * (q 1)⁻¹)).comp_hasFDerivAt q
    ((hasFDerivAt_co 0 q).mul h1)).const_sub (Real.pi / 2)
  have h3 : ang = fun q : ℝ² ↦ Real.pi / 2 - Real.arctan (q 0 * (q 1)⁻¹) :=
    funext fun q ↦ by simp only [ang, div_eq_mul_inv]
  rw [h3]
  refine h2.congr_fderiv ?_
  ext d
  have h4 : 0 < q 0 ^ 2 + q 1 ^ 2 := by positivity
  have h5 : 0 < 1 + (q 0 * (q 1)⁻¹) ^ 2 := by positivity
  simp
  field_simp
  ring

lemma jet_sq : Jet (4 * ‖q‖) 6 (fun z : ℝ² ↦ z 0 ^ 2 + z 1 ^ 2) q := by
  have key : ∀ j : Fin 2, Jet (2 * ‖q‖) 3 (fun z : ℝ² ↦ z j ^ 2) q := fun j ↦ by
    have :=
      (jet_co j q).mul (jet_co j q) le_rfl le_rfl (abs_coord_le q j) (abs_coord_le q j) one_pos
    exact (this.congr (.of_forall fun z ↦ by ring)).mono (by linarith) (by norm_num)
  exact ((key 0).add (key 1)).mono (by linarith) (by norm_num)

lemma jet_ang (hq : 0 < q 1) : Jet (2 / ‖q‖) (13 / ‖q‖ ^ 2) ang q := by
  obtain ⟨hn, -, -, -⟩ := ang_spec hq
  have h2 := normSq q
  have hev : ∀ᶠ z : ℝ² in 𝓝 q, 0 < z 1 :=
    continuousAt_const.eventually_lt (co 1).continuous.continuousAt hq
  have he : fderiv ℝ ang =ᶠ[𝓝 q]
      fun z ↦ (z 0 ^ 2 + z 1 ^ 2)⁻¹ • (z 0 • co 1 - z 1 • co 0) := by
    filter_upwards [hev] with z hz using (ang_deriv hz).fderiv
  have nN : ∀ z : ℝ², ‖z 0 • co 1 - z 1 • co 0‖ ≤ 2 * ‖z‖ := fun z ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ ‖z‖ * 1 + ‖z‖ * 1 := by
          gcongr <;> first | exact abs_coord_le z _ | exact norm_co_le _
      _ = _ := by ring
  have lN : Lp 2 (fun z : ℝ² ↦ z 0 • co 1 - z 1 • co 0) q := .of_forall fun z ↦ by
    have := nN (z - q)
    simp only [PiLp.sub_apply, sub_smul] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    module
  have li : Lp (5 / ‖q‖ ^ 3) (fun z : ℝ² ↦ (z 0 ^ 2 + z 1 ^ 2)⁻¹) q := by
    have hne : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by rw [← h2]; positivity
    have h3 := (hasDerivAt_inv hne).comp_hasFDerivAt q jet_sq.diff.hasFDerivAt
    refine (lp_of_hasFDerivAt h3 (δ := 1 / ‖q‖ ^ 3) (K := 4 / ‖q‖ ^ 3) (by positivity) ?_).mono
      (le_of_eq (by ring))
    rw [norm_smul, ← h2, norm_neg, norm_inv, norm_pow, norm_pow, norm_norm]
    calc _ ≤ ((‖q‖ ^ 2) ^ 2)⁻¹ * (4 * ‖q‖) := by gcongr; exact jet_sq.d1
      _ = _ := by field_simp
  have v1 : |(q 0 ^ 2 + q 1 ^ 2)⁻¹| = 1 / ‖q‖ ^ 2 := by
    rw [← h2, abs_of_pos (by positivity), one_div]
  refine ⟨?_, ?_, Lp.congr (Lp.mono (li.smul lN (by norm_num) (by positivity) v1.le (nN q)
    (δ := 1 / ‖q‖ ^ 2) (by positivity)) (le_of_eq ?_)) he⟩
  · filter_upwards [hev] with z hz using (ang_deriv hz).differentiableAt
  · rw [he.self_of_nhds, norm_smul, Real.norm_eq_abs, v1]
    calc _ ≤ 1 / ‖q‖ ^ 2 * (2 * ‖q‖) := by gcongr; exact nN q
      _ = _ := by field_simp
  · field_simp
    norm_num

/-- The scalar `r² g(φ)`. -/
noncomputable def pG (g : ℝ → ℝ) (q : ℝ²) : ℝ := (q 0 ^ 2 + q 1 ^ 2) * g (ang q)

/-- The vector field `r³ (m₁ e_r + m₂ e_φ)`. -/
noncomputable def pV (m₁ m₂ : ℝ → ℝ) (q : ℝ²) : ℝ² := WithLp.toLp 2 fun j ↦
  (q 0 ^ 2 + q 1 ^ 2) *
    (if j = 0 then m₁ (ang q) * q 0 - m₂ (ang q) * q 1 else m₁ (ang q) * q 1 + m₂ (ang q) * q 0)

variable {S : ℝ}

lemma jet_pG (hq : 0 < q 1) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hS : 0 < S)
    (h0 : |g (ang q)| ≤ S) (h1 : |deriv g (ang q)| ≤ S) (h2 : |deriv (deriv g) (ang q)| ≤ S) :
    Jet (6 * S * ‖q‖) (41 * S) (pG g) q := by
  obtain ⟨hn, -, -, -⟩ := ang_spec hq
  have j1 :=
    (jet_ang hq).comp (by positivity) hg.contDiffAt h1 h2 (δ := S / ‖q‖ ^ 2) (by positivity)
  have j2 := jet_sq.mul j1 (by norm_num) (by positivity) (b := ‖q‖ ^ 2)
    (by rw [← normSq, abs_of_nonneg (by positivity)]) h0 hS
  refine j2.mono (le_of_eq ?_) (le_of_eq ?_)
  · field_simp
    ring
  · field_simp
    ring

lemma lp_pV (hq : 0 < q 1) (hq1 : ‖q‖ ≤ 1) {m₁ m₂ : ℝ → ℝ} (hS : 0 < S)
    (d1 : DifferentiableAt ℝ m₁ (ang q)) (d2 : DifferentiableAt ℝ m₂ (ang q))
    (h1 : |m₁ (ang q)| ≤ S) (h2 : |m₂ (ang q)| ≤ S) (h1' : |deriv m₁ (ang q)| ≤ S)
    (h2' : |deriv m₂ (ang q)| ≤ S) :
    Lp (42 * S) (pV m₁ m₂) q ∧ ‖pV m₁ m₂ q‖ ≤ 4 * S * ‖q‖ ^ 3 := by
  obtain ⟨hn, -, -, -⟩ := ang_spec hq
  have ja := jet_ang hq
  have key : ∀ (m : ℝ → ℝ) (j : Fin 2), DifferentiableAt ℝ m (ang q) → |m (ang q)| ≤ S →
      |deriv m (ang q)| ≤ S → Lp (5 * S) (fun z : ℝ² ↦ m (ang z) * z j) q := fun m j hd h h' ↦ by
    have l1 : Lp (3 * S / ‖q‖) (fun z ↦ m (ang z)) q := by
      refine (lp_of_hasFDerivAt (hd.hasDerivAt.comp_hasFDerivAt q ja.diff.hasFDerivAt)
        (δ := S / ‖q‖) (K := S * (2 / ‖q‖)) (by positivity) ?_).mono (le_of_eq (by ring))
      rw [norm_smul]
      exact mul_le_mul h' ja.d1 (norm_nonneg _) hS.le
    have l2 : Lp 1 (fun z : ℝ² ↦ z j) q := .of_forall fun z ↦ by
      rw [one_mul]
      exact abs_coord_le (z - q) j
    refine (l1.smul l2 zero_le_one (by positivity) h (abs_coord_le q j) hS).mono (le_of_eq ?_)
    field_simp
    ring
  have v : ∀ (m : ℝ → ℝ) (j : Fin 2), |m (ang q)| ≤ S → |m (ang q) * q j| ≤ S * ‖q‖ :=
    fun m j h ↦ by
      rw [abs_mul]
      gcongr
      exact abs_coord_le q j
  have hr2 : |q 0 ^ 2 + q 1 ^ 2| ≤ ‖q‖ ^ 2 := by rw [← normSq, abs_of_nonneg (by positivity)]
  have fin : ∀ f : ℝ² → ℝ, Lp (5 * S + 5 * S) f q → |f q| ≤ S * ‖q‖ + S * ‖q‖ →
      Lp (21 * S) (fun z : ℝ² ↦ (z 0 ^ 2 + z 1 ^ 2) * f z) q ∧
        |(q 0 ^ 2 + q 1 ^ 2) * f q| ≤ 2 * S * ‖q‖ ^ 3 := fun f hf hf' ↦ by
    refine ⟨((jet_sq.lp hn).smul hf (by positivity) (by positivity) hr2 hf' hS).mono ?_, ?_⟩
    · have : ‖q‖ ^ 2 ≤ 1 := pow_le_one₀ hn.le hq1
      nlinarith
    · rw [abs_mul]
      calc _ ≤ ‖q‖ ^ 2 * (S * ‖q‖ + S * ‖q‖) := by gcongr
        _ = _ := by ring
  have f0 := fin _ ((key m₁ 0 d1 h1 h1').sub (key m₂ 1 d2 h2 h2'))
    ((abs_sub _ _).trans (add_le_add (v m₁ 0 h1) (v m₂ 1 h2)))
  have f1 := fin _ ((key m₁ 1 d1 h1 h1').add (key m₂ 0 d2 h2 h2'))
    ((abs_add_le _ _).trans (add_le_add (v m₁ 1 h1) (v m₂ 0 h2)))
  constructor
  · refine (lp_of_comps (V := pV m₁ m₂) (f0.1.congr (.of_forall fun z ↦ ?_))
      (f1.1.congr (.of_forall fun z ↦ ?_))).mono (by linarith)
    · simp [comps, pV]
    · simp [comps, pV]
  · refine (vec_norm_le _).trans ?_
    have e0 : pV m₁ m₂ q 0 = (q 0 ^ 2 + q 1 ^ 2) * (m₁ (ang q) * q 0 - m₂ (ang q) * q 1) := by
      simp [pV]
    have e1 : pV m₁ m₂ q 1 = (q 0 ^ 2 + q 1 ^ 2) * (m₁ (ang q) * q 1 + m₂ (ang q) * q 0) := by
      simp [pV]
    rw [e0, e1]
    linarith [f0.2, f1.2]

/-! ### Reflections -/

/-- The reflection which exchanges the two sides of the sector of angle `γ`, as a linear map. -/
noncomputable def refL (γ : ℝ) : ℝ² →ₗ[ℝ] ℝ² where
  toFun q := WithLp.toLp 2 fun j ↦ if j = 0 then Real.cos γ * q 0 + Real.sin γ * q 1 else
    Real.sin γ * q 0 - Real.cos γ * q 1
  map_add' x y := by
    ext j
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma refL_zero (γ : ℝ) (q : ℝ²) : refL γ q 0 = Real.cos γ * q 0 + Real.sin γ * q 1 := rfl

lemma refL_one (γ : ℝ) (q : ℝ²) : refL γ q 1 = Real.sin γ * q 0 - Real.cos γ * q 1 := rfl

lemma refL_refL (γ : ℝ) : Function.Involutive (refL γ) := fun q ↦ by
  have := Real.sin_sq_add_cos_sq γ
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, refL_zero, refL_one]
    linear_combination q 0 * this
  · simp only [Fin.mk_one, refL_zero, refL_one]
    linear_combination q 1 * this

/-- The reflection which exchanges the two sides of the sector of angle `γ`. -/
noncomputable def refR (γ : ℝ) : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toLinearEquiv := LinearEquiv.ofInvolutive (refL γ) (refL_refL γ)
  norm_map' := fun q ↦ by
    have := Real.sin_sq_add_cos_sq γ
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), normSq, normSq]
    change refL γ q 0 ^ 2 + refL γ q 1 ^ 2 = _
    rw [refL_zero, refL_one]
    linear_combination (q 0 ^ 2 + q 1 ^ 2) * this

lemma refR_zero (γ : ℝ) (q : ℝ²) : refR γ q 0 = Real.cos γ * q 0 + Real.sin γ * q 1 := rfl

lemma refR_one (γ : ℝ) (q : ℝ²) : refR γ q 1 = Real.sin γ * q 0 - Real.cos γ * q 1 := rfl

lemma refR_refR (γ : ℝ) (q : ℝ²) : refR γ (refR γ q) = q := refL_refL γ q

lemma refR_symm (γ : ℝ) (q : ℝ²) : (refR γ).symm q = refR γ q := by
  rw [LinearIsometryEquiv.symm_apply_eq, refR_refR]

/-- The angle after the reflection. -/
lemma refR_ang {γ : ℝ} (hγ : γ ≤ Real.pi) (hq : 0 < q 1) (h : ang q < γ) :
    0 < refR γ q 1 ∧ ang (refR γ q) = γ - ang q ∧ ‖refR γ q‖ = ‖q‖ := by
  obtain ⟨hn, hφ, h0, h1⟩ := ang_spec hq
  have hI : γ - ang q ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith [hφ.1]⟩
  have e0 : refR γ q 0 = ‖q‖ * Real.cos (γ - ang q) := by
    rw [refR_zero, Real.cos_sub]
    linear_combination Real.cos γ * h0 + Real.sin γ * h1
  have e1 : refR γ q 1 = ‖q‖ * Real.sin (γ - ang q) := by
    rw [refR_one, Real.sin_sub]
    linear_combination Real.sin γ * h0 - Real.cos γ * h1
  refine ⟨?_, ang_unique hn hI e0 e1, (refR γ).norm_map q⟩
  rw [e1]
  exact mul_pos hn (Real.sin_pos_of_mem_Ioo hI)

end Confinement
