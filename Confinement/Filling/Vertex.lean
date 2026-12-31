/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Expand
import Confinement.Filling.Join
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The pair at a vertex, next to one of the two sides

[CM], proof of Lemma 5.1, "Joining at a vertex". The model at the vertex is joined with the pair
along the side, in the region where the angle to the side is between `θ` and `2 θ`.
-/

open Set Metric Filter Topology
open scoped NNReal ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A cutoff function on the line. -/
lemma exists_chi : ∃ (χ : ℝ → ℝ) (C : ℝ), 1 ≤ C ∧ ContDiff ℝ 2 χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
    (∀ t ≤ 1, χ t = 0) ∧ (∀ t, 2 ≤ t → χ t = 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 3, |deriv χ t| ≤ C ∧ |deriv (deriv χ) t| ≤ C := by
  set χ : ℝ → ℝ := fun t ↦ Real.smoothTransition (t - 1) with hχ
  have hs : ContDiff ℝ 2 χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h1 : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.1 (by exact_mod_cast hs)).2.2
  have h2 : Continuous (deriv (deriv χ)) := h1.continuous_deriv (by simp)
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 3)
    h1.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 3)
    h2.continuousOn
  refine ⟨χ, max 1 (max C₁ C₂), le_max_left _ _, hs, fun t ↦ ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, fun t ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith),
    fun t ht ↦ Real.smoothTransition.one_of_one_le (by linarith), fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact (hC₁ t ht).trans (le_max_of_le_right (le_max_left _ _))
  · exact (hC₂ t ht).trans (le_max_of_le_right (le_max_right _ _))

/-- The tangent of the angle, divided by `θ`. -/
noncomputable def tf (θ : ℝ) (q : ℝ²) : ℝ := q 1 / (θ * q 0)

lemma jet_inv {q : ℝ²} (h0 : 0 < q 0) :
    Jet (1 / q 0 ^ 2) (3 / q 0 ^ 3) (fun z : ℝ² ↦ (z 0)⁻¹) q := by
  have d1 : ∀ t : ℝ, deriv (fun x : ℝ ↦ x⁻¹) t = -(t ^ 2)⁻¹ := fun t ↦ by simp
  have d2 : deriv (deriv fun x : ℝ ↦ x⁻¹) (q 0) = 2 / q 0 ^ 3 := by
    have h1 : deriv (fun x : ℝ ↦ x⁻¹) = fun t ↦ -(t ^ 2)⁻¹ := funext d1
    have h2 := (((hasDerivAt_id (q 0)).pow 2).inv (by simpa using h0.ne')).neg
    rw [h1]
    have h3 : deriv (fun t : ℝ ↦ -(t ^ 2)⁻¹) (q 0) = _ := h2.deriv
    rw [h3]
    simp
    field_simp
  have h := (jet_co 0 q).comp le_rfl (φ := fun x ↦ x⁻¹) (contDiffAt_inv ℝ h0.ne')
    (c₁ := 1 / q 0 ^ 2) (c₂ := 2 / q 0 ^ 3) (by
      rw [d1, abs_neg, abs_of_pos (by positivity), one_div]) (by
      rw [d2, abs_of_pos (by positivity)]) (δ := 1 / q 0 ^ 3) (by positivity)
  refine h.mono (by simp) (le_of_eq ?_)
  ring

lemma jet_tf {θ : ℝ} (hθ : 0 < θ) {q : ℝ²} (h0 : 0 < q 0) (h1 : |q 1| ≤ q 0) :
    Jet (2 / (θ * q 0)) (7 / (θ * q 0 ^ 2)) (tf θ) q := by
  have j1 := (jet_co 1 q).mul (jet_inv h0) le_rfl (by positivity) h1 (b' := 1 / q 0)
    (by rw [abs_of_pos (by positivity), one_div]) (δ := 1 / q 0 ^ 2) (by positivity)
  have j2 := (jet_const θ⁻¹ q).mul j1 le_rfl (by positivity) (b := 1 / θ) (b' := 1)
    (by rw [abs_of_pos (by positivity), one_div]) (by
      rw [abs_mul, abs_inv, abs_of_pos h0, ← div_eq_mul_inv, div_le_one h0]
      exact h1) (δ := 1 / (θ * q 0 ^ 2)) (by positivity)
  refine (j2.congr (.of_forall fun z ↦ ?_)).mono (le_of_eq ?_) (le_of_eq ?_)
  · rw [tf, div_eq_mul_inv, mul_inv]
    ring
  · field_simp
    ring
  · field_simp
    ring

/-! ### Changes of gauge -/

/-- The scalar with value `c₀` and slope `p` at the vertex. -/
def gaG (c₀ : ℝ) (p : ℝ² →L[ℝ] ℝ) (G : ℝ² → ℝ) (q : ℝ²) : ℝ := c₀ + p q + G q

/-- The vector field in the corresponding gauge. -/
noncomputable def gaV (p : ℝ² →L[ℝ] ℝ) (v₀ : ℝ²) (B : ℝ² →L[ℝ] ℝ²) (G : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (q : ℝ²) : ℝ² := v₀ + B q + (2 * G q) • (WithLp.toLp 2 fun k ↦ p (e k)) + V q

theorem Germ.gauge {c C K A s M : ℝ} {G : ℝ² → ℝ} {V : ℝ² → ℝ²} {y : ℝ²}
    (h : Germ c C K A s G V y) (c₀ : ℝ) {p : ℝ² →L[ℝ] ℝ} (v₀ : ℝ²) {B : ℝ² →L[ℝ] ℝ²}
    (hB : ∀ d, inner ℝ (B d) d = p d ^ 2) (hp : ‖p‖ ≤ M) (hBM : ‖B‖ ≤ M) (hG : |G y| ≤ M) :
    Germ c C (M + (4 * M * (K + 1) + 1) + K) A s (gaG c₀ p G) (gaV p v₀ B G V) y := by
  have hK := h.jet.nonneg
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  set P : ℝ² := WithLp.toLp 2 fun k ↦ p (e k) with hP
  have hP1 : ∀ d, inner ℝ P d = p d := fun d ↦ by
    rw [clm_co p d, EuclideanSpace.inner_eq_star_dotProduct]
    simp [hP, dotProduct, Fin.sum_univ_two]
    ring
  have hP2 : ‖P‖ ≤ 2 * M := by
    refine (vec_norm_le _).trans ?_
    have : ∀ k, |P k| ≤ M := fun k ↦ by
      have := p.le_of_opNorm_le hp (e k)
      simpa [hP, e] using this
    linarith [this 0, this 1]
  have jp : Jet M 0 (fun q ↦ c₀ + p q) y := by
    have h1 : ∀ z, HasFDerivAt (fun q ↦ c₀ + p q) p z := fun z ↦ p.hasFDerivAt.const_add c₀
    have h2 : fderiv ℝ (fun q ↦ c₀ + p q) = fun _ ↦ p := funext fun z ↦ (h1 z).fderiv
    refine ⟨.of_forall fun z ↦ (h1 z).differentiableAt, by rwa [h2], ?_⟩
    rw [h2]
    exact lp_const _
  have hG' : fderiv ℝ (gaG c₀ p G) y = p + fderiv ℝ G y :=
    ((p.hasFDerivAt.const_add c₀).add h.jet.diff.hasFDerivAt).fderiv
  refine ⟨((jp.add h.jet).mono ?_ (by linarith)), ?_, fun hd d ↦ ?_⟩
  · nlinarith
  · have l1 : Lp M (fun q ↦ v₀ + B q) y := .of_forall fun z ↦ by
      rw [add_sub_add_left_eq_sub, ← map_sub]
      exact B.le_of_opNorm_le hBM _
    have l2 : Lp (2 * (K + 1)) (fun q ↦ 2 * G q) y := by
      filter_upwards [h.jet.lp one_pos] with z hz
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_two, mul_assoc]
      gcongr
    have l3 := l2.smul (lp_const P) le_rfl (by positivity) (B := 2 * M) (by
      rw [abs_mul, abs_two]
      linarith) hP2 one_pos
    refine ((l1.add l3).add h.lV).mono (le_of_eq ?_)
    ring
  · have hw : HasFDerivAt (fun q ↦ v₀ + B q + (2 * G q) • P)
        (B + ((2 : ℝ) • fderiv ℝ G y).smulRight P) y :=
      (B.hasFDerivAt.const_add v₀).add ((h.jet.diff.hasFDerivAt.const_mul 2).smul_const P)
    have hV : DifferentiableAt ℝ V y := by
      refine (hd.sub hw.differentiableAt).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
      simp [gaV, hP]
    have h1 := h.df hV d
    have h2 : HasFDerivAt (gaV p v₀ B G V) _ y := hw.add hV.hasFDerivAt
    rw [qs_eq_inner hV] at h1
    rw [qs_eq_inner hd, hG', h2.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, inner_add_left, inner_smul_left, hP1, hB, RCLike.conj_to_real]
    constructor <;> linarith [h1.1, h1.2]

/-! ### The model near one of the sides -/

/-- The estimates for a model near a side: up to small terms it is `a |q|²`. -/
structure NearRay (C₀ c₀ a : ℝ) (G : ℝ² → ℝ) (V : ℝ² → ℝ²) (q : ℝ²) : Prop where
  val : |G q - a * (q 0 ^ 2 + q 1 ^ 2)| ≤ C₀ * q 1 ^ 4 / q 0 ^ 2
  vec : ∀ j, V q j = knotV a j q
  grad : ‖fderiv ℝ G q‖ ≤ C₀ * q 0
  germ : Germ c₀ C₀ C₀ C₀ (q 1) G V q

section

variable {M ℓ : ℝ} {g : ℝ² → ℝ} {V : ℝ² → ℝ²} {κ m : ℝ → ℝ} {q : ℝ²}

lemma Side.near (S : Side M ℓ g V κ m) (hM : 1 ≤ M) (hℓ : 0 ≤ ℓ) {a μ x : ℝ}
    (ha : |κ 0 - 2 * a| ≤ μ) (hm : |m 0| ≤ μ) (hx : 0 < x) (hxM : x < 1 / M) :
    |κ x - 2 * a| ≤ μ + M * x ∧ |m x| ≤ μ + M * x := by
  have h0 : 0 < 1 / M := by positivity
  have hI : Convex ℝ (Ioo (-(1 / M)) (ℓ + 1 / M)) := convex_Ioo _ _
  have hxI : x ∈ Ioo (-(1 / M)) (ℓ + 1 / M) := ⟨by linarith, by linarith⟩
  have h0I : (0 : ℝ) ∈ Ioo (-(1 / M)) (ℓ + 1 / M) := ⟨by linarith, by linarith⟩
  have l1 := hI.norm_image_sub_le_of_norm_deriv_le (f := κ) (C := M)
    (fun x hx ↦ (S.smooth_κ x hx).differentiableAt (by simp)) (fun x hx ↦ (S.bd_κ x hx).2.1) h0I hxI
  have l2 := hI.norm_image_sub_le_of_norm_deriv_le (f := m) (C := M)
    (fun x hx ↦ (S.smooth_m x hx).differentiableAt (by simp)) (fun x hx ↦ (S.bd_m x hx).2.1) h0I hxI
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx] at l1 l2
  constructor
  · rw [show κ x - 2 * a = (κ x - κ 0) + (κ 0 - 2 * a) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [show m x = (m x - m 0) + m 0 by ring]
    exact (abs_add_le _ _).trans (by linarith)

/-- The difference between the model and the pair along the side. -/
theorem Side.vertex_diff (S : Side M ℓ g V κ m) (hM : 1 ≤ M) (hℓ : 0 ≤ ℓ) {a μ C₀ c₀ θ : ℝ}
    (ha : |κ 0 - 2 * a| ≤ μ) (hm : |m 0| ≤ μ) (hC₀ : 1 ≤ C₀) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 6)
    {G : ℝ² → ℝ} {W : ℝ² → ℝ²} (hq0 : 0 < q 0) (hq1 : 0 < q 1) (hq : q 1 ≤ 3 * θ * q 0)
    (hx : 2 * q 0 < 1 / M) (hsm : μ + M * (2 * q 0) ≤ θ ^ 4) (hN : NearRay C₀ c₀ a G W q) :
    |gaG (g 0) (fderiv ℝ g 0) G q - ordG g κ q| ≤ (81 * C₀ + 21 * M) * θ ^ 4 * q 0 ^ 2 ∧
    ‖fderiv ℝ (ordG g κ) q - fderiv ℝ g 0‖ ≤ 15 * M * q 0 ∧
    ∀ k, |gaV (fderiv ℝ g 0) (V 0) (fderiv ℝ V 0) G W q k - ordV g V κ m q k -
      2 * (gaG (g 0) (fderiv ℝ g 0) G q - ordG g κ q) * fderiv ℝ g 0 (e k)| ≤
        800 * M ^ 2 * θ ^ 4 * q 0 ^ 3 := by
  have hyx : q 1 ≤ q 0 / 2 := by nlinarith
  have hnq : ‖q‖ ≤ 2 * q 0 := by
    refine (vec_norm_le _).trans ?_
    rw [abs_of_pos hq0, abs_of_pos hq1]
    linarith
  have hM0 : 0 < M := by linarith
  have hμ : 0 ≤ μ := (abs_nonneg _).trans ha
  set ε := θ ^ 4 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε]
    exact pow_le_one₀ hθ.le (by linarith)
  have hMq : M * ‖q‖ ≤ M * (2 * q 0) := by gcongr
  obtain ⟨x1, x2, x3⟩ := S.expand hM hℓ ha hm (hnq.trans_lt hx) (hsm.trans' (by linarith)) hε1
  obtain ⟨n1, n2⟩ := S.near hM hℓ ha hm hq0 (by linarith)
  have hle : μ + M * q 0 ≤ ε := by
    have : 0 < M * q 0 := by positivity
    linarith
  replace n1 := n1.trans hle
  replace n2 := n2.trans hle
  have hqN : q ∈ sideN M ℓ := by
    have : 0 < 1 / M := by positivity
    exact ⟨⟨by linarith, by linarith⟩, by rw [abs_of_pos hq1]; linarith⟩
  have k0 := (S.bd_κ _ hqN.1).1
  have h2a : |2 * a| ≤ 2 * M := by
    rw [show 2 * a = κ (q 0) - (κ (q 0) - 2 * a) by ring]
    exact (abs_sub _ _).trans (by linarith)
  -- powers of the norm
  have p2 : ‖q‖ ^ 2 ≤ 4 * q 0 ^ 2 := by
    calc _ ≤ (2 * q 0) ^ 2 := by gcongr
      _ = _ := by ring
  have p3 : ‖q‖ ^ 3 ≤ 8 * q 0 ^ 3 := by
    calc _ ≤ (2 * q 0) ^ 3 := by gcongr
      _ = _ := by ring
  have hval := hN.val
  have hvec := hN.vec
  set x := q 0
  set y := q 1
  have y4 : C₀ * y ^ 4 / x ^ 2 ≤ 81 * C₀ * ε * x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ C₀ * (3 * θ * x) ^ 4 := by gcongr
      _ = _ := by rw [hε]; ring
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · have e1 : gaG (g 0) (fderiv ℝ g 0) G q - ordG g κ q = (G q - a * (x ^ 2 + y ^ 2)) -
        (g q - g 0 - fderiv ℝ g 0 q - a * x ^ 2) - 1 / 2 * (κ x - 2 * a) * y ^ 2 := by
      simp only [gaG, ordG, ordL]
      ring
    have t1 : |1 / 2 * (κ x - 2 * a) * y ^ 2| ≤ 1 / 2 * ε * x ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg y)]
      gcongr
      linarith
    have t2 : 5 * M * ε * ‖q‖ ^ 2 ≤ 5 * M * ε * (4 * x ^ 2) := by gcongr
    rw [e1]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (hval.trans y4)
      (x1.trans t2))) t1).trans ?_)
    have h1 : 0 ≤ ε * x ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_right hM h1
    linarith
  · obtain ⟨jL, -⟩ := S.jet_L hM hqN hq1
    have e1 : fderiv ℝ (ordG g κ) q = fderiv ℝ g q + fderiv ℝ (ordL κ) q :=
      ((S.jet_g hM hqN).diff.hasFDerivAt.add jL.diff.hasFDerivAt).fderiv
    have e2 : fderiv ℝ (ordG g κ) q - fderiv ℝ g 0 = (fderiv ℝ g q - fderiv ℝ g 0 -
        (2 * a * x) • co 0) + (2 * a * x) • co 0 + fderiv ℝ (ordL κ) q := by
      rw [e1]
      abel
    have t1 : ‖(2 * a * x) • co 0‖ ≤ 2 * M * x := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hq0]
      calc _ ≤ 2 * M * x * 1 := by
            gcongr
            exact norm_co_le 0
        _ = _ := by ring
    rw [e2]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add x2 t1) jL.d1).trans ?_)
    have t2 : 5 * M * ε * ‖q‖ ≤ 5 * M * 1 * (2 * x) := by gcongr
    have t3 : 3 * M * y ≤ 3 * M * (x / 2) := by gcongr
    have t4 : 0 < M * x := by positivity
    linarith
  · have x3k := x3 k
    -- the gradient of `g`
    have g1 : |fderiv ℝ g q (e k) - fderiv ℝ g 0 (e k) - 2 * a * x * (if k = 0 then 1 else 0)| ≤
        10 * M * ε * x := by
      have h2 := ContinuousLinearMap.le_of_opNorm_le _ x2 (e k)
      have h3 : ‖(e k : ℝ²)‖ = 1 := by simp [e]
      have h5 : co 0 (e k) = if k = 0 then 1 else 0 := by fin_cases k <;> simp [e]
      rw [h3, mul_one, Real.norm_eq_abs] at h2
      simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h5] at h2
      refine h2.trans ?_
      calc _ ≤ 5 * M * ε * (2 * x) := by gcongr
        _ = _ := by ring
    set pk := fderiv ℝ g 0 (e k)
    set gk := fderiv ℝ g q (e k)
    have hyx' : y ≤ x := by linarith
    have ty : |κ x * y ^ 2 * (gk - pk - 2 * a * x * (if k = 0 then 1 else 0))| ≤
        M * x ^ 2 * (10 * M * ε * x) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y)]
      gcongr
    have t3 : 90 * M ^ 2 * ε * ‖q‖ ^ 3 ≤ 90 * M ^ 2 * ε * (8 * x ^ 3) := by gcongr
    replace x3k := x3k.trans t3
    have hX : 0 ≤ ε * x ^ 3 := by positivity
    have hX1 : ε * x ^ 3 ≤ M * (ε * x ^ 3) := le_mul_of_one_le_left hX hM
    have hX2 : M * (ε * x ^ 3) ≤ M ^ 2 * (ε * x ^ 3) := by
      have := mul_le_mul_of_nonneg_left hX1 hM0.le
      linarith
    have e0 : gaV (fderiv ℝ g 0) (V 0) (fderiv ℝ V 0) G W q k - ordV g V κ m q k -
        2 * (gaG (g 0) (fderiv ℝ g 0) G q - ordG g κ q) * pk = knotV a k q -
        ordW κ m k q - (V q k - V 0 k - fderiv ℝ V 0 q k - 2 * (g q - g 0 - fderiv ℝ g 0 q) * pk) -
          κ x * y ^ 2 * (gk - pk) := by
      rw [← hvec k]
      simp only [gaV, gaG, ordG, ordV, ordL, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e0]
    have mk : |κ x ^ 2 * m x| ≤ M ^ 2 * ε := by
      rw [abs_mul, abs_pow]
      gcongr
    fin_cases k
    · simp only [Fin.zero_eta, ite_true, knotV, ordW, mul_one] at x3k ty ⊢
      have t4 : |2 * a * x * y ^ 2 * (κ x - 2 * a)| ≤ 2 * M * x * x ^ 2 * ε := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hq0, abs_of_nonneg (sq_nonneg y)]
        gcongr
      have t5 : |κ x ^ 2 * m x * y ^ 3| ≤ M ^ 2 * ε * x ^ 3 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < y ^ 3)]
        gcongr
      rw [abs_le] at x3k ty t4 t5 ⊢
      constructor <;> linarith
    · simp only [Fin.mk_one, one_ne_zero, ite_false, knotV, ordW, mul_zero, sub_zero] at x3k ty ⊢
      have t4 : |(κ x - 2 * a) * (κ x + 2 * a) * y ^ 3| ≤ ε * (3 * M) * x ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < y ^ 3)]
        gcongr
        exact (abs_add_le _ _).trans (by linarith)
      have t5 : |κ x ^ 2 * m x * m x * y ^ 3| ≤ M ^ 2 * ε * 1 * x ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < y ^ 3)]
        gcongr
        exact n2.trans hε1
      rw [abs_le] at x3k ty t4 t5 ⊢
      constructor <;> linarith

lemma model_val_le {C₀ a x y G : ℝ} (hM : 1 ≤ M) (hC₀ : 1 ≤ C₀) (hx : 0 < x) (hy : 0 < y)
    (hyx : y ≤ x / 2) (r2 : x * (8 * M * C₀) ≤ 1) (h5 : |a| ≤ M)
    (h1 : |G - a * (x ^ 2 + y ^ 2)| ≤ C₀ * y ^ 4 / x ^ 2) : |G| ≤ M := by
  have h9 : x * C₀ ≤ 1 / 8 := by
    have : x * C₀ * 1 ≤ x * C₀ * M := by gcongr
    linarith
  have h7 : x ≤ 1 / 8 := by
    have : x * 1 ≤ x * C₀ := by gcongr
    linarith
  have h2 : C₀ * y ^ 4 / x ^ 2 ≤ C₀ * x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ C₀ * x ^ 4 := by gcongr; linarith
      _ = _ := by ring
  have h3 : C₀ * x ^ 2 ≤ 1 / 8 := by
    calc C₀ * x ^ 2 = x * C₀ * x := by ring
      _ ≤ 1 / 8 * 1 := by gcongr; linarith
      _ = _ := by ring
  have h6 : x ^ 2 + y ^ 2 ≤ 1 / 2 := by nlinarith
  have h8 : |a * (x ^ 2 + y ^ 2)| ≤ M * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + y ^ 2)]
    gcongr
  have h10 := abs_sub_abs_le_abs_sub G (a * (x ^ 2 + y ^ 2))
  linarith

set_option maxHeartbeats 1000000 in
-- one long proof, with many estimates in the same context
/-- The pair at a vertex, next to one of the sides. -/
theorem exists_vertex (hM : 1 ≤ M) {C₀ c₀ : ℝ} (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) :
    ∃ χ : ℝ → ℝ, (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ (∀ t ≤ 1, χ t = 0) ∧ (∀ t, 2 ≤ t → χ t = 1) ∧
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∀ θ, 0 < θ → θ ≤ θ₁ → ∃ μ ρ c C K : ℝ, 0 < μ ∧ 0 < ρ ∧ 0 < c ∧ 0 < C ∧
      0 < K ∧ ∀ (ℓ : ℝ) (g : ℝ² → ℝ) (V : ℝ² → ℝ²) (κ m : ℝ → ℝ), Side M ℓ g V κ m → 0 ≤ ℓ →
      ∀ a : ℝ, |κ 0 - 2 * a| ≤ μ → |m 0| ≤ μ → ∀ (G : ℝ² → ℝ) (W : ℝ² → ℝ²) (q : ℝ²),
        0 < q 0 → 0 < q 1 → q 1 ≤ 3 * θ * q 0 → q 0 ≤ ρ → NearRay C₀ c₀ a G W q →
        Germ c C K K (q 1) (bl (fun q ↦ χ (tf θ q)) (ordG g κ) (gaG (g 0) (fderiv ℝ g 0) G))
          (blV (fun q ↦ χ (tf θ q)) (ordV g V κ m)
            (gaV (fderiv ℝ g 0) (V 0) (fderiv ℝ V 0) G W)) q := by
  obtain ⟨χ, Cχ, hCχ, hχ, hχ01, hχ0, hχ1, hχd⟩ := exists_chi
  obtain ⟨σ, K₁, hσ, hσ1, hK₁, hord⟩ := exists_ord_germ hM
  refine ⟨χ, hχ01, hχ0, hχ1, ?_⟩
  have hM0 : 0 < M := by linarith
  -- one large constant
  set B : ℝ := 900 * M ^ 2 * C₀ * Cχ with hB
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hCC : 1 ≤ C₀ * Cχ := by nlinarith
  have hMC : 1 ≤ M ^ 2 * C₀ := by nlinarith
  have b1 : 900 * M ^ 2 ≤ B := by rw [hB]; nlinarith
  have b2 : 900 * C₀ ≤ B := by
    have h1 : 1 ≤ M ^ 2 * Cχ := by nlinarith
    rw [hB]; nlinarith
  have b3 : 900 * Cχ ≤ B := by rw [hB]; nlinarith
  have hB1 : 1 ≤ B := by linarith
  set cc := min (1 / (2 * M ^ 2)) c₀ with hcc
  have hcc0 : 0 < cc := by positivity
  refine ⟨min (1 / 6) (cc / (10 * B ^ 4)), by positivity, fun θ hθ hθ1 ↦ ?_⟩
  have hθ6 : θ ≤ 1 / 6 := hθ1.trans (min_le_left _ _)
  have hθc : 10 * B ^ 4 * θ ≤ cc := by
    have := hθ1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set Q := 20 * B ^ 4 / θ ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  set KE := M + (4 * M * (C₀ + 1) + 1) + C₀ with hKE
  set Km := max K₁ (max KE C₀) with hKm
  set CC := max (2 * M ^ 2) C₀ with hCCd
  have hKm0 : 0 < Km := by have := le_max_left K₁ (max KE C₀); linarith
  have hCC0 : 0 < CC := by have := le_max_right (2 * M ^ 2) C₀; linarith
  set ρ := min (θ ^ 4 / (4 * M)) (min (1 / (8 * M * C₀)) σ) with hρ
  refine ⟨θ ^ 4 / 2, ρ, cc / 2, CC + Q + cc, 3 * Km + Q + 1, by positivity, by positivity,
    by positivity, by positivity, by positivity,
    fun ℓ g V κ m S hℓ a ha hm G W q hq0 hq1 hq hqρ hN ↦ ?_⟩
  have r1 : q 0 ≤ θ ^ 4 / (4 * M) := hqρ.trans (min_le_left _ _)
  have r2 : q 0 ≤ 1 / (8 * M * C₀) := hqρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have r3 : q 0 ≤ σ := hqρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at r1 r2
  have hsm : θ ^ 4 / 2 + M * (2 * q 0) ≤ θ ^ 4 := by linarith
  have r4 : 8 * M * q 0 ≤ 1 := by
    have : 8 * M * q 0 * 1 ≤ 8 * M * q 0 * C₀ := by gcongr
    linarith
  have hx : 2 * q 0 < 1 / M := by
    rw [lt_div_iff₀ hM0]
    linarith
  have hyx : q 1 ≤ q 0 / 2 := by nlinarith
  have hqN : q ∈ sideN M ℓ := by
    have : 0 < 1 / M := by positivity
    exact ⟨⟨by linarith, by linarith⟩, by rw [abs_of_pos hq1]; linarith⟩
  have h0N : (0 : ℝ²) ∈ sideN M ℓ := by
    have : 0 < 1 / M := by positivity
    exact ⟨⟨by simpa using this, by simpa using (by linarith : 0 < ℓ + 1 / M)⟩, by simpa using this⟩
  obtain ⟨gP, dP⟩ := hord ℓ g V κ m S q hqN hq1 (by linarith)
  have gP' : Germ cc CC Km Km (q 1) (ordG g κ) (ordV g V κ m) q :=
    gP.mono (le_max_left _ _) (le_max_left _ _) (by gcongr; exact min_le_left _ _)
      (by gcongr; exact le_max_left _ _)
  have hhalf : Germ (cc / 2) (CC + Q + cc) (3 * Km + Q + 1) (3 * Km + Q + 1) (q 1) (ordG g κ)
      (ordV g V κ m) q := gP'.mono (by linarith) (by linarith) (by gcongr; linarith)
        (by gcongr; linarith)
  have hθq : 0 < θ * q 0 := by positivity
  rcases lt_or_ge (q 1) (θ * q 0) with ht | ht
  · -- close to the side the pair is not changed
    have hev : ∀ᶠ z in 𝓝 q, χ (tf θ z) = 0 := by
      have h1 : ContinuousAt (tf θ) q :=
        (jet_tf hθ hq0 (by rw [abs_of_pos hq1]; linarith)).diff.continuousAt
      have h2 : tf θ q < 1 := by rwa [tf, div_lt_one hθq]
      filter_upwards [h1.eventually_lt continuousAt_const h2] with z hz using hχ0 _ hz.le
    refine hhalf.congr (hev.mono fun z hz ↦ ?_) (hev.mono fun z hz ↦ ?_)
    · simp [bl, hz]
    · simp [blV, hz]
  obtain ⟨d1, d2, d3⟩ := S.vertex_diff hM hℓ ha hm hC₀ hθ hθ6 hq0 hq1 hq hx hsm hN
  have hθ41 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
  have hq01 : q 0 ≤ 1 := by linarith
  -- the model in the gauge of the vertex
  have hGq : |G q| ≤ M := by
    have h1 := (S.bd_κ 0 (by simpa using h0N.1)).1
    refine model_val_le hM hC₀ hq0 hq1 hyx r2 ?_ hN.val
    have h4 : |2 * a| ≤ 2 * M := by
      rw [show 2 * a = κ 0 - (κ 0 - 2 * a) by ring]
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_two] at h4
    linarith
  have hBs : ∀ d, inner ℝ (fderiv ℝ V 0 d) d = fderiv ℝ g 0 d ^ 2 := fun d ↦ by
    have := S.exact 0 h0N d
    rw [qs_eq_inner ((S.smooth_V 0 h0N).differentiableAt (by simp))] at this
    linarith
  have gE := hN.germ.gauge (g 0) (V 0) hBs (S.grad_g 0 h0N) (S.grad_V 0 h0N) hGq
  have gE' : Germ cc CC Km Km (q 1) (gaG (g 0) (fderiv ℝ g 0) G)
      (gaV (fderiv ℝ g 0) (V 0) (fderiv ℝ V 0) G W) q :=
    gE.mono (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
      (by gcongr; exact min_le_right _ _) (by gcongr; exact le_max_right _ _)
  -- the cutoff function
  have jt := jet_tf hθ hq0 (by rw [abs_of_pos hq1]; linarith)
  have htI : tf θ q ∈ Icc (0 : ℝ) 3 := by
    rw [tf]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hθq]
    linarith
  set x := q 0
  set y := q 1
  have jη : Jet (B / (θ * x)) (B / (θ ^ 2 * x ^ 2)) (fun q ↦ χ (tf θ q)) q := by
    refine (jt.comp (by positivity) hχ.contDiffAt (hχd _ htI).1 (hχd _ htI).2
      (δ := 1 / (θ ^ 2 * x ^ 2)) (by positivity)).mono ?_ ?_
    · rw [← mul_div_assoc]
      gcongr
      linarith
    · have e1 : Cχ * (7 / (θ * x ^ 2)) + Cχ * (2 / (θ * x)) ^ 2 + 1 / (θ ^ 2 * x ^ 2) =
          (7 * Cχ * θ + 4 * Cχ + 1) / (θ ^ 2 * x ^ 2) := by
        field_simp
        ring
      rw [e1]
      gcongr
      nlinarith
  have dE : fderiv ℝ (gaG (g 0) (fderiv ℝ g 0) G) q - fderiv ℝ g 0 = fderiv ℝ G q := by
    have h1 : fderiv ℝ (gaG (g 0) (fderiv ℝ g 0) G) q = fderiv ℝ g 0 + fderiv ℝ G q :=
      (((fderiv ℝ g 0).hasFDerivAt.const_add (g 0)).add hN.germ.jet.diff.hasFDerivAt).fderiv
    rw [h1, add_sub_cancel_left]
  have hx3 : 0 ≤ θ ^ 4 * x ^ 3 := by positivity
  have hx2 : 0 ≤ θ ^ 4 * x ^ 2 := by positivity
  have hx32 : θ ^ 4 * x ^ 3 ≤ θ ^ 4 * x ^ 2 := by
    gcongr ?_ * ?_
    exact pow_le_pow_of_le_one hq0.le hq01 (by norm_num)
  have uB : |gaG (g 0) (fderiv ℝ g 0) G q - ordG g κ q| ≤ B * θ ^ 4 * x ^ 2 := by
    refine d1.trans ?_
    gcongr
    have := mul_le_mul_of_nonneg_left hMM (by norm_num : (0 : ℝ) ≤ 21)
    linarith
  have wB : ∀ k, |gaV (fderiv ℝ g 0) (V 0) (fderiv ℝ V 0) G W q k - ordV g V κ m q k -
      2 * (gaG (g 0) (fderiv ℝ g 0) G q - ordG g κ q) * fderiv ℝ g 0 (e k)| ≤
      B * θ ^ 4 * x ^ 3 := fun k ↦ by
    refine (d3 k).trans ?_
    gcongr
    linarith
  have vB : ‖gaV (fderiv ℝ g 0) (V 0) (fderiv ℝ V 0) G W q - ordV g V κ m q‖ ≤
      6 * B ^ 2 * θ ^ 4 * x ^ 2 := by
    have hk : ∀ k, |(gaV (fderiv ℝ g 0) (V 0) (fderiv ℝ V 0) G W q - ordV g V κ m q) k| ≤
        3 * B ^ 2 * θ ^ 4 * x ^ 2 := fun k ↦ by
      have h1 := wB k
      have h2 : |fderiv ℝ g 0 (e k)| ≤ B := by
        have h3 := (fderiv ℝ g 0).le_of_opNorm_le (S.grad_g 0 h0N) (e k)
        have h4 : |fderiv ℝ g 0 (e k)| ≤ M := by simpa [e] using h3
        linarith
      have h3 : |2 * (gaG (g 0) (fderiv ℝ g 0) G q - ordG g κ q) * fderiv ℝ g 0 (e k)| ≤
          2 * (B * θ ^ 4 * x ^ 2) * B := by
        rw [abs_mul, abs_mul, abs_two]
        gcongr
      have h5 : B * θ ^ 4 * x ^ 3 ≤ B ^ 2 * θ ^ 4 * x ^ 2 := by
        have h6 : B ≤ B ^ 2 := by nlinarith
        calc _ = B * (θ ^ 4 * x ^ 3) := by ring
          _ ≤ B ^ 2 * (θ ^ 4 * x ^ 2) := by gcongr
          _ = _ := by ring
      rw [PiLp.sub_apply]
      rw [abs_le] at h1 h3 ⊢
      constructor <;> linarith
    refine (vec_norm_le _).trans ((add_le_add (hk 0) (hk 1)).trans (le_of_eq (by ring)))
  have hy2 : θ ^ 2 * x ^ 2 ≤ y ^ 2 := by
    rw [← mul_pow]
    gcongr
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
  have hB34 : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB24 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  refine (gP'.bl gE' hKm0.le hcc0.le jη (by positivity) (by positivity) (fun z ↦ hχ01 _)
      dP (fderiv ℝ g 0) (P := B * x) (u := B * θ ^ 4 * x ^ 2) (w := B * θ ^ 4 * x ^ 3)
      (v := 6 * B ^ 2 * θ ^ 4 * x ^ 2) (Q := Q) (by positivity) ?_ ?_ uB wB vB ?_ ?_ ?_ ?_)
  · refine d2.trans ?_
    gcongr
    linarith
  · rw [dE]
    refine hN.grad.trans ?_
    gcongr
    linarith
  · have e1 : B / (θ * x) * (2 * (B * θ ^ 4 * x ^ 3) + 2 * (B * x) * (B * θ ^ 4 * x ^ 2) +
        B / (θ * x) * (B * θ ^ 4 * x ^ 2) ^ 2) =
        (2 * B ^ 2 + 2 * B ^ 3 + B ^ 4 * θ ^ 3) * θ * (θ ^ 2 * x ^ 2) := by
      field_simp
    rw [e1]
    have h1 : B ^ 4 * θ ^ 3 ≤ B ^ 4 * 1 := by
      gcongr
      exact pow_le_one₀ hθ.le (by linarith)
    calc _ ≤ (5 * B ^ 4) * θ * (θ ^ 2 * x ^ 2) := by gcongr; linarith
      _ ≤ (5 * B ^ 4) * θ * y ^ 2 := by gcongr
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right hθc (sq_nonneg y)
          linarith
  · calc 4 * (B * x) ^ 2 = 4 * B ^ 2 / θ ^ 2 * (θ ^ 2 * x ^ 2) := by field_simp
      _ ≤ Q * y ^ 2 := by
          rw [hQ]
          gcongr
          linarith
  · have e1 : B * θ ^ 4 * x ^ 2 * (B / (θ ^ 2 * x ^ 2)) + 4 * (B / (θ * x)) * (B * x) =
        (B ^ 2 * θ ^ 4 + 4 * B ^ 2 * θ) / θ ^ 2 := by
      field_simp
    rw [e1, hQ]
    gcongr
    have h1 : B ^ 2 * θ ^ 4 ≤ B ^ 2 * 1 := by gcongr
    have h2 : 4 * B ^ 2 * θ ≤ 4 * B ^ 2 * 1 := by gcongr; linarith
    linarith
  · have e1 : 2 * (B / (θ * x)) * (6 * B ^ 2 * θ ^ 4 * x ^ 2) +
        B * θ ^ 4 * x ^ 2 * (B / (θ * x)) = (12 * B ^ 3 * x + B ^ 2 * x) * θ ^ 5 / θ ^ 2 := by
      field_simp
      ring
    rw [e1, hQ]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : θ ^ 5 ≤ 1 := pow_le_one₀ hθ.le (by linarith)
    calc _ ≤ (12 * B ^ 3 * 1 + B ^ 2 * 1) * 1 := by gcongr
      _ ≤ _ := by linarith

end

end Confinement
