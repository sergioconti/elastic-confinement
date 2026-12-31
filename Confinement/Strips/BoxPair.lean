/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Seams
import Confinement.Strips.Boxes

/-!
# The data in the reference boxes

[CM], Section 6.1. The boxes are sheared, so that they are rectangles. On the side with sign `s` of
the line `η = 0` the old crease is `(s η² / 2 + P, (0, η³ / 3) + Q)`, with `P` small in `C²` and `Q`
small in `C¹`. For `|X| ≥ 1/4` it is exact, and has the form of `Seams.lean`, with parameters which
may be different on the two sides. This is necessary in the middle tooth, where the width of the
crease has different slopes at the two seams. All bounds are uniform, and the distance to the
reference data is at most `C δ`.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Bx

/-- A neighborhood of the boxes. -/
def U : Set ℝ² := {q | |q 0| < 2 ∧ |q 1| < 4}

/-- The seams are at `X = ps e`; `false` is the left one. -/
def ps (e : Bool) : ℝ := bif e then 1 else -1

lemma ps_sq (e : Bool) : ps e * ps e = 1 := by cases e <;> norm_num [ps]

/-- The parameters of the crease at a seam: the width at the seam, its slope, the shift, the slope
of the scalar, and an infinitesimal rigid motion. -/
structure Nr where
  w : ℝ
  a : ℝ
  b : ℝ
  k : ℝ
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ

/-- All parameters are close to the ones of the reference crease. -/
structure Nr.Ok (N : Nr) (δ : ℝ) : Prop where
  w : |N.w - 1| ≤ δ
  a : |N.a| ≤ δ
  b : |N.b| ≤ δ
  k : |N.k| ≤ δ
  c₀ : |N.c₀| ≤ δ
  c₁ : |N.c₁| ≤ δ
  c₂ : |N.c₂| ≤ δ

/-- The crease at a seam, as a function of the distance `y` to the seam and of `η`. -/
noncomputable def Nr.g (N : Nr) (s y η : ℝ) : ℝ :=
  s * ((η - N.b * y) ^ 2 * (N.w + N.a * y)⁻¹ / 2) + N.k * y

/-- The components of the vector; `t` is the sign of the derivative of `y` with respect to `X`. -/
noncomputable def Nr.v₀ (N : Nr) (t s y η : ℝ) : ℝ := t * (s * N.k *
    ((η - N.b * y) ^ 2 * (N.w + N.a * y)⁻¹) - N.b * ((η - N.b * y) ^ 3 * (N.w + N.a * y)⁻¹ ^ 2) /
    3 - N.a * ((η - N.b * y) ^ 4 * (N.w + N.a * y)⁻¹ ^ 3) / 12 + N.k ^ 2 * y) + N.c₀ + N.c₂ * η

noncomputable def Nr.v₁ (N : Nr) (t y η : ℝ) : ℝ :=
  (η - N.b * y) ^ 3 * (N.w + N.a * y)⁻¹ ^ 2 / 3 + N.c₁ - t * N.c₂ * y

/-- The parameters. -/
structure Par where
  δ : ℝ
  N : Bool → Nr
  P : ℝ → ℝ² → ℝ
  Q : ℝ → Fin 2 → ℝ² → ℝ
  hδ : 0 ≤ δ
  hδ1 : δ ≤ 1 / 100
  hN : ∀ e, (N e).Ok δ
  dP : ∀ s,
    (s = 1 ∨ s = -1) → ∀ q ∈ U, DifferentiableAt ℝ (P s) q ∧ DifferentiableAt ℝ (fderiv ℝ (P s)) q
  dQ : ∀ s, (s = 1 ∨ s = -1) → ∀ j, ∀ q ∈ U, DifferentiableAt ℝ (Q s j) q
  bP : ∀ s, (s = 1 ∨ s = -1) →
    ∀ q ∈ U, |P s q| ≤ δ ∧ ‖fderiv ℝ (P s) q‖ ≤ δ ∧ ‖fderiv ℝ (fderiv ℝ (P s)) q‖ ≤ δ
  bQ : ∀ s, (s = 1 ∨ s = -1) → ∀ j, ∀ q ∈ U, |Q s j q| ≤ δ ∧ ‖fderiv ℝ (Q s j) q‖ ≤ δ
  /-- the form at the seams -/
  ex : ∀ s, (s = 1 ∨ s = -1) → ∀ e, ∀ q ∈ U, 1 / 4 ≤ ps e * q 0 →
    s * (q 1 ^ 2 / 2) + P s q = (N e).g s (1 - ps e * q 0) (q 1) ∧
    Q s 0 q = (N e).v₀ (-ps e) s (1 - ps e * q 0) (q 1) ∧
    q 1 ^ 3 / 3 + Q s 1 q = (N e).v₁ (-ps e) (1 - ps e * q 0) (q 1)
  /-- the defect of the old crease -/
  df : ∀ s, (s = 1 ∨ s = -1) → ∀ q ∈ U, ∀ d : ℝ², |qs (fun q ↦ s * (q 1 ^ 2 / 2) + P s q) (fun j q ↦
    (if j = 0 then 0 else q 1 ^ 3 / 3) + Q s j q) q d| ≤ δ * ‖d‖ ^ 2 ∧ (1 / 4 < |q 0| → qs (fun q ↦
    s * (q 1 ^ 2 / 2) + P s q) (fun j q ↦ (if j = 0 then 0 else q 1 ^ 3 / 3) + Q s j q) q d = 0)

/-- The condition in the box at the end. -/
def Par.Flat (p : Par) : Prop :=
  ∀ e, (p.N e).k = 0 ∧ (p.N e).c₀ = 0 ∧ (p.N e).c₁ = 0 ∧ (p.N e).c₂ = 0

/-- The old crease. -/
noncomputable def gC (s : ℝ) (p : Par) (q : ℝ²) : ℝ := s * (q 1 ^ 2 / 2) + p.P s q
noncomputable def vC (s : ℝ) (j : Fin 2) (p : Par) (q : ℝ²) : ℝ :=
  (if j = 0 then 0 else q 1 ^ 3 / 3) + p.Q s j q

lemma hasFDerivAt_ref (s : ℝ) (q : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ s * (q 1 ^ 2 / 2)) ((s * q 1) • co 1) q := by
  refine ((((hasFDerivAt_co 1 q).pow 2).mul_const (1 / 2)).const_mul s).congr_fderiv ?_
    |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · ext v
    simp
    ring
  · change s * (y 1 ^ 2 / 2) = s * (y 1 ^ 2 * (1 / 2))
    ring

lemma hasFDerivAt_ref' (q : ℝ²) : HasFDerivAt (fun q : ℝ² ↦ q 1 ^ 3 / 3) ((q 1 ^ 2) • co 1) q := by
  refine (((hasFDerivAt_co 1 q).pow 3).mul_const (1 / 3)).congr_fderiv ?_ |>.congr_of_eventuallyEq
    (.of_forall fun y ↦ ?_)
  · ext v
    simp
    ring
  · change y 1 ^ 3 / 3 = y 1 ^ 3 * (1 / 3)
    ring

lemma ref_exact {s : ℝ} (hs : s = 1 ∨ s = -1) (q d : ℝ²) : qs (fun q ↦ s * (q 1 ^ 2 / 2) + (0 : ℝ))
    (fun j q ↦ (if j = 0 then 0 else q 1 ^ 3 / 3) + (0 : ℝ)) q d = 0 := by
  have h0 : HasFDerivAt (fun q : ℝ² ↦ (if (0 : Fin 2) = 0 then 0 else q 1 ^ 3 / 3) + (0 : ℝ))
      (0 : ℝ² →L[ℝ] ℝ) q := by
    simpa using hasFDerivAt_const (0 : ℝ) q
  have h1 : HasFDerivAt (fun q : ℝ² ↦ (if (1 : Fin 2) = 0 then 0 else q 1 ^ 3 / 3) + (0 : ℝ))
      ((q 1 ^ 2) • co 1) q := by
    simpa using hasFDerivAt_ref' q
  rw [qs, h0.fderiv, h1.fderiv, ((hasFDerivAt_ref s q).add_const 0).fderiv]
  rcases hs with rfl | rfl <;> simp <;> ring

/-- The reference parameters. -/
noncomputable def Par.ref : Par where
  δ := 0
  N := fun _ ↦ ⟨1, 0, 0, 0, 0, 0, 0⟩
  P := fun _ _ ↦ 0
  Q := fun _ _ _ ↦ 0
  hδ := le_rfl
  hδ1 := by norm_num
  hN := fun _ ↦ by constructor <;> simp
  dP := fun _ _ q _ ↦ ⟨differentiableAt_const _, by
    rw [show fderiv ℝ (fun _ : ℝ² ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun x ↦ fderiv_const_apply _]
    exact differentiableAt_const _⟩
  dQ := fun _ _ _ _ _ ↦ differentiableAt_const _
  bP := fun _ _ q _ ↦ by
    have h : fderiv ℝ (fun _ : ℝ² ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun x ↦ fderiv_const_apply _
    rw [h, fderiv_const_apply]
    exact ⟨by simp, by simp, le_of_eq norm_zero⟩
  bQ := fun _ _ _ _ _ ↦ by simp
  ex := fun s _ e q _ _ ↦ by simp [Nr.g, Nr.v₀, Nr.v₁]
  df := fun s hs q _ d ↦ by
    have h := ref_exact hs q d
    exact ⟨by rw [h]; simp, fun _ ↦ h⟩

lemma isOpen_U : IsOpen U := (isOpen_lt (co 0).continuous.abs continuous_const).inter
    (isOpen_lt (co 1).continuous.abs continuous_const)

lemma convex_U : Convex ℝ U := by
  intro p hp q hq a b ha hb hab
  have h1 := abs_lt.1 hp.1
  have h2 := abs_lt.1 hp.2
  have h3 := abs_lt.1 hq.1
  have h4 := abs_lt.1 hq.2
  obtain rfl : b = 1 - a := by linarith
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] <;> rcases eq_or_lt_of_le ha with rfl | ha <;> nlinarith

/-! ### Uniform bounds -/

/-- Uniformly bounded, uniformly Lipschitz, and close to the reference function for small `δ`. -/
def UC (F : Par → ℝ² → ℝ) : Prop :=
  ∃ K, 1 ≤ K ∧ ∀ p, BL K (F p) U ∧ ∀ q ∈ U, |F p q - F .ref q| ≤ K * p.δ

lemma UC.add {F G : Par → ℝ² → ℝ} (hF : UC F) (hG : UC G) : UC fun p q ↦ F p q + G p q := by
  obtain ⟨K, hK, h1⟩ := hF
  obtain ⟨K', hK', h2⟩ := hG
  refine ⟨K + K', by linarith, fun p ↦ ⟨⟨fun q hq ↦ ?_, fun q hq q' hq' ↦ ?_⟩, fun q hq ↦ ?_⟩⟩
  · exact (abs_add_le _ _).trans (add_le_add ((h1 p).1.1 q hq) ((h2 p).1.1 q hq))
  · rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ((h1 p).1.2 q hq q' hq') ((h2 p).1.2 q hq q' hq'))
  · rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ((h1 p).2 q hq) ((h2 p).2 q hq))

lemma UC.mul {F G : Par → ℝ² → ℝ} (hF : UC F) (hG : UC G) : UC fun p q ↦ F p q * G p q := by
  obtain ⟨K, hK, h1⟩ := hF
  obtain ⟨K', hK', h2⟩ := hG
  have hp : 1 ≤ K * K' := one_le_mul_of_one_le_of_one_le hK hK'
  refine ⟨2 * (K * K'), by linarith, fun p ↦ ⟨(h1 p).1.mul (h2 p).1 hK hK', fun q hq ↦ ?_⟩⟩
  rw [show F p q * G p q - F .ref q * G .ref q =
    F p q * (G p q - G .ref q) + (F p q - F .ref q) * G .ref q by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have e1 : |F p q| * |G p q - G .ref q| ≤ K * (K' * p.δ) :=
    mul_le_mul ((h1 p).1.1 q hq) ((h2 p).2 q hq) (abs_nonneg _) (by linarith)
  have e2 : |F p q - F .ref q| * |G .ref q| ≤ K * p.δ * K' :=
    mul_le_mul ((h1 p).2 q hq) ((h2 .ref).1.1 q hq) (abs_nonneg _) (by have := p.hδ; positivity)
  linarith

/-- Functions without parameters. -/
lemma UC.of {f : ℝ² → ℝ} {K : ℝ} (h : BL K f U) : UC fun _ ↦ f := by
  refine ⟨max K 1, le_max_right _ _, fun p ↦ ⟨h.mono (le_max_left _ _), fun q _ ↦ ?_⟩⟩
  rw [sub_self, abs_zero]
  exact mul_nonneg (by positivity) p.hδ

lemma UC.const (c : ℝ) : UC fun _ _ ↦ c :=
  UC.of (K := |c|) ⟨fun _ _ ↦ le_rfl, fun q _ q' _ ↦ by rw [sub_self, abs_zero]; positivity⟩

lemma UC.neg {F : Par → ℝ² → ℝ} (hF : UC F) : UC fun p q ↦ -F p q := by
  simpa using (UC.const (-1)).mul hF

lemma UC.sub {F G : Par → ℝ² → ℝ} (hF : UC F) (hG : UC G) : UC fun p q ↦ F p q - G p q := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

lemma UC.pow {F : Par → ℝ² → ℝ} (hF : UC F) (n : ℕ) : UC fun p q ↦ F p q ^ n := by
  induction n with
  | zero => simpa using UC.const 1
  | succ n ih => simpa [pow_succ] using ih.mul hF

lemma UC.div {F : Par → ℝ² → ℝ} (hF : UC F) (c : ℝ) : UC fun p q ↦ F p q / c := by
  simpa [div_eq_mul_inv] using hF.mul (UC.const c⁻¹)

lemma uc_X : UC fun _ q ↦ q 0 :=
  UC.of (K := 2) ⟨fun q hq ↦ hq.1.le, fun q _ q' _ ↦ by
    have h : |q 0 - q' 0| ≤ ‖q - q'‖ := abs_coord_le (q - q') 0
    change |q 0 - q' 0| ≤ _
    linarith [norm_nonneg (q - q')]⟩

lemma uc_Y : UC fun _ q ↦ q 1 :=
  UC.of (K := 4) ⟨fun q hq ↦ hq.2.le, fun q _ q' _ ↦ by
    have h : |q 1 - q' 1| ≤ ‖q - q'‖ := abs_coord_le (q - q') 1
    change |q 1 - q' 1| ≤ _
    linarith [norm_nonneg (q - q')]⟩

lemma uc_aY : UC fun _ q ↦ |q 1| :=
  UC.of (K := 4) ⟨fun q hq ↦ by rw [abs_abs]; exact hq.2.le, fun q _ q' _ ↦ by
    have h : |q 1 - q' 1| ≤ ‖q - q'‖ := abs_coord_le (q - q') 1
    change |(|q 1| - |q' 1|)| ≤ _
    linarith [norm_nonneg (q - q'), abs_abs_sub_abs_le_abs_sub (q 1) (q' 1)]⟩

/-- A function of `X` with bounded derivative. -/
lemma uc_fun {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') : UC fun _ q ↦ f (q 0) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-2 : ℝ) 2) hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have key : ∀ x ∈ Icc (-2 : ℝ) 2, ∀ y ∈ Icc (-2 : ℝ) 2, |f x - f y| ≤ C * |x - y| :=
    fun x hx y hy ↦ (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (h z).hasDerivWithinAt) hC hy hx
  have mem : ∀ q ∈ U, q 0 ∈ Icc (-2 : ℝ) 2 := fun q hq ↦ abs_le.1 hq.1.le
  refine UC.of (K := |f 0| + C * 2) ⟨fun q hq ↦ ?_, fun q hq q' hq' ↦ ?_⟩
  · have h1 := key _ (mem q hq) 0 (by simp)
    rw [sub_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left hq.1.le hC0
    have h3 := abs_sub_abs_le_abs_sub (f (q 0)) (f 0)
    linarith
  · refine (key _ (mem q hq) _ (mem q' hq')).trans ?_
    have h1 : |q 0 - q' 0| ≤ ‖q - q'‖ := abs_coord_le (q - q') 0
    have h2 := mul_le_mul_of_nonneg_left h1 hC0
    nlinarith [norm_nonneg (q - q'), abs_nonneg (f 0), mul_nonneg hC0 (norm_nonneg (q - q')),
      mul_nonneg (abs_nonneg (f 0)) (norm_nonneg (q - q'))]

lemma uc_small {F : Par → ℝ² → ℝ} (h0 : ∀ q, F .ref q = 0)
    (hd : ∀ p, ∀ q ∈ U, DifferentiableAt ℝ (F p) q)
    (h : ∀ p, ∀ q ∈ U, |F p q| ≤ p.δ ∧ ‖fderiv ℝ (F p) q‖ ≤ p.δ) : UC F := by
  refine ⟨1, le_rfl, fun p ↦ ⟨⟨fun q hq ↦ (h p q hq).1.trans (p.hδ1.trans (by norm_num)),
    fun q hq q' hq' ↦ ?_⟩, fun q hq ↦ by rw [h0, sub_zero, one_mul]; exact (h p q hq).1⟩⟩
  refine (convex_U.norm_image_sub_le_of_norm_fderiv_le (hd p) (fun x hx ↦ (h p x hx).2) hq'
    hq).trans ?_
  gcongr
  exact p.hδ1.trans (by norm_num)

lemma uc_P {s : ℝ} (hs : s = 1 ∨ s = -1) : UC fun p ↦ p.P s := uc_small (fun _ ↦ rfl)
    (fun p q hq ↦ (p.dP s hs q hq).1) fun p q hq ↦ ⟨(p.bP s hs q hq).1, (p.bP s hs q hq).2.1⟩

lemma uc_Q {s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin 2) : UC fun p ↦ p.Q s j :=
  uc_small (fun _ ↦ rfl) (fun p ↦ p.dQ s hs j) fun p ↦ p.bQ s hs j

lemma norm_e (j : Fin 2) : ‖(e j : ℝ²)‖ = 1 := by simp

/-- The derivatives of `P`. -/
lemma uc_DP {s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin 2) : UC fun p q ↦ fderiv ℝ (p.P s) q (e j) := by
  have hd : ∀ p : Par, ∀ q ∈ U, HasFDerivAt (fun q ↦ fderiv ℝ (p.P s) q (e j))
      ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ (p.P s)) q)) q := fun p q hq ↦
    (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp q (p.dP s hs q hq).2.hasFDerivAt
  refine uc_small (fun q ↦ ?_) (fun p q hq ↦ (hd p q hq).differentiableAt) fun p q hq ↦ ⟨?_, ?_⟩
  · change fderiv ℝ (fun _ : ℝ² ↦ (0 : ℝ)) q (e j) = 0
    rw [fderiv_const_apply]
    rfl
  · have := (fderiv ℝ (p.P s) q).le_opNorm (e j)
    rw [norm_e, mul_one] at this
    exact this.trans (p.bP s hs q hq).2.1
  · rw [(hd p q hq).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ p.hδ fun v ↦ ?_
    change ‖fderiv ℝ (fderiv ℝ (p.P s)) q v (e j)‖ ≤ _
    have h1 := (fderiv ℝ (fderiv ℝ (p.P s)) q v).le_opNorm (e j)
    rw [norm_e, mul_one] at h1
    exact h1.trans (ContinuousLinearMap.le_of_opNorm_le _ (p.bP s hs q hq).2.2 v)

/-- The values on a horizontal line. -/
lemma UC.line {F : Par → ℝ² → ℝ} (hF : UC F) {c : ℝ}
    (hc : |c| < 4) : UC fun p q ↦ F p !₂[q 0, c] := by
  obtain ⟨K, hK, h⟩ := hF
  have hm : ∀ q ∈ U, (!₂[q 0, c] : ℝ²) ∈ U := fun q hq ↦ ⟨by simpa using hq.1, by simpa using hc⟩
  refine ⟨K, hK, fun p ↦
    ⟨⟨fun q hq ↦ (h p).1.1 _ (hm q hq), fun q hq q' hq' ↦ ?_⟩, fun q hq ↦ (h p).2 _ (hm q hq)⟩⟩
  refine ((h p).1.2 _ (hm q hq) _ (hm q' hq')).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  refine (vec_norm_le _).trans ?_
  simpa using abs_coord_le (q - q') 0

/-- Constants which depend on the parameters. -/
lemma uc_par {f : Par → ℝ} {K : ℝ} (h : ∀ p, |f p| ≤ K)
    (h' : ∀ p, |f p - f .ref| ≤ K * p.δ) : UC fun p _ ↦ f p := by
  refine ⟨max K 1, le_max_right _ _,
    fun p ↦ ⟨⟨fun _ _ ↦ (h p).trans (le_max_left _ _), fun _ _ _ _ ↦ ?_⟩, fun _ _ ↦ ?_⟩⟩
  · rw [sub_self, abs_zero]
    positivity
  · refine (h' p).trans ?_
    have := p.hδ
    gcongr
    exact le_max_left _ _

lemma uc_par0 {f : Par → ℝ} (h0 : f .ref = 0) (h : ∀ p, |f p| ≤ p.δ) : UC fun p _ ↦ f p :=
  uc_par (K := 1) (fun p ↦ (h p).trans (p.hδ1.trans (by norm_num))) fun p ↦ by
    rw [h0, sub_zero, one_mul]
    exact h p

lemma w_inv (p : Par) (e : Bool) :
    1 / 2 ≤ (p.N e).w ∧ |(p.N e).w⁻¹| ≤ 2 ∧ |(p.N e).w⁻¹ - 1| ≤ 2 * p.δ := by
  have h := (p.hN e).w
  have h1 := abs_le.1 h
  have h2 := p.hδ1
  have h3 : 1 / 2 ≤ (p.N e).w := by linarith
  have h4 : |(p.N e).w⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.2 (by linarith))]
    exact (inv_anti₀ (by norm_num) h3).trans (by norm_num)
  refine ⟨h3, h4, ?_⟩
  have h5 : (p.N e).w ≠ 0 := by linarith
  rw [show (p.N e).w⁻¹ - 1 = -((p.N e).w⁻¹ * ((p.N e).w - 1)) by field_simp; ring, abs_neg, abs_mul]
  exact mul_le_mul h4 h (abs_nonneg _) (by norm_num)

lemma uc_wi (e : Bool) : UC fun p _ ↦ (p.N e).w⁻¹ :=
  uc_par (K := 2) (fun p ↦ (w_inv p e).2.1) fun p ↦ by
  rw [show (Par.ref.N e).w⁻¹ = 1 from inv_one]
  exact (w_inv p e).2.2

lemma uc_a (e : Bool) : UC fun p _ ↦ (p.N e).a := uc_par0 rfl fun p ↦ (p.hN e).a
lemma uc_b (e : Bool) : UC fun p _ ↦ (p.N e).b := uc_par0 rfl fun p ↦ (p.hN e).b
lemma uc_k (e : Bool) : UC fun p _ ↦ (p.N e).k := uc_par0 rfl fun p ↦ (p.hN e).k
lemma uc_c₀ (e : Bool) : UC fun p _ ↦ (p.N e).c₀ := uc_par0 rfl fun p ↦ (p.hN e).c₀
lemma uc_c₁ (e : Bool) : UC fun p _ ↦ (p.N e).c₁ := uc_par0 rfl fun p ↦ (p.hN e).c₁
lemma uc_c₂ (e : Bool) : UC fun p _ ↦ (p.N e).c₂ := uc_par0 rfl fun p ↦ (p.hN e).c₂

/-! ### The data -/

/-- The gradient of the old crease. -/
noncomputable def dC (s : ℝ) (j : Fin 2) (p : Par) (q : ℝ²) : ℝ :=
  (if j = 0 then 0 else s * q 1) + fderiv ℝ (p.P s) q (e j)

/-- The given scalar on the half plane with sign `s`: the constant mode. -/
noncomputable def gF (s : ℝ) (p : Par) (q : ℝ²) : ℝ := gC s p q + s * (bf (q 0) / 2)

/-- The given vector field. -/
noncomputable def vF (s : ℝ) (j : Fin 2) (p : Par) (q : ℝ²) : ℝ :=
  vC s j p q + s * bf (q 0) * dC s j p q + (if j = 0 then Box.Rm (q 0) else 0)

/-- The values of the crease on a seam. -/
noncomputable def sG (p : Par) (e : Bool) (η : ℝ) : ℝ := η * |η| * (p.N e).w⁻¹ / 2

noncomputable def sV (j : Fin 2) (p : Par) (e : Bool) (η : ℝ) : ℝ :=
  if j = 0 then -ps e * ((p.N e).k * (η * |η| * (p.N e).w⁻¹) -
    (p.N e).b * (η ^ 3 * (p.N e).w⁻¹ ^ 2) / 3 - (p.N e).a * (η ^ 4 * (p.N e).w⁻¹ ^ 3) / 12) +
    (p.N e).c₀ + (p.N e).c₂ * η else η ^ 3 * (p.N e).w⁻¹ ^ 2 / 3 + (p.N e).c₁

/-- Interpolation between the seams. -/
noncomputable def ip (f : Par → Bool → ℝ → ℝ) (p : Par) (q : ℝ²) : ℝ :=
  (1 - q 0) / 2 * f p false (q 1) + (1 + q 0) / 2 * f p true (q 1)

lemma ip_seam (f : Par → Bool → ℝ → ℝ) (p : Par) {q : ℝ²} {e : Bool}
    (h : q 0 = ps e) : ip f p q = f p e (q 1) := by
  rw [ip, h]
  cases e <;> norm_num [ps]

/-- The boundary values in the box at the end; the last term corrects the values on the free side.
-/
noncomputable def aE (p : Par) (q : ℝ²) : ℝ := ip sG p q + bf (q 0)
noncomputable def bE (j : Fin 2) (p : Par) (q : ℝ²) : ℝ :=
  ip (sV j) p q + if j = 0 then bR (q 0) else 0
noncomputable def gE (p : Par) (q : ℝ²) : ℝ :=
  aE p q + q 1 / 3 * (gF 1 p !₂[q 0, 3] - aE p !₂[q 0, 3])
noncomputable def vE (j : Fin 2) (p : Par) (q : ℝ²) : ℝ :=
  bE j p q + q 1 / 3 * (vF 1 j p !₂[q 0, 3] - bE j p !₂[q 0, 3])

/-- The boundary values in the box at the change of sign. -/
noncomputable def bM (j : Fin 2) (p : Par) (q : ℝ²) : ℝ :=
  ip (sV j) p q + if j = 0 then Box.Rm (q 0) else 0
noncomputable def gM (p : Par) (q : ℝ²) : ℝ :=
  ip sG p q + (3 + q 1) / 6 * (gF 1 p !₂[q 0, 3] - ip sG p !₂[q 0, 3]) +
    (3 - q 1) / 6 * (gF (-1) p !₂[q 0, -3] - ip sG p !₂[q 0, -3])
noncomputable def vM (j : Fin 2) (p : Par) (q : ℝ²) : ℝ :=
  bM j p q + (3 + q 1) / 6 * (vF 1 j p !₂[q 0, 3] - bM j p !₂[q 0, 3]) +
    (3 - q 1) / 6 * (vF (-1) j p !₂[q 0, -3] - bM j p !₂[q 0, -3])

lemma uc_bf : UC fun _ q ↦ bf (q 0) := uc_fun bf_deriv bb_continuous
lemma uc_bR : UC fun _ q ↦ bR (q 0) := uc_fun bR_deriv (bb_continuous.pow 2)
lemma uc_bF : UC fun _ q ↦ bF (q 0) :=
  uc_fun bF_deriv (continuous_iff_continuousAt.2 fun x ↦ (bf_deriv x).continuousAt)
lemma uc_Rm : UC fun _ q ↦ Box.Rm (q 0) := (uc_bR.div 4).add (uc_bF.div 2)

lemma uc_ite {F : Par → ℝ² → ℝ} (h : UC F)
    (j : Fin 2) : UC fun p q ↦ if j = 0 then F p q else 0 := by
  fin_cases j
  · exact h
  · exact UC.const 0

lemma uc_dC {s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin 2) : UC (dC s j) := by
  refine UC.add ?_ (uc_DP hs j)
  fin_cases j
  · exact UC.const 0
  · exact (UC.const s).mul uc_Y

lemma uc_vC {s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin 2) : UC (vC s j) := by
  refine UC.add ?_ (uc_Q hs j)
  fin_cases j
  · exact UC.const 0
  · exact (uc_Y.pow 3).div 3

lemma uc_gF {s : ℝ} (hs : s = 1 ∨ s = -1) : UC (gF s) :=
  (((UC.const s).mul ((uc_Y.pow 2).div 2)).add (uc_P hs)).add ((UC.const s).mul (uc_bf.div 2))

lemma uc_vF {s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin 2) : UC (vF s j) :=
  ((uc_vC hs j).add (((UC.const s).mul uc_bf).mul (uc_dC hs j))).add (uc_ite uc_Rm j)

lemma uc_ip {f : Par → Bool → ℝ → ℝ} (h : ∀ e, UC fun p q ↦ f p e (q 1)) : UC (ip f) :=
  ((((UC.const 1).sub uc_X).div 2).mul (h false)).add ((((UC.const 1).add uc_X).div 2).mul (h true))

lemma uc_sG (e : Bool) : UC fun p q ↦ sG p e (q 1) := ((uc_Y.mul uc_aY).mul (uc_wi e)).div 2

lemma uc_sV (j : Fin 2) (e : Bool) : UC fun p q ↦ sV j p e (q 1) := by
  fin_cases j
  · exact (((UC.const (-ps e)).mul ((((uc_k e).mul ((uc_Y.mul uc_aY).mul (uc_wi e))).sub
      (((uc_b e).mul ((uc_Y.pow 3).mul ((uc_wi e).pow 2))).div 3)).sub (((uc_a e).mul
      ((uc_Y.pow 4).mul ((uc_wi e).pow 3))).div 12))).add (uc_c₀ e)).add ((uc_c₂ e).mul uc_Y)
  · exact (((uc_Y.pow 3).mul ((uc_wi e).pow 2)).div 3).add (uc_c₁ e)

lemma c3 : |(3 : ℝ)| < 4 := by norm_num [abs_of_pos]
lemma c3' : |(-3 : ℝ)| < 4 := by norm_num [abs_of_pos]

lemma uc_aE : UC aE := (uc_ip uc_sG).add uc_bf
lemma uc_bE (j : Fin 2) : UC (bE j) := (uc_ip (uc_sV j)).add (uc_ite uc_bR j)
lemma uc_bM (j : Fin 2) : UC (bM j) := (uc_ip (uc_sV j)).add (uc_ite uc_Rm j)

lemma uc_gE : UC gE :=
  uc_aE.add ((uc_Y.div 3).mul (((uc_gF (.inl rfl)).line c3).sub (uc_aE.line c3)))
lemma uc_vE (j : Fin 2) : UC (vE j) :=
  (uc_bE j).add ((uc_Y.div 3).mul (((uc_vF (.inl rfl) j).line c3).sub ((uc_bE j).line c3)))
lemma uc_gM : UC gM :=
  ((uc_ip uc_sG).add ((((UC.const 3).add uc_Y).div 6).mul (((uc_gF (.inl rfl)).line c3).sub
    ((uc_ip uc_sG).line c3)))).add ((((UC.const 3).sub uc_Y).div 6).mul
    (((uc_gF (.inr rfl)).line c3').sub ((uc_ip uc_sG).line c3')))
lemma uc_vM (j : Fin 2) : UC (vM j) := ((uc_bM j).add ((((UC.const 3).add uc_Y).div 6).mul
    (((uc_vF (.inl rfl) j).line c3).sub ((uc_bM j).line c3)))).add
    ((((UC.const 3).sub uc_Y).div 6).mul (((uc_vF (.inr rfl) j).line c3').sub ((uc_bM j).line c3')))

/-- On the seams the given pair and the crease have the same values. -/
lemma F_seam (p : Par) {s : ℝ} (hs : s = 1 ∨ s = -1) {q : ℝ²}
    {e : Bool} (h : q 0 = ps e) (hq : q ∈ U) (hsq : 0 ≤ s * q 1) :
    gF s p q = sG p e (q 1) ∧ ∀ j, vF s j p q = sV j p e (q 1) + if j = 0 then bR (q 0) else 0 := by
  obtain ⟨a1, -, a3, -, a5, -, a7, -⟩ := bump_one
  have hf : bf (q 0) = 0 ∧ Box.Rm (q 0) = bR (q 0) := by
    rw [h]
    cases e
    · exact ⟨a5, Box.Rm_one.2.trans a7.symm⟩
    · exact ⟨a1, Box.Rm_one.1.trans a3.symm⟩
  have hy : 1 - ps e * q 0 = 0 := by rw [h, ps_sq, sub_self]
  have habs : s * q 1 ^ 2 = q 1 * |q 1| := by
    rcases hs with rfl | rfl
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith)]
      ring
  obtain ⟨e1, e2, e3⟩ := p.ex s hs e q hq (by rw [h, ps_sq]; norm_num)
  rw [hy] at e1 e2 e3
  refine ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [gF, gC, e1, hf.1, Nr.g, sG, ← habs]
    simp only [mul_zero, sub_zero, add_zero]
    ring
  · rw [vF, vC, e2, hf.1, hf.2, Nr.v₀, sV, ← habs]
    simp only [mul_zero, sub_zero, add_zero, ite_true]
    ring
  · rw [vF, vC, hf.1, sV]
    simp only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    rw [e3, Nr.v₁]
    simp only [mul_zero, sub_zero, add_zero]
    ring

end Bx

end Confinement
