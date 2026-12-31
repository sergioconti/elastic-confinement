/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapGlue
import Confinement.Strips.CapMode
import Confinement.Strips.Jet
import Confinement.Mesh.Tiling

/-!
# The pair in the whole tooth

[CM], Proposition 6.1. The four boxes, the constant modes between them, the rounded crease and the
exterior cylinders form a Lipschitz pair (`Th.cap`). In the tooth `T` the scalar has second
derivatives of order `1 / ε`, and the defect is comparable to `β²`, where `β` is `λ / w₀ = 1 / ε`
times the distance to the boundary, up to a constant factor.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma Lp.cmul {K : ℝ} {f : ℝ² → ℝ} {q : ℝ²} (h : Lp K f q)
    (c : ℝ) : Lp (|c| * K) (fun z ↦ c * f z) q := by
  filter_upwards [h] with z hz
  rw [Real.norm_eq_abs] at hz ⊢
  rw [← mul_sub, abs_mul, mul_assoc]
  gcongr

namespace Th

open Bx Rgn

variable {k : Cst} {T : Th k}

/-! ### Outside of the tooth -/

lemma ω_ωb (hT : T.Sm) {X : ℝ} (hX : |X| < 2) : |T.ω X - T.ωb X| ≤ 1 / 100 * T.l := by
  have h1 := ((T.tn (true, true) hT).br X hX).1
  have e : (T.tn (true, true) hT).r X = T.ε / T.w₀ * (T.ω X - T.ωb X) := rfl
  change |(T.tn (true, true) hT).r X| ≤ 19 / 2 * (k.Λ * T.ε) at h1
  have hl := T.hl
  have hε := T.hε
  have e2 : T.ω X - T.ωb X = (T.tn (true, true) hT).r X * T.l := by
    rw [e, w₀]
    field_simp
  rw [e2, abs_mul, abs_of_pos hl]
  have := hT.ε.2.1
  gcongr
  linarith

lemma ω_seam (hT : T.Sm) {X : ℝ} (hX : |X| = 1) : T.ω X = T.ωb X := by
  have h1 := r_zero (i := (true, true)) hT hX
  have e : (T.tn (true, true) hT).r X = T.ε / T.w₀ * (T.ω X - T.ωb X) := rfl
  rw [e, mul_eq_zero] at h1
  rcases h1 with h | h
  · exact absurd h (div_pos T.hε T.w₀_pos).ne'
  · linarith

lemma ξ_xb (hT : T.Sm) {q : ℝ²} (hX : |T.X q| < 2) : |T.ξ (q 0) - T.xb q| ≤ 1 / 100 * T.w₀ := by
  have h := ω_ωb hT hX
  have hε := T.hε
  have e : T.ξ (q 0) - T.xb q = T.ε * (T.ω (T.X q) - T.ωb (T.X q)) := by
    rw [xb]
    change T.ε * T.ω (T.X q) - _ = _
    ring
  rw [e, abs_mul, abs_of_pos hε, w₀]
  calc _ ≤ T.ε * (1 / 100 * T.l) := by gcongr
    _ = _ := by ring

lemma abs_τ (hT : T.Sm) {q : ℝ²} (hX : |T.X q| < 2) : |T.τ q| = |q 1| / T.ξ (q 0) := by
  rw [τ, abs_div, abs_of_pos (ξ_pos hT hX)]

/-- Outside of the strip the crease is a cylinder. -/
lemma crease_out (hT : T.Sm) {q : ℝ²} (hX : |T.X q| < 2) (h : 1 ≤ |T.τ q|) :
    T.H q = T.d * |q 1| ∧ T.Z 0 q = 0 ∧ T.Z 1 q = T.d ^ 2 * q 1 := by
  have hξ := ξ_pos hT hX
  obtain ⟨a1, a2⟩ := T.P.out _ h
  refine ⟨?_, ?_, ?_⟩
  · change T.d * (T.ξ (q 0) * T.A (T.τ q)) = _
    rw [a1, abs_τ hT hX]
    field_simp
  · change T.d ^ 2 *
      (T.ξ (q 0) * T.ξ₁ (q 0) * (T.A (T.τ q) ^ 2 - T.τ q ^ 2 - T.τ q * T.Ψ (T.τ q))) = 0
    rw [a1, a2, sq_abs]
    ring
  · change T.d ^ 2 * (q 1 + T.ξ (q 0) * T.Ψ (T.τ q)) = _
    rw [a2]
    ring

lemma mode_out (hT : T.Sm) {q : ℝ²} (hX : |T.X q| < 2) (h : 1 ≤ |T.τ q|) : mG 0 T q = T.d * |q 1| ∧
    mV 0 bR T 0 q = T.w₀ * T.l ^ 2 * bR (T.X q) ∧ mV 0 bR T 1 q = T.d ^ 2 * q 1 := by
  obtain ⟨h1, h2, h3⟩ := crease_out hT hX h
  have hL : L 0 T q = 0 := by rw [L]; ring
  refine ⟨by rw [mG, h1, hL, add_zero], ?_, ?_⟩
  · rw [mV, h2, hL]
    simp
  · rw [mV, h3, hL]
    simp

lemma cyl_lp (T : Th k) (q : ℝ²) : Lp (k.D ^ 2 + 1) (fun z : ℝ² ↦ T.d * |z 1|) q ∧ Lp (k.D ^ 2 + 1)
    (fun z ↦ T.w₀ * T.l ^ 2 * bR (T.X z)) q ∧ Lp (k.D ^ 2 + 1) (fun z : ℝ² ↦ T.d ^ 2 * z 1) q ∧
    Lp 1 (fun z ↦ T.σ * (T.w₀ * T.l) * bf (T.X z)) q := by
  have hD := k.hD
  have hd := T.d_pos
  have hd1 := T.hd1
  have hw := T.w₀_pos
  have hl := T.hl
  have hD2 : 0 ≤ k.D ^ 2 := sq_nonneg _
  have l2 : T.l ^ 2 ≤ 1 := pow_le_one₀ hl.le T.hl1
  have hbR : Lp (1 * (1 / T.w₀)) (fun z ↦ bR (T.X z)) q := (lp_X T q).comp_lip zero_le_one
    ((ev_deriv (bR_deriv (T.X q)) (C := 1 / 2) (by
      rw [abs_pow]
      have := bb_abs (x := T.X q)
      nlinarith [abs_nonneg (bb (T.X q))]) (by norm_num : (0 : ℝ) < 1 / 2)).mono
        fun t ht ↦ ht.trans (le_of_eq (by norm_num)))
  have hbf : Lp (1 * (1 / T.w₀)) (fun z ↦ bf (T.X z)) q := (lp_X T q).comp_lip zero_le_one
      ((ev_deriv (bf_deriv (T.X q)) (C := 1 / 2) bb_abs (by norm_num : (0 : ℝ) < 1 / 2)).mono
      fun t ht ↦ ht.trans (le_of_eq (by norm_num)))
  refine ⟨.of_forall fun z ↦ ?_, (hbR.cmul _).mono ?_, .of_forall fun z ↦ ?_, (hbf.cmul _).mono ?_⟩
  · have h1 : |z 1 - q 1| ≤ ‖z - q‖ := abs_coord_le (z - q) 1
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hd]
    exact mul_le_mul (by nlinarith) ((abs_abs_sub_abs_le _ _).trans h1) (abs_nonneg _)
      (by positivity)
  · rw [abs_of_pos (by positivity)]
    calc _ = T.l ^ 2 := by field_simp
      _ ≤ _ := by linarith
  · have h1 : |z 1 - q 1| ≤ ‖z - q‖ := abs_coord_le (z - q) 1
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < T.d ^ 2)]
    refine mul_le_mul ?_ h1 (abs_nonneg _) (by positivity)
    have : T.d ^ 2 ≤ k.D ^ 2 := by gcongr
    linarith
  · have hσ : |T.σ| = 1 := by rcases T.hσ with h | h <;> simp [h]
    rw [abs_mul, hσ, one_mul, abs_of_pos (by positivity)]
    calc _ = T.l := by field_simp
      _ ≤ _ := T.hl1

lemma ev_ss {q : ℝ²} (h : q 1 ≠ 0) : ∀ᶠ z : ℝ² in 𝓝 q, ss (z 1) = ss (q 1) := by
  have hc : ContinuousAt (fun z : ℝ² ↦ z 1) q := (co 1).continuous.continuousAt
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hc.eventually_lt continuousAt_const h] with z hz
    rw [ss, ss, ite_eq_right (not_le.2 hz), ite_eq_right (not_le.2 h)]
  · filter_upwards [continuousAt_const.eventually_lt hc h] with z hz
    rw [ss, ss, ite_eq_left hz.le, ite_eq_left h.le]

/-- The exterior cylinder is Lipschitz. -/
lemma out_lp (T : Th k) {q : ℝ²} (h : q 1 ≠ 0) :
    Lp (k.D ^ 2 + 2 * k.D + 2) T.cG q ∧ ∀ j, Lp (k.D ^ 2 + 2 * k.D + 2) (T.cV j) q := by
  obtain ⟨h1, h2, h3, h4⟩ := cyl_lp T q
  have hD := k.hD
  have hd := T.d_pos
  have hd1 := T.hd1
  have hs : |ss (q 1)| = 1 := by
    rw [ss]
    split_ifs <;> simp
  refine ⟨(h1.add h4).mono (by linarith), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · exact (h2.mono (by linarith)).congr (.of_forall fun z ↦ by simp [cV])
  · refine ((h3.add (h4.cmul (2 * T.d * ss (q 1)))).congr ?_).mono ?_
    · filter_upwards [ev_ss h] with z hz
      simp only [cV, show (1 : Fin 2) ≠ 0 from by decide, ite_false, hz]
      ring
    · rw [abs_mul, hs, abs_of_pos (by positivity)]
      linarith

/-! ### The family -/

/-- The functions in the regions, for the scalar and for the vector. -/
noncomputable def FG (T : Th k) (G : Ix → ℝ² → ℝ) : Rgn → ℝ² → ℝ
  | o₀ => mG 0 T
  | o₁ => T.cG
  | m b => mG (Sg b) T
  | p i => G i

noncomputable def FV (T : Th k) (V : Ix → Fin 2 → ℝ² → ℝ) (j : Fin 2) : Rgn → ℝ² → ℝ
  | o₀ => mV 0 bR T j
  | o₁ => T.cV j
  | m b => mV (Sg b) Box.Rm T j
  | p i => V i j

lemma Sg_or (b : Bool) : Sg b = 1 ∨ Sg b = -1 := by cases b <;> simp [Sg]

lemma seam_out (hT : T.Sm) {q : ℝ²} (hX : |T.X q| = 1)
    (h : T.xb q ≤ |q 1|) : mG 0 T q = T.cG q ∧ ∀ j, mV 0 bR T j q = T.cV j q := by
  have hX2 : |T.X q| < 2 := by linarith
  have e : T.ξ (q 0) = T.xb q := by
    change T.ε * T.ω (T.X q) = _
    rw [ω_seam hT hX, xb]
  have hτ : 1 ≤ |T.τ q| := by
    rw [abs_τ hT hX2, le_div_iff₀ (ξ_pos hT hX2), one_mul, e]
    exact h
  obtain ⟨h1, h2, h3⟩ := mode_out hT hX2 hτ
  have hf := bf_zero hX.ge
  refine ⟨by rw [h1, cG, hf]; ring, Fin.forall_fin_two.2 ⟨by rw [h2, cV]; simp, ?_⟩⟩
  rw [h3, cV, hf]
  simp

variable {c C' A K r : ℝ} {G : Ix → ℝ² → ℝ} {V : Ix → Fin 2 → ℝ² → ℝ}

lemma fam_G (hT : T.Sm) (h : ∀ i, Piece c C' A K r T i (G i) (V i)) : Fam T r (FG T G) where
  e01 q hX hy := (seam_out hT hX hy).1
  e0m q b hX := (mode_seam (Sg b) hX).1
  e0p q i hX h1 h2 := ((h i).seam q hX h1 h2).1
  e1p q i hi hX hη := ((h i).bot hi q hX hη).1
  emp q i b hb hX h1 h2 := ((h i).free q (Sg b) (Sg_or b) (fun hi ↦ by rw [hb hi]; rfl) hX h1 h2).1

lemma fam_V (hT : T.Sm) (h : ∀ i, Piece c C' A K r T i (G i) (V i))
    (j : Fin 2) : Fam T r (FV T V j) where
  e01 q hX hy := (seam_out hT hX hy).2 j
  e0m q b hX := (mode_seam (Sg b) hX).2 j
  e0p q i hX h1 h2 := ((h i).seam q hX h1 h2).2 j
  e1p q i hi hX hη := ((h i).bot hi q hX hη).2 j
  emp q i b hb hX h1 h2 :=
    ((h i).free q (Sg b) (Sg_or b) (fun hi ↦ by rw [hb hi]; rfl) hX h1 h2).2 j

/-- The variable across the crease in the regions with a mode. -/
lemma τ_mode (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {q : ℝ²} {b : Bool} (h : q ∈ T.C (m b)) :
    |T.X q| ≤ 1 ∧ ((Sg b = 1 ∧ 1 / 2 < |T.τ q| ∧ |T.τ q| < 1) ∨ (Sg b = -1 ∧ |T.τ q| < 1 / 2)) := by
  have hX : |T.X q| ≤ 1 := by cases b <;> exact h.1
  have hX2 : |T.X q| < 2 := by linarith
  obtain ⟨w, f⟩ := far hT hl hX2
  have hξ := ξ_pos hT hX2
  have h1 := abs_le.1 (ξ_xb hT hX2)
  refine ⟨hX, ?_⟩
  rw [abs_τ hT hX2]
  cases b
  · right
    refine ⟨rfl, ?_⟩
    rw [div_lt_iff₀ hξ]
    linarith [h.2]
  · left
    refine ⟨rfl, ?_, ?_⟩
    · rw [lt_div_iff₀ hξ]
      linarith [h.2.2]
    · rw [div_lt_iff₀ hξ]
      linarith [h.2.1]

/-! ### The distance to the boundary -/

/-- The function `β`. -/
noncomputable def β (T : Th k) (q : ℝ²) : ℝ :=
  T.l * max (min (1 - |T.X q|) ((T.xb q - |q 1|) / T.w₀)) 0

lemma β_pos {q : ℝ²} (h : q ∈ T.Ω) : 0 < T.β q :=
  mul_pos T.hl (lt_max_of_lt_left (lt_min (by linarith [h.1])
    (div_pos (by linarith [h.2]) T.w₀_pos)))

lemma β_zero {q : ℝ²} (h : q ∉ T.Ω) : T.β q = 0 := by
  rw [β, max_eq_right, mul_zero]
  by_contra h1
  push Not at h1
  obtain ⟨h2, h3⟩ := lt_min_iff.1 h1
  refine h ⟨by linarith, ?_⟩
  have := (div_pos_iff_of_pos_right T.w₀_pos).1 h3
  linarith

lemma β_lip (hT : T.Sm) (q q' : ℝ²) : |T.β q - T.β q'| ≤ 2 / T.ε * ‖q - q'‖ := by
  have hw := T.w₀_pos
  have hl := T.hl
  have hε := T.hε
  have hn := norm_nonneg (q - q')
  have h0 : |T.X q - T.X q'| ≤ 1 / T.w₀ * ‖q - q'‖ := by
    rw [X, X, ← sub_div, abs_div, abs_of_pos hw, div_mul_eq_mul_div, one_mul]
    have : |q 0 - q' 0| ≤ ‖q - q'‖ := abs_coord_le (q - q') 0
    gcongr
  have h1 : |q 1 - q' 1| ≤ ‖q - q'‖ := abs_coord_le (q - q') 1
  have a1 : |(1 - |T.X q|) - (1 - |T.X q'|)| ≤ 2 / T.w₀ * ‖q - q'‖ := by
    rw [sub_sub_sub_cancel_left]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [abs_sub_comm]
    refine h0.trans ?_
    gcongr
    norm_num
  have x1 : |T.xb q - T.xb q'| ≤ ‖q - q'‖ := by
    have e : T.xb q - T.xb q' = T.ε * ((T.sl - T.sr) / 2) * (T.w₀ * (T.X q - T.X q')) := by
      rw [xb, xb, ωb, ωb]; ring
    have e2 : |T.w₀ * (T.X q - T.X q')| ≤ ‖q - q'‖ := by
      rw [abs_mul, abs_of_pos hw]
      calc _ ≤ T.w₀ * (1 / T.w₀ * ‖q - q'‖) := by gcongr
        _ = _ := by field_simp
    have e3 : |T.ε * ((T.sl - T.sr) / 2)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hε, abs_div, abs_two]
      have := (abs_sub T.sl T.sr).trans (add_le_add T.hsl T.hsr)
      calc _ ≤ T.ε * ((k.Λ + k.Λ) / 2) := by gcongr
        _ = k.Λ * T.ε := by ring
        _ ≤ 1 := by linarith [hT.ε.2.1]
    rw [e, abs_mul]
    calc _ ≤ 1 * ‖q - q'‖ := mul_le_mul e3 e2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have a2 : |(T.xb q - |q 1|) / T.w₀ - (T.xb q' - |q' 1|) / T.w₀| ≤ 2 / T.w₀ * ‖q - q'‖ := by
    rw [← sub_div, abs_div, abs_of_pos hw, div_mul_eq_mul_div]
    gcongr
    have e : T.xb q - |q 1| - (T.xb q' - |q' 1|) = (T.xb q - T.xb q') - (|q 1| - |q' 1|) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [(abs_abs_sub_abs_le (q 1) (q' 1)).trans h1]
  have a3 := (abs_max_sub_max_le_abs (min (1 - |T.X q|) ((T.xb q - |q 1|) / T.w₀))
      (min (1 - |T.X q'|) ((T.xb q' - |q' 1|) / T.w₀)) 0).trans
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le a1 a2))
  rw [β, β, ← mul_sub, abs_mul, abs_of_pos hl]
  calc _ ≤ T.l * (2 / T.w₀ * ‖q - q'‖) := by gcongr
    _ = _ := by rw [w₀]; field_simp

/-- In the boxes `β` is the distance to the exact sides, in the units of the box. -/
lemma β_box (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {i : Ix} {q : ℝ²}
    (h : q ∈ T.B i) : T.β q = T.l * Bx.hh i.1 ((T.fr i).loc q) := by
  have h' := B_sub h
  obtain ⟨hX, h1, h2⟩ := h'
  have hX' : |T.X q| < 1 := abs_lt.2 h.1
  have w := T.w₀_pos
  rcases i with ⟨_ | _, u⟩
  · obtain ⟨e, -⟩ := mem_mid hT hl hX h1
    obtain ⟨-, f⟩ := far hT hl (by linarith : |T.X q| < 2)
    have g := mul_le_mul_of_nonneg_left h2 w.le
    have h3 : 1 ≤ (T.xb q - |q 1|) / T.w₀ := by rw [le_div_iff₀ w]; linarith
    rw [β, min_eq_left (by linarith [abs_nonneg (T.X q)]), max_eq_left (by linarith)]
    rfl
  · obtain ⟨e, -⟩ := mem_end hT hl hX h2
    have h3 : (T.xb q - |q 1|) / T.w₀ = (T.fr (true, u)).η q := by
      rw [← e]
      field_simp
    have h4 : 0 < (T.fr (true, u)).η q := h.2.1
    rw [β, h3, max_eq_left (le_min (by linarith) h4.le)]
    rfl

lemma β_mode (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {b : Bool} {q : ℝ²}
    (h : q ∈ T.C (m b)) : T.β q = T.l * (1 - |T.X q|) := by
  have hX : |T.X q| ≤ 1 := by cases b <;> exact h.1
  obtain ⟨w, f⟩ := far hT hl (by linarith : |T.X q| < 2)
  have h3 : 1 ≤ (T.xb q - |q 1|) / T.w₀ := by
    rw [le_div_iff₀ w]
    cases b
    · linarith [h.2]
    · linarith [h.2.1]
  rw [β, min_eq_left (by linarith [abs_nonneg (T.X q)]), max_eq_left (by linarith)]

/-! ### The kinks of the profile -/

lemma ae_τ (T : Th k) (hT : T.Sm) : ∀ᵐ q : ℝ², |T.X q| < 2 → T.τ q ∉ Ex k := by
  have key : ∀ t ∈ Ex k, ∀ᵐ q : ℝ², |T.X q| < 2 → T.τ q ≠ t := fun t _ ↦ by
    have h1 : volume {z : ℝ² | z 1 = 0} = 0 := by
      have := volume_line (a := (0 : ℝ²)) (b := e 0) (fun h ↦ by
        have := congrArg (fun v : ℝ² ↦ v 0) h
        simp [e] at this)
      refine measure_mono_null (fun z hz ↦ ?_) this
      have hz' : z 1 = 0 := hz
      simp [orient, e, hz']
    have hd : Differentiable ℝ fun z : ℝ² ↦ (!₂[z 0, z 1 + t * T.ξ (z 0)] : ℝ²) := by
      rw [differentiable_euclidean]
      refine Fin.forall_fin_two.2 ⟨(co 0).differentiable, fun z ↦ ?_⟩
      exact ((hasFDerivAt_co 1 z).add (((dξ (T := T) (z 0)).comp_hasFDerivAt
          z (hasFDerivAt_co 0 z)).const_mul t)).differentiableAt
    have h2 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd.differentiableOn h1
    rw [ae_iff]
    refine measure_mono_null (fun q hq ↦ ?_) h2
    simp only [mem_ofPred_eq, not_forall, not_not] at hq
    obtain ⟨hX, hτ⟩ := hq
    refine ⟨!₂[q 0, 0], rfl, ?_⟩
    have h3 : q 1 = t * T.ξ (q 0) := by
      rw [← hτ, τ, div_mul_cancel₀ _ (ξ_pos hT hX).ne']
    ext j
    revert j
    refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
    change 0 + t * T.ξ (q 0) = q 1
    rw [h3, zero_add]
  filter_upwards [(ae_ball_iff (ex_finite k).countable).2 key] with q hq hX h
  exact hq _ h hX rfl

/-! ### The result -/

/-- The properties of the pair in a tooth. -/
structure Tooth (T : Th k) (c C A K : ℝ) (G : ℝ² → ℝ) (V : Fin 2 → ℝ² → ℝ) : Prop where
  /-- the exterior cylinder -/
  cyl : ∀ q ∉ T.Ω, |T.X q| < 1 → G q = T.cG q ∧ ∀ j, V j q = T.cV j q
  /-- the crease, translated by a constant on each side -/
  crease : ∀ q, 1 ≤ |T.X q| →
    G q = T.H q ∧ ∀ j, V j q = T.Z j q + if j = 0 then T.w₀ * T.l ^ 2 * bR (T.X q) else 0
  lip : ∀ q, |T.X q| < 3 / 2 → Lp K G q ∧ ∀ j, Lp K (V j) q
  /-- at the end the scalar agrees with the one of the cylinder to second order -/
  near : ∀ q, |T.X q| ≤ 3 / 8 → |q 1| < T.xb q → T.xb q - |q 1| < 3 * T.w₀ →
    |G q - T.cG q| ≤ A * (T.l / T.w₀) * (T.xb q - |q 1|) ^ 2
  /-- the scalar has bounded second derivatives, also across the boundary of the tooth -/
  hess : ∀ q, |T.X q| < 3 / 2 → (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ G z) ∧ Lp (A / T.ε) (fderiv ℝ G) q
  defect : ∀ᵐ q,
    q ∈ T.Ω → ∀ d : ℝ², c * T.β q ^ 2 * ‖d‖ ^ 2 ≤ qs G V q d ∧ qs G V q d ≤ C * T.β q ^ 2 * ‖d‖ ^ 2

lemma jet_congr {A : ℝ} {F F' : ℝ² → ℝ} {q : ℝ²} (h : F' =ᶠ[𝓝 q] F)
    (hF : (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ F z) ∧ Lp A (fderiv ℝ F) q) :
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ F' z) ∧ Lp A (fderiv ℝ F') q := by
  refine ⟨?_, hF.2.congr h.fderiv⟩
  filter_upwards [hF.1, h.eventuallyEq_nhds] with z h1 h2 using h2.differentiableAt_iff.2 h1

lemma Rm_bd : ∀ x, |x| < 2 → |Box.Rm x| ≤ 10 ∧ HasDerivAt Box.Rm (bb x ^ 2 / 4 + bf x / 2) x ∧
    |bb x ^ 2 / 4 + bf x / 2| ≤ 10 := fun x hx ↦ by
  have h1 := bb_abs (x := x)
  have h2 : |bb x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
  have h3 := abs_le.1 h2
  have h4 := bf_nonneg x
  have h5 := bf_le x
  have h6 := abs_lt.1 hx
  refine ⟨?_, ((bR_deriv x).div_const 4).add ((bF_deriv x).div_const 2),
    abs_le.2 ⟨by linarith, by linarith⟩⟩
  rw [Box.Rm]
  rcases bump_cases x with ⟨-, -, -, e, e'⟩ | ⟨⟨a, b⟩, -, -, e, e'⟩ | ⟨⟨a, b⟩, -, -, e, e'⟩
    | ⟨⟨a, b⟩, -, -, e, e'⟩ | ⟨-, -, -, e, e'⟩ <;> rw [e, e', abs_le] <;> constructor <;>
    nlinarith [sq_nonneg x, sq_nonneg (1 + x), sq_nonneg (1 - x)]

lemma bR_bd : ∀ x, |x| < 2 → |bR x| ≤ 10 ∧ HasDerivAt bR (bb x ^ 2) x ∧ |bb x ^ 2| ≤ 10 :=
  fun x hx ↦ by
  have h1 := bb_abs (x := x)
  have h2 : |bb x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
  have h6 := abs_lt.1 hx
  refine ⟨?_, bR_deriv x, by linarith⟩
  rcases bump_cases x with ⟨-, -, -, e, e'⟩ | ⟨⟨a, b⟩, -, -, e, e'⟩
    | ⟨⟨a, b⟩, -, -, e, e'⟩ | ⟨⟨a, b⟩, -, -, e, e'⟩ | ⟨-, -, -, e, e'⟩ <;>
    rw [e, abs_le] <;> constructor <;> nlinarith [sq_nonneg x, sq_nonneg (1 + x), sq_nonneg (1 - x)]

lemma rg_mode (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {b : Bool} {q : ℝ²}
    (h : q ∈ T.C (m b)) : T.Rg q := by
  obtain ⟨h1, h2⟩ := τ_mode hT hl h
  refine ⟨by linarith, ?_⟩
  rcases h2 with h2 | h2 <;> linarith [h2.2]

/-- The functions of the family are Lipschitz. -/
lemma fam_lip (k : Cst) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (T : Th k) (c C' A K r : ℝ) (G : Ix → ℝ² → ℝ) (V : Ix → Fin 2 → ℝ² → ℝ),
    0 ≤ K → T.Sm → 8 * T.l ≤ k.h → (∀ i, Piece c C' A K r T i (G i) (V i)) → ∀ q, |T.X q| < 3 / 2 →
    ∀ a, q ∈ T.C a → Lp (K + K') (FG T G a) q ∧ ∀ j, Lp (K + K') (FV T V j a) q := by
  obtain ⟨K₂, hK₂, L₂⟩ := mode_lip (k := k) 0 (by norm_num) bR_bd
  obtain ⟨K₃, hK₃, L₃⟩ := mode_lip (k := k) 1 (by norm_num) Rm_bd
  obtain ⟨K₄, hK₄, L₄⟩ := mode_lip (k := k) (-1) (by norm_num) Rm_bd
  have hD := k.hD
  have hD2 : 0 ≤ k.D ^ 2 := sq_nonneg _
  refine ⟨K₂ + K₃ + K₄ + (k.D ^ 2 + 2 * k.D + 2), by positivity,
    fun T c C' A K₁ r G V hK₁ hT hl' hP q hX a ha ↦ ?_⟩
  have hX2 : |T.X q| < 2 := by linarith
  rcases a with _ | _ | b | i
  · rcases le_or_gt |T.τ q| 1 with h1 | h1
    · obtain ⟨g1, g2⟩ := L₂ T hT q ⟨hX, h1⟩
      exact ⟨g1.mono (by linarith), fun j ↦ (g2 j).mono (by linarith)⟩
    · obtain ⟨g1, g2, g3, -⟩ := cyl_lp T q
      have hτ : ContinuousAt T.τ q :=
        (Fold.hasFDerivAt_τ (ξ_pos hT hX2).ne' (dξ (T := T) (q 0))).continuousAt
      have hev : ∀ᶠ z in 𝓝 q, |T.X z| < 2 ∧ 1 ≤ |T.τ z| :=
        ((continuous_X (T := T)).abs.continuousAt.eventually_lt continuousAt_const hX2).and
          ((continuousAt_const.eventually_lt hτ.abs h1).mono fun z hz ↦ hz.le)
      exact ⟨(g1.mono (by linarith)).congr (hev.mono fun z hz ↦ (mode_out hT hz.1 hz.2).1),
        Fin.forall_fin_two.2
        ⟨(g2.mono (by linarith)).congr (hev.mono fun z hz ↦ (mode_out hT hz.1 hz.2).2.1),
        (g3.mono (by linarith)).congr (hev.mono fun z hz ↦ (mode_out hT hz.1 hz.2).2.2)⟩⟩
  · have hy : q 1 ≠ 0 := by
      obtain ⟨w, f⟩ := far hT hl' hX2
      have : 0 < |q 1| := by linarith [ha.2]
      exact abs_pos.1 this
    obtain ⟨g1, g2⟩ := out_lp T hy
    exact ⟨g1.mono (by linarith), fun j ↦ (g2 j).mono (by linarith)⟩
  · cases b
    · obtain ⟨g1, g2⟩ := L₄ T hT q (rg_mode hT hl' ha)
      exact ⟨g1.mono (by linarith), fun j ↦ (g2 j).mono (by linarith)⟩
    · obtain ⟨g1, g2⟩ := L₃ T hT q (rg_mode hT hl' ha)
      exact ⟨g1.mono (by linarith), fun j ↦ (g2 j).mono (by linarith)⟩
  · have g1 : Lp K₁ (G i) q := .of_forall fun z ↦ (hP i).lipG z q
    have g2 : ∀ j, Lp K₁ (V i j) q := fun j ↦ .of_forall fun z ↦ (hP i).lipV j z q
    exact ⟨g1.mono (by linarith), fun j ↦ (g2 j).mono (by linarith)⟩

/-- The second derivatives of the scalar in the tooth. -/
lemma glue_hess (k : Cst) :
    ∃ A' : ℝ, 0 ≤ A' ∧ ∀ (T : Th k) (c C' A K r : ℝ) (G : Ix → ℝ² → ℝ) (V : Ix → Fin 2 → ℝ² → ℝ),
    0 ≤ A → 0 < r → T.Sm → 8 * T.l ≤ k.h → (∀ i, Piece c C' A K r T i (G i) (V i)) →
    ∀ q ∈ T.Ω, (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (glue T (FG T G)) z) ∧
    Lp ((A + A') / T.ε) (fderiv ℝ (glue T (FG T G))) q := by
  obtain ⟨A₃, hA₃, J₃⟩ := mode_jet (k := k) 1
  obtain ⟨A₄, hA₄, J₄⟩ := mode_jet (k := k) (-1)
  refine ⟨A₃ + A₄, by positivity, fun T c C' A₁ K r G V hA₁ hr hT hl' hP q hq ↦ ?_⟩
  have hε := T.hε
  have hG := fam_G hT hP
  by_cases h : ∃ i, q ∈ T.B i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j1, j2⟩ := (hP i).jet q hi
    exact jet_congr (hG.glue_box hr hT hl' hi) ⟨j1, j2.mono (by gcongr; linarith)⟩
  · obtain ⟨m1, m2⟩ := mode_mem hT hl' hq fun i hi ↦ h ⟨i, hi⟩
    by_cases h2 : T.xb q / 2 ≤ |q 1|
    · obtain ⟨j1, j2⟩ := J₃ T hT q (rg_mode hT hl' (m1 h2))
      exact jet_congr (hG.glue_mode hr hT hl' hq (m1 h2)) ⟨j1, j2.mono (by gcongr; linarith)⟩
    · obtain ⟨j1, j2⟩ := J₄ T hT q (rg_mode hT hl' (m2 h2))
      exact jet_congr (hG.glue_mode hr hT hl' hq (m2 h2)) ⟨j1, j2.mono (by gcongr; linarith)⟩

/-! ### The second derivatives across the interfaces -/

lemma bb_lip (x y : ℝ) : |bb x - bb y| ≤ 8 * |x - y| := by
  have hp : ∀ a b : ℝ, |pp a - pp b| ≤ |a - b| := fun a b ↦ by
    rw [pp, pp]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
  have e : bb x - bb y = (pp (x + 1) - pp (y + 1)) - 2 * (pp (x + 1 / 2) - pp (y + 1 / 2)) +
      2 * (pp (x - 1 / 2) - pp (y - 1 / 2)) - (pp (x - 1) - pp (y - 1)) := by rw [bb, bb]; ring
  have h1 := hp (x + 1) (y + 1)
  have h2 := hp (x + 1 / 2) (y + 1 / 2)
  have h3 := hp (x - 1 / 2) (y - 1 / 2)
  have h4 := hp (x - 1) (y - 1)
  rw [add_sub_add_right_eq_sub] at h1 h2
  rw [sub_sub_sub_cancel_right] at h3 h4
  rw [e]
  rw [abs_le] at h1 h2 h3 h4 ⊢
  have := abs_nonneg (x - y)
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- The exterior cylinder, away from the axis. -/
lemma cyl_jet (T : Th k) {q : ℝ²} (h : q 1 ≠ 0) :
    ((∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (fun z : ℝ² ↦ T.d * |z 1|) z) ∧
    Lp (8 / T.ε) (fderiv ℝ fun z : ℝ² ↦ T.d * |z 1|) q) ∧
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ T.cG z) ∧ Lp (8 / T.ε) (fderiv ℝ T.cG) q := by
  have hw := T.w₀_pos
  have hl := T.hl
  have hε := T.hε
  have hne : ∀ᶠ z : ℝ² in 𝓝 q, z 1 ≠ 0 := (co 1).continuous.continuousAt.eventually_ne h
  have d1 :
      ∀ᶠ z : ℝ² in 𝓝 q, HasFDerivAt (fun z : ℝ² ↦ T.d * |z 1|) ((T.d * ss (q 1)) • co 1) z := by
    filter_upwards [(ev_ss h).eventually_nhds] with z hz
    refine (((hasFDerivAt_co 1 z).const_mul (T.d * ss (q 1)))).congr_of_eventuallyEq ?_
    filter_upwards [hz] with y hy
    have : |y 1| = ss (y 1) * y 1 := by
      rw [ss]
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.1 h)]; ring
    rw [this, hy, mul_assoc]
  have d2 : ∀ᶠ z : ℝ² in 𝓝 q,
      HasFDerivAt T.cG ((T.d * ss (q 1)) • co 1 + (T.σ * T.l * bb (T.X z)) • co 0) z := by
    filter_upwards [d1] with z hz
    have h1 : HasFDerivAt T.X ((1 / T.w₀) • co 0) z := Fr.hasFDerivAt_X (F := T.fr (true, true)) z
    have h2 := ((bf_deriv (T.X z)).comp_hasFDerivAt z h1).const_mul (T.σ * (T.w₀ * T.l))
    refine (hz.add h2).congr_fderiv ?_
    rw [smul_smul, smul_smul]
    congr 2
    field_simp
  refine ⟨⟨d1.mono fun z hz ↦ hz.differentiableAt, ?_⟩, d2.mono fun z hz ↦ hz.differentiableAt, ?_⟩
  · refine ((lp_const ((T.d * ss (q 1)) • co 1 : ℝ² →L[ℝ] ℝ)).mono (by positivity)).congr
      (d1.mono fun z hz ↦ hz.fderiv)
  · refine Lp.congr (f := fun z ↦ (T.d * ss (q 1)) • co 1 + (T.σ * T.l * bb (T.X z)) • co 0)
        (.of_forall fun z ↦ ?_) (d2.mono fun z hz ↦ hz.fderiv)
    have hσ : |T.σ| = 1 := by rcases T.hσ with h | h <;> simp [h]
    have e : (T.d * ss (q 1)) • co 1 + (T.σ * T.l * bb (T.X z)) • co 0 -
        ((T.d * ss (q 1)) • co 1 + (T.σ * T.l * bb (T.X q)) • co 0) =
        ((T.σ * T.l * (bb (T.X z) - bb (T.X q))) • co 0 : ℝ² →L[ℝ] ℝ) := by module
    have hX : |T.X z - T.X q| ≤ ‖z - q‖ / T.w₀ := by
      rw [X, X, ← sub_div, abs_div, abs_of_pos hw]
      have : |z 0 - q 0| ≤ ‖z - q‖ := abs_coord_le (z - q) 0
      gcongr
    rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, hσ, one_mul, abs_of_pos hl]
    calc _ ≤ T.l * (8 * (‖z - q‖ / T.w₀)) * 1 := by
          refine mul_le_mul ?_ (norm_co_le 0) (norm_nonneg _) (by positivity)
          have := bb_lip (T.X z) (T.X q)
          gcongr
          linarith
      _ = _ := by rw [w₀]; field_simp

/-- The crease. -/
lemma crease_jet (k : Cst) : ∃ K : ℝ, 0 ≤ K ∧ ∀ T : Th k, T.Sm → ∀ q, |T.X q| < 3 / 2 →
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ T.H z) ∧ Lp (K / T.ε) (fderiv ℝ T.H) q := by
  obtain ⟨K, hK, H⟩ := mode_jet (k := k) 0
  have e1 : ∀ T : Th k, mG 0 T = T.H := fun T ↦ funext fun q ↦ by rw [mG, L]; ring
  refine ⟨K + 8, by positivity, fun T hT q hX ↦ ?_⟩
  have hε := T.hε
  have hX2 : |T.X q| < 2 := by linarith
  rcases le_or_gt |T.τ q| 1 with h | h
  · obtain ⟨j1, j2⟩ := H T hT q ⟨hX, h⟩
    rw [e1] at j1 j2
    exact ⟨j1, j2.mono (by gcongr; linarith)⟩
  · have hy : q 1 ≠ 0 := fun h0 ↦ by
      rw [abs_τ hT hX2, h0, abs_zero, zero_div] at h
      linarith
    have hτ : ContinuousAt T.τ q :=
      (Fold.hasFDerivAt_τ (ξ_pos hT hX2).ne' (dξ (T := T) (q 0))).continuousAt
    have hev : ∀ᶠ z in 𝓝 q, |T.X z| < 2 ∧ 1 ≤ |T.τ z| :=
      ((continuous_X (T := T)).abs.continuousAt.eventually_lt continuousAt_const hX2).and
        ((continuousAt_const.eventually_lt hτ.abs h).mono fun z hz ↦ hz.le)
    obtain ⟨j1, j2⟩ := (cyl_jet T hy).1
    exact jet_congr (hev.mono fun z hz ↦ (crease_out hT hz.1 hz.2).1)
      ⟨j1, j2.mono (by gcongr; linarith)⟩

/-- The corners of the pieces. -/
def Crn (T : Th k) : Set ℝ² := {q | (|T.X q| = 1 ∨ |T.X q| = 1 / 2) ∧
    ∃ i : Ix, (T.fr i).η q = -3 ∨ (T.fr i).η q = 0 ∨ (T.fr i).η q = 3}

lemma finite_crn (T : Th k) : T.Crn.Finite := by
  have hw := T.w₀_pos
  obtain ⟨g, hg⟩ : ∃ g : ℝ × Ix × ℝ → ℝ², g =
      fun a ↦ !₂[T.w₀ * a.1, th a.2.1 * (T.w₀ * a.2.2) + tc a.2.1 * (T.ε * T.ωb a.1)] := ⟨_, rfl⟩
  have hf : (({1, -1, 1 / 2, -(1 / 2)} : Set ℝ) ×ˢ ((Set.univ : Set Ix) ×ˢ
      ({-3, 0, 3} : Set ℝ))).Finite := (Set.toFinite _).prod (Set.finite_univ.prod (Set.toFinite _))
  refine (hf.image g).subset fun q hq ↦ ?_
  obtain ⟨h1, i, h2⟩ := hq
  refine ⟨(T.X q, i, (T.fr i).η q), ⟨?_, mem_univ _, h2⟩, ?_⟩
  · simp only [mem_insert_iff, mem_singleton_iff]
    rcases h1 with h | h
    · rcases (abs_eq zero_le_one).1 h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases (abs_eq (by norm_num)).1 h with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  · have e0 : T.w₀ * T.X q = q 0 := by rw [X]; field_simp
    have θθ : th i * th i = 1 := by rcases th_or i with h | h <;> rw [h] <;> norm_num
    have e1 : th i * (T.w₀ * (T.fr i).η q) + tc i * (T.ε * T.ωb (T.X q)) = q 1 := by
      have : T.w₀ * (T.fr i).η q = th i * (q 1 - tc i * (T.ε * T.ωb (T.X q))) := by
        rw [η_eq]; field_simp
      rw [this]
      linear_combination (q 1 - tc i * (T.ε * T.ωb (T.X q))) * θθ
    rw [hg]
    ext j
    revert j
    exact Fin.forall_fin_two.2 ⟨e0, e1⟩

lemma ev_crn (T : Th k) (q : ℝ²) : ∀ᶠ x in 𝓝 q, x ≠ q → x ∉ T.Crn := by
  have h :=
    (T.finite_crn.subset (sdiff_subset (t := {q}))).isClosed.isOpen_compl.mem_nhds
      (x := q) (by simp)
  filter_upwards [h] with x hx hne hxc using hx ⟨hxc, hne⟩

/-- At the end of the tooth, a corner or not, one of the boxes has `η = 0`. -/
lemma η_end_zero {q : ℝ²} (h : |q 1| = T.xb q) : ∃ u, (T.fr (true, u)).η q = 0 := by
  have hw := T.w₀_pos
  obtain ⟨u, hu⟩ : ∃ u : Bool, sg (true, u) * q 1 = |q 1| := by
    rcases abs_choice (q 1) with h | h
    · exact ⟨true, by rw [h]; exact one_mul _⟩
    · exact ⟨false, by rw [h]; exact neg_one_mul _⟩
  have e := η_end (T := T) u q
  rw [hu, h, sub_self] at e
  exact ⟨u, (mul_eq_zero.1 e).resolve_left hw.ne'⟩

lemma expand_sum {f g h : ℝ} {a b x : ℝ} (h1 : |f - g| ≤ a * x)
    (h2 : |g - h| ≤ b * x) : |f - h| ≤ (a + b) * x := by
  have := abs_sub_le f g h
  linarith

/-- **The expansion at all points which are not corners.** -/
lemma glue_expand (k : Cst) : ∃ A' : ℝ, 0 ≤ A' ∧ ∀ (T : Th k) (c C' A K r : ℝ)
    (G : Ix → ℝ² → ℝ) (V : Ix → Fin 2 → ℝ² → ℝ), 0 ≤ A → 0 < r → T.Sm → 8 * T.l ≤ k.h → (∀ i,
    Piece c C' A K r T i (G i) (V i)) → ∀ q, |T.X q| < 3 / 2 → q ∉ T.Crn → ∃ P : ℝ² →L[ℝ] ℝ, ∀ᶠ z in
    𝓝 q, |glue T (FG T G) z - glue T (FG T G) q - P (z - q)| ≤ (A + A') / T.ε * ‖z - q‖ ^ 2 := by
  obtain ⟨A₂, hA₂, HJ⟩ := glue_hess k
  obtain ⟨A₃, hA₃, HH⟩ := crease_jet k
  refine ⟨A₂ + A₃ + 9, by positivity, fun T c C' A K r G V hA hr hT hl' hP q hX hq ↦ ?_⟩
  have hε := T.hε
  have hw := T.w₀_pos
  have hl := T.hl
  have hX2 : |T.X q| < 2 := by linarith
  obtain ⟨-, far⟩ := far hT hl' hX2
  have hG := fam_G hT hP
  obtain ⟨g, hg⟩ : ∃ g, g = glue T (FG T G) := ⟨_, rfl⟩
  have geq : ∀ {z : ℝ²} {a : Rgn}, z ∈ T.C a → g z = FG T G a z :=
    fun h ↦ by rw [hg]; exact hG.glue_eq hr hT hl' h
  rw [← hg]
  -- comparison with a function which is differentiable at `q`
  have cmp : ∀ (f : ℝ² → ℝ) (B : ℝ),
      0 ≤ B → B ≤ A₃ + 8 → ((∀ᶠ z in 𝓝 q, DifferentiableAt ℝ f z) ∧ Lp (B / T.ε) (fderiv ℝ f) q) →
      g q = f q → (∀ᶠ z in 𝓝 q, |g z - f z| ≤ (A + 1) / T.ε * ‖z - q‖ ^ 2) → ∃ P : ℝ² →L[ℝ] ℝ,
      ∀ᶠ z in 𝓝 q, |g z - g q - P (z - q)| ≤ (A + (A₂ + A₃ + 9)) / T.ε * ‖z - q‖ ^ 2 :=
    fun f B hB0 hB hf hq hz ↦ by
    refine ⟨fderiv ℝ f q, ?_⟩
    filter_upwards [expand_of_jet hf.1 hf.2, hz] with z z1 z2
    rw [hq]
    have e :
        g z - f q - fderiv ℝ f q (z - q) = (g z - f z) + (f z - f q - fderiv ℝ f q (z - q)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add z2 z1).trans ?_)
    rw [← add_mul, ← add_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hε.le) (sq_nonneg _)
  -- the bump
  have bump : ∀ {z : ℝ²} {x : ℝ}, |T.X q| = 1 → |T.X z| ≤ 1 → |x| ≤ bf (T.X z) →
      |T.σ * (T.w₀ * T.l) * x| ≤ 1 / T.ε * ‖z - q‖ ^ 2 := by
    intro z x h1 hz1 hx
    have hσ : |T.σ| = 1 := by rcases T.hσ with h | h <;> simp [h]
    have a2 : 1 - |T.X z| ≤ ‖z - q‖ / T.w₀ := by
      rw [← h1]
      refine (abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [X, X, ← sub_div, abs_div, abs_of_pos hw, abs_sub_comm]
      have : |z 0 - q 0| ≤ ‖z - q‖ := abs_coord_le (z - q) 0
      gcongr
    have a3 : (1 - |T.X z|) ^ 2 ≤ (‖z - q‖ / T.w₀) ^ 2 := pow_le_pow_left₀ (by linarith) a2 2
    have a4 := (bf_dist hz1).2
    have a5 := sq_nonneg (1 - |T.X z|)
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos (by positivity : 0 < T.w₀ * T.l)]
    calc _ ≤ T.w₀ * T.l * (‖z - q‖ / T.w₀) ^ 2 := by gcongr; linarith
      _ = _ := by rw [w₀]; field_simp
  have ex : ∀ᶠ z in 𝓝 q, (∀ a, z ∈ T.C a → q ∈ T.C a) := ev_mem q
  have hmode : ∀ {z : ℝ²}, z ∈ T.Ω → (∃ i, z ∈ T.B i) ∨ ∃ b, z ∈ T.C (m b) := fun {z} hz ↦ by
    by_cases h : ∃ i, z ∈ T.B i
    · exact .inl h
    · obtain ⟨m1, m2⟩ := mode_mem hT hl' hz fun i hi ↦ h ⟨i, hi⟩
      by_cases h2 : T.xb z / 2 ≤ |z 1|
      · exact .inr ⟨_, m1 h2⟩
      · exact .inr ⟨_, m2 h2⟩
  by_cases hqΩ : q ∈ T.Ω
  · obtain ⟨j1, j2⟩ := HJ T c C' A K r G V hA hr hT hl' hP q hqΩ
    rw [← hg] at j1 j2
    refine ⟨fderiv ℝ g q, (expand_of_jet j1 j2).mono fun z hz ↦ hz.trans ?_⟩
    gcongr
    linarith
  rcases lt_trichotomy |T.X q| 1 with h1 | h1 | h1
  · -- the ends
    have hy : T.xb q ≤ |q 1| := not_lt.1 fun h ↦ hqΩ ⟨h1, h⟩
    have hy0 : q 1 ≠ 0 := abs_pos.1 (by linarith)
    refine cmp T.cG 8 (by norm_num) (by linarith) (cyl_jet T hy0).2 (geq (a := o₁) ⟨h1.le, hy⟩) ?_
    have hE : ∀ᶠ z in 𝓝 q,
        ∀ i : Ix, q ∈ T.C (p i) → z ∈ T.B i → |G i z - T.cG z| ≤ A / T.ε * ‖z - q‖ ^ 2 := by
      rw [eventually_all]
      intro i
      by_cases hi : q ∈ T.C (p i)
      swap
      · exact .of_forall fun z h ↦ absurd h hi
      obtain ⟨-, a1, a2⟩ := hi
      have g2 := mul_le_mul_of_nonneg_left a2 hw.le
      have key : i.1 = true ∧ (T.fr i).η q = 0 := by
        rcases i with ⟨_ | _, u⟩ <;> simp only [h0, Bool.cond_true, Bool.cond_false] at a1
        · obtain ⟨e, -⟩ := mem_mid hT hl' h1.le a1
          exfalso
          linarith
        · obtain ⟨e, -⟩ := mem_end hT hl' h1.le a2
          exact ⟨rfl, le_antisymm (le_of_mul_le_mul_left (by rw [e]; linarith) hw) a1⟩
      have hh : |T.X q| ≠ 1 / 2 := fun h ↦ hq ⟨.inr h, i, .inr (.inl key.2)⟩
      exact ((hP i).touchE key.1 q h1 hh key.2).mono fun z hz _ hzB ↦ hz hzB
    have hX' : ∀ᶠ z in 𝓝 q, |T.X z| < 1 :=
      (continuous_X (T := T)).abs.continuousAt.eventually_lt continuousAt_const h1
    filter_upwards [ex, hE, hX'] with z z1 z2 z3
    by_cases hzΩ : z ∈ T.Ω
    · rcases hmode hzΩ with ⟨i, hi⟩ | ⟨b, hb⟩
      · rw [geq (B_sub hi)]
        refine (z2 i (z1 _ (B_sub hi)) hi).trans ?_
        gcongr
        linarith
      · exfalso
        have := z1 _ hb
        cases b
        · linarith [this.2]
        · linarith [this.2.1]
    · rw [geq (a := o₁) ⟨z3.le, not_lt.1 fun h ↦ hzΩ ⟨z3, h⟩⟩]
      change |T.cG z - T.cG z| ≤ _
      rw [sub_self, abs_zero]
      positivity
  · -- the seams
    have hH0 : ∀ z, FG T G o₀ z = T.H z := fun z ↦ by change mG 0 T z = _; rw [mG, L]; ring
    refine cmp T.H A₃ hA₃ (by linarith) (HH T hT q hX) ((geq (a := o₀) h1.ge).trans (hH0 q)) ?_
    have hS : ∀ᶠ z in 𝓝 q,
        ∀ i : Ix, q ∈ T.C (p i) → z ∈ T.B i → |G i z - T.H z| ≤ A / T.ε * ‖z - q‖ ^ 2 := by
      rw [eventually_all]
      intro i
      by_cases hi : q ∈ T.C (p i)
      swap
      · exact .of_forall fun z h ↦ absurd h hi
      obtain ⟨-, a1, a2⟩ := hi
      have n1 : (T.fr i).η q ≠ -3 := fun h ↦ hq ⟨.inl h1, i, .inl h⟩
      have n2 : (T.fr i).η q ≠ 0 := fun h ↦ hq ⟨.inl h1, i, .inr (.inl h)⟩
      have n3 : (T.fr i).η q ≠ 3 := fun h ↦ hq ⟨.inl h1, i, .inr (.inr h)⟩
      have n4 : h0 i.1 ≠ (T.fr i).η q := by
        rcases i with ⟨_ | _, u⟩
        · exact n1.symm
        · exact n2.symm
      exact ((hP i).touchS q h1 (lt_of_le_of_ne a1 n4) (lt_of_le_of_ne a2 n3) n2).mono
        fun z hz _ hzB ↦ hz hzB
    have hO : ∀ᶠ z in 𝓝 q, T.xb q ≤ |q 1| → T.H z = T.d * |z 1| := by
      by_cases hy : T.xb q ≤ |q 1|
      swap
      · exact .of_forall fun z h ↦ absurd h hy
      have hy' : T.xb q < |q 1| := lt_of_le_of_ne hy fun h ↦ by
        obtain ⟨u, hu⟩ := η_end_zero h.symm
        exact hq ⟨.inl h1, _, .inr (.inl hu)⟩
      have e : T.ξ (q 0) = T.xb q := by
        change T.ε * T.ω (T.X q) = _
        rw [ω_seam hT h1, xb]
      have hτ : 1 < |T.τ q| := by
        rw [abs_τ hT hX2, lt_div_iff₀ (ξ_pos hT hX2), one_mul, e]
        exact hy'
      have c : ContinuousAt T.τ q :=
        (Fold.hasFDerivAt_τ (ξ_pos hT hX2).ne' (dξ (T := T) (q 0))).continuousAt
      filter_upwards [(continuous_X (T := T)).abs.continuousAt.eventually_lt continuousAt_const hX2,
        continuousAt_const.eventually_lt c.abs hτ] with z z1 z2 _
      exact (crease_out hT z1 z2.le).1
    filter_upwards [ex, hS, hO] with z z1 z2 z3
    have h8 : 1 / T.ε * ‖z - q‖ ^ 2 ≤ (A + 1) / T.ε * ‖z - q‖ ^ 2 := by gcongr; linarith
    by_cases h5 : 1 ≤ |T.X z|
    · rw [geq (a := o₀) h5, hH0, sub_self, abs_zero]
      positivity
    push Not at h5
    by_cases hzΩ : z ∈ T.Ω
    · rcases hmode hzΩ with ⟨i, hi⟩ | ⟨b, hb⟩
      · rw [geq (B_sub hi)]
        refine (z2 i (z1 _ (B_sub hi)) hi).trans ?_
        gcongr
        linarith
      · rw [geq hb]
        change |mG (Sg b) T z - T.H z| ≤ _
        rw [mG, add_sub_cancel_left, L, show Sg b * T.σ * (T.w₀ * T.l) * (bf (T.X z) / 2) =
          T.σ * (T.w₀ * T.l) * (Sg b * bf (T.X z) / 2) by ring]
        refine (bump h1 h5.le ?_).trans h8
        have h6 := bf_nonneg (T.X z)
        have h7 : |Sg b| = 1 := by rcases Sg_or b with h | h <;> simp [h]
        rw [abs_div, abs_mul, h7, one_mul, abs_of_nonneg h6, abs_two]
        linarith
    · have hz1 : z ∈ T.C o₁ := ⟨h5.le, not_lt.1 fun h ↦ hzΩ ⟨h5, h⟩⟩
      rw [geq hz1, z3 (z1 _ hz1).2]
      change |T.cG z - _| ≤ _
      rw [cG, add_sub_cancel_left]
      exact (bump h1 h5.le (abs_of_nonneg (bf_nonneg _)).le).trans h8
  · -- the crease
    have hH0 : ∀ z, FG T G o₀ z = T.H z := fun z ↦ by change mG 0 T z = _; rw [mG, L]; ring
    refine cmp T.H A₃ hA₃ (by linarith) (HH T hT q hX) ((geq (a := o₀) h1.le).trans (hH0 q)) ?_
    filter_upwards [continuousAt_const.eventually_lt (continuous_X (T := T)).abs.continuousAt h1]
        with z hz
    rw [geq (a := o₀) hz.le, hH0, sub_self, abs_zero]
    positivity

/-- **The second derivatives of the scalar**, also across the boundary of the tooth. -/
lemma glue_jet (k : Cst) :
    ∃ A' : ℝ, 0 ≤ A' ∧ ∀ (T : Th k) (c C' A K r : ℝ) (G : Ix → ℝ² → ℝ) (V : Ix → Fin 2 → ℝ² → ℝ),
    0 ≤ A → 0 ≤ K → 0 < r → T.Sm → 8 * T.l ≤ k.h → (∀ i, Piece c C' A K r T i (G i) (V i)) →
    ∀ q, |T.X q| < 3 / 2 → (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (glue T (FG T G)) z) ∧
    Lp ((6 * A + A') / T.ε) (fderiv ℝ (glue T (FG T G))) q := by
  obtain ⟨A₁, hA₁, H⟩ := glue_expand k
  obtain ⟨K₂, hK₂, HL⟩ := fam_lip k
  refine ⟨6 * A₁, by positivity, fun T c C' A K r G V hA hK hr hT hl' hP q hX ↦ ?_⟩
  have hε := T.hε
  have hG := fam_G hT hP
  have hev : ∀ᶠ z in 𝓝 q, |T.X z| < 3 / 2 :=
    (continuous_X (T := T)).abs.continuousAt.eventually_lt continuousAt_const hX
  obtain ⟨j1, j2⟩ :=
    jet_of_expand (G := glue T (FG T G)) (A := (A + A₁) / T.ε) (by positivity) (q := q) (by
      filter_upwards [hev] with z hz
      have key := HL T _ _ _ _ _ G V hK hT hl' hP z hz
      exact (hG.glue_lp hr hT hl' fun a ha ↦ (key a ha).1).continuousAt) (by
      filter_upwards [hev, ev_crn T q] with z hz h1 hne
      exact H T c C' A K r G V hA hr hT hl' hP z hz (h1 hne))
  exact ⟨j1, j2.mono (le_of_eq (by ring))⟩

lemma glue_near (hT : T.Sm) (hl : 8 * T.l ≤ k.h) (hr : 0 < r)
    (hP : ∀ i, Piece c C' A K r T i (G i) (V i)) {q : ℝ²}
    (hX : |T.X q| ≤ 3 / 8) (h1 : |q 1| < T.xb q) (h2 : T.xb q - |q 1| < 3 * T.w₀) :
    |glue T (FG T G) q - T.cG q| ≤ A * (T.l / T.w₀) * (T.xb q - |q 1|) ^ 2 := by
  have hw := T.w₀_pos
  obtain ⟨u, hu⟩ : ∃ u : Bool, sg (true, u) * q 1 = |q 1| := by
    rcases abs_choice (q 1) with h | h
    · exact ⟨true, by rw [h]; exact one_mul _⟩
    · exact ⟨false, by rw [h]; exact neg_one_mul _⟩
  have e := η_end (T := T) u q
  rw [hu] at e
  have e' : (T.fr (true, u)).η q = (T.xb q - |q 1|) / T.w₀ := by rw [← e]; field_simp
  have hη : 0 < (T.fr (true, u)).η q ∧ (T.fr (true, u)).η q < 3 := by
    rw [e']
    exact ⟨div_pos (by linarith) hw, by rwa [div_lt_iff₀ hw]⟩
  have hB : q ∈ T.B (true, u) := ⟨abs_lt.1 (by change |T.X q| < 1; linarith), hη.1, hη.2⟩
  have hy : 0 ≤ tc (true, u) * q 1 := by
    have : tc (true, u) * q 1 = |q 1| := by rw [← hu, tc]; simp
    rw [this]
    exact abs_nonneg _
  rw [((fam_G hT hP).glue_box hr hT hl hB).self_of_nhds]
  refine ((hP (true, u)).side rfl q hB hX hy).trans (le_of_eq ?_)
  rw [e']
  field_simp

/-- The defect in the tooth. -/
lemma glue_defect (k : Cst) : ∃ δ c₂ C₂ : ℝ, 0 < δ ∧ 0 < c₂ ∧ 0 < C₂ ∧ ∀ (T : Th k)
    (c₁ C₁ A K r : ℝ) (G : Ix → ℝ² → ℝ) (V : Ix → Fin 2 → ℝ² → ℝ), 0 < r → T.Sm → 8 * T.l ≤ k.h →
    T.ε / T.l ^ 3 ≤ δ → (∀ i, Piece c₁ C₁ A K r T i (G i) (V i)) → ∀ᵐ q, q ∈ T.Ω → ∀ d : ℝ²,
    min c₁ c₂ * T.β q ^ 2 * ‖d‖ ^ 2 ≤ qs (glue T (FG T G)) (fun j ↦ glue T (FV T V j)) q d ∧
    qs (glue T (FG T G)) (fun j ↦ glue T (FV T V j)) q d ≤ max C₁ C₂ * T.β q ^ 2 * ‖d‖ ^ 2 := by
  obtain ⟨δ₂, c₂, C₂, hδ₂, hc₂, hC₂, HM⟩ := mode_defect k
  refine ⟨δ₂, c₂, C₂, hδ₂, hc₂, hC₂, fun T c₁ C₁ A K r G V hr hT hl' hδ hP ↦ ?_⟩
  have hG := fam_G hT hP
  have hV := fam_V hT hP
  have hbox : ∀ᵐ q, ∀ i, q ∈ T.B i →
      ∀ d : ℝ², c₁ * T.l ^ 2 * Bx.hh i.1 ((T.fr i).loc q) ^ 2 * ‖d‖ ^ 2 ≤ qs (G i) (V i) q d ∧
      qs (G i) (V i) q d ≤ C₁ * T.l ^ 2 * Bx.hh i.1 ((T.fr i).loc q) ^ 2 * ‖d‖ ^ 2 :=
    ae_all_iff.2 fun i ↦ (hP i).defect
  filter_upwards [hbox, ae_τ T hT] with q h1 h2 hq d
  have hX : |T.X q| < 1 := hq.1
  by_cases h : ∃ i, q ∈ T.B i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨g1, g2⟩ := h1 i hi d
    rw [qs_congr (hG.glue_box hr hT hl' hi) (fun j ↦ (hV j).glue_box hr hT hl' hi), β_box hT hl' hi]
    refine ⟨le_trans ?_ g1, g2.trans ?_⟩
    · calc _ = min c₁ c₂ * (T.l ^ 2 * Bx.hh i.1 ((T.fr i).loc q) ^ 2 * ‖d‖ ^ 2) := by ring
        _ ≤ c₁ * (T.l ^ 2 * Bx.hh i.1 ((T.fr i).loc q) ^ 2 * ‖d‖ ^ 2) := by
          gcongr; exact min_le_left _ _
        _ = _ := by ring
    · calc _ = C₁ * (T.l ^ 2 * Bx.hh i.1 ((T.fr i).loc q) ^ 2 * ‖d‖ ^ 2) := by ring
        _ ≤ max C₁ C₂ * (T.l ^ 2 * Bx.hh i.1 ((T.fr i).loc q) ^ 2 * ‖d‖ ^ 2) := by
          gcongr; exact le_max_left _ _
        _ = _ := by ring
  · obtain ⟨m1, m2⟩ := mode_mem hT hl' hq fun i hi ↦ h ⟨i, hi⟩
    obtain ⟨b, hb⟩ : ∃ b, q ∈ T.C (m b) := by
      by_cases h2 : T.xb q / 2 ≤ |q 1|
      exacts [⟨true, m1 h2⟩, ⟨false, m2 h2⟩]
    obtain ⟨g1, g2⟩ := HM T hT hδ (Sg b) q hX.le (h2 (by linarith))
      (τ_mode hT hl' hb).2 d
    rw [qs_congr (hG.glue_mode hr hT hl' hq hb) (fun j ↦ (hV j).glue_mode hr hT hl' hq hb),
      β_mode hT hl' hb]
    refine ⟨le_trans ?_ g1, le_trans g2 ?_⟩
    · calc _ = min c₁ c₂ * (T.l ^ 2 * (1 - |T.X q|) ^ 2 * ‖d‖ ^ 2) := by ring
        _ ≤ c₂ * (T.l ^ 2 * (1 - |T.X q|) ^ 2 * ‖d‖ ^ 2) := by gcongr; exact min_le_right _ _
        _ = _ := by ring
    · calc _ = C₂ * (T.l ^ 2 * (1 - |T.X q|) ^ 2 * ‖d‖ ^ 2) := by ring
        _ ≤ max C₁ C₂ * (T.l ^ 2 * (1 - |T.X q|) ^ 2 * ‖d‖ ^ 2) := by gcongr; exact le_max_right _ _
        _ = _ := by ring

/-- **[CM], Proposition 6.1: the pair in the whole tooth.** All constants depend only on the bounds
for the slope `d` of the crease and for the slopes of the tent, and on the profile. -/
theorem cap (k : Cst) : ∃ δ c C A K : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ 0 < A ∧ 0 < K ∧
    ∀ T : Th k, T.l ≤ δ → T.ε / T.l ^ 3 ≤ δ → ∃ G V, Tooth T c C A K G V := by
  obtain ⟨δ₁, c₁, C₁, A₁, K₁, r, hδ₁, hc₁, hC₁, hA₁, hK₁, ⟨hr, -⟩, HP⟩ := pieces k
  obtain ⟨δ₂, c₂, C₂, hδ₂, hc₂, hC₂, HM⟩ := glue_defect k
  obtain ⟨K₂, hK₂, HL⟩ := fam_lip k
  obtain ⟨A₂, hA₂, HJ⟩ := glue_jet k
  have hsm : 0 < small k := by linarith [small_ge k, k.hΛ]
  have hh := k.hh
  refine ⟨min (min δ₁ δ₂) (min (k.h / 8) (1 / (4 * small k))), min c₁ c₂,
    max C₁ C₂, 6 * A₁ + A₂, K₁ + K₂, by positivity, by positivity,
    by positivity, by positivity, by positivity, fun T hl hδ ↦ ?_⟩
  have hl' : 8 * T.l ≤ k.h := by linarith [hl.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hT : T.Sm := by
    have := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    change small k * (T.ε / T.l ^ 3) ≤ 1 / 4
    linarith
  choose G V hP using HP T hT hl' (hδ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hG := fam_G hT hP
  have hV := fam_V hT hP
  refine ⟨glue T (FG T G), fun j ↦ glue T (FV T V j),
      ⟨fun q hq hX ↦ ?_, fun q hX ↦ ?_, fun q hX ↦ ?_, fun q h1 h2 h3 ↦
      (glue_near hT hl' hr hP h1 h2 h3).trans (by have := T.hl; have := T.w₀_pos; gcongr; linarith),
      HJ T _ _ _ _ _ G V hA₁.le hK₁.le hr hT hl' hP,
      HM T _ _ _ _ _ G V hr hT hl' (hδ.trans ((min_le_left _ _).trans (min_le_right _ _))) hP⟩⟩
  · have hc : q ∈ T.C o₁ := ⟨hX.le, not_lt.1 fun h ↦ hq ⟨hX, h⟩⟩
    exact ⟨hG.glue_eq hr hT hl' hc, fun j ↦ (hV j).glue_eq hr hT hl' hc⟩
  · have hc : q ∈ T.C o₀ := hX
    have hL : L 0 T q = 0 := by rw [L]; ring
    refine ⟨(hG.glue_eq hr hT hl' hc).trans ?_, fun j ↦ ((hV j).glue_eq hr hT hl' hc).trans ?_⟩
    · change mG 0 T q = _
      rw [mG, hL, add_zero]
    · change mV 0 bR T j q = _
      rw [mV, hL]
      ring
  · have key := HL T _ _ _ _ _ G V hK₁.le hT hl' hP q hX
    exact ⟨hG.glue_lp hr hT hl' fun a ha ↦ (key a ha).1,
      fun j ↦ (hV j).glue_lp hr hT hl' fun a ha ↦ (key a ha).2 j⟩

end Th

end Confinement
