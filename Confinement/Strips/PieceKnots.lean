/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.PieceField

/-!
# The knots and the reference strip

[CM], Lemma 6.4. Two adjacent pieces agree to first order on the ruling which passes through the
common knot. The rulings are straight lines, also in the original coordinates, and they are ordered.
For `θ = 0` the pieces are given by explicit polynomials.
-/

open Set Filter MeasureTheory intervalIntegral Topology Metric
open scoped ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The first coordinate of the point is increasing. -/
theorem Field.lt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : E × ℝ² → ℝ²}
    {g : E × ℝ² → ℝ} {v : E × ℝ² → ℝ²} {K : Set ℝ²} {ρ r : ℝ} {G : E × ℝ² → ℝ} {V : E × ℝ² → ℝ²}
    (F : Field Ψ g v K ρ r G V) (hΨ : ContDiff ℝ ∞ Ψ) (hK : Convex ℝ K) {θ : E}
    (hθ : θ ∈ ball (0 : E) ρ) {Y s t : ℝ} (hs : !₂[s, Y] ∈ K) (ht : !₂[t, Y] ∈ K) (hst : s < t) :
    Ψ (θ, !₂[s, Y]) 0 < Ψ (θ, !₂[t, Y]) 0 := by
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ (!₂[x, Y] : ℝ²)) (e 0) x := fun x ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (!₂[0, Y] : ℝ²) + x • e 0) (e 0) x := by
      simpa using ((hasDerivAt_id x).smul_const (e 0 : ℝ²)).const_add (!₂[0, Y] : ℝ²)
    refine h1.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    ext i
    fin_cases i <;> simp [e]
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ Ψ (θ, !₂[x, Y]) 0)
      (fderiv ℝ (fun y ↦ Ψ (θ, y)) !₂[x, Y] (e 0) 0) x := fun x ↦ by
    have h2 :
        HasDerivAt (fun x : ℝ ↦ Ψ (θ, !₂[x, Y])) (fderiv ℝ (fun y ↦ Ψ (θ, y)) !₂[x, Y] (e 0)) x :=
      HasFDerivAt.comp_hasDerivAt (l := fun y ↦ Ψ (θ, y)) x (diff_right hΨ θ _).hasFDerivAt (hl x)
    exact (co 0).hasFDerivAt.comp_hasDerivAt x h2
  refine strictMonoOn_of_deriv_pos (convex_Icc s t)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x hx ↦ ?_)
    (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst
  rw [interior_Icc] at hx
  rw [(hd x).deriv]
  refine F.mono θ hθ _ ?_
  have ht' : 0 < t - s := by linarith
  have hc := hK hs ht (a := (t - x) / (t - s))
      (b := (x - s) / (t - s)) (div_nonneg (by linarith [hx.2]) ht'.le)
      (div_nonneg (by linarith [hx.1]) ht'.le) (by rw [← add_div, div_eq_one_iff_eq ht'.ne']; ring)
  convert hc using 1
  ext i
  fin_cases i
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring

namespace Pc

open Six

variable {a b c b' c' : ℝ} {ψ₀ : ℝ → ℝ}

/-! ### Two pieces at a knot -/

/-- The coefficients depend only on the strip. -/
lemma I_same (H : LB ψ₀) (u : Pr) (k : Option (Fin 2)) {v : ℝ} (h : Same b c ψ₀ v)
    (h' : Same b' c' ψ₀ v) : I₀ a b c ψ₀ u k v = I₀ a b' c' ψ₀ u k v ∧
    I₁ a b c ψ₀ u k v = I₁ a b' c' ψ₀ u k v ∧ I₂ a b c ψ₀ u k v = I₂ a b' c' ψ₀ u k v := by
  obtain ⟨h1, h2, h3⟩ := I_eq (a := a) H u k h
  obtain ⟨h1', h2', h3'⟩ := I_eq (a := a) H u k h'
  rw [h1, h2, h3, h1', h2', h3']
  exact ⟨rfl, rfl, rfl⟩

lemma L_same (H : LB ψ₀) (u : Pr) (k : Option (Fin 2)) {q : ℝ²}
    (h : Same b c ψ₀ (q 0)) (h' : Same b' c' ψ₀ (q 0)) :
    L a b c ψ₀ u k q = L a b' c' ψ₀ u k q ∧ ∀ d, D a b c ψ₀ u k q d = D a b' c' ψ₀ u k q d := by
  obtain ⟨h1, h2, h3⟩ := I_same (a := a) H u k h h'
  refine ⟨by rw [L, L, h1, h2, h3], fun d ↦ by rw [D, D, h1, h2]⟩

/-- **Two pieces agree to first order** on every ruling which belongs to both of them. -/
theorem contact (H : LB ψ₀) {K : Set ℝ²} {ρ r ρ' r' : ℝ} {G G' : Th × ℝ² → ℝ} {V V' : Th × ℝ² → ℝ²}
    (P : IsPiece a b c ψ₀ K ρ r G V) (P' : IsPiece a b' c' ψ₀ K ρ' r' G' V')
    {θ : Th} (hθ : θ ∈ ball (0 : Th) ρ) (hθ' : θ ∈ ball (0 : Th) ρ') {q : ℝ²}
    (hq : q ∈ K) (h : Same b c ψ₀ (q 0)) (h' : Same b' c' ψ₀ (q 0)) :
    pt a b c ψ₀ θ q = pt a b' c' ψ₀ θ q ∧ G (θ, pt a b c ψ₀ θ q) = G' (θ, pt a b c ψ₀ θ q) ∧
    V (θ, pt a b c ψ₀ θ q) = V' (θ, pt a b c ψ₀ θ q) ∧ fderiv ℝ (fun x ↦ G (θ, x))
    (pt a b c ψ₀ θ q) = fderiv ℝ (fun x ↦ G' (θ, x)) (pt a b c ψ₀ θ q) ∧ fderiv ℝ (fun x ↦ V (θ, x))
    (pt a b c ψ₀ θ q) = fderiv ℝ (fun x ↦ V' (θ, x)) (pt a b c ψ₀ θ q) := by
  have s := fun k ↦ L_same (a := a) H θ.1 k h h'
  have e1 : pt a b c ψ₀ θ q = pt a b' c' ψ₀ θ q := by
    rw [pt, pt, pt₀, pt₀, (s none).1, (s (some 0)).1]
  have e2 : gg a b c ψ₀ θ q = gg a b' c' ψ₀ θ q := by rw [gg, gg, (s none).1, (s (some 0)).1]
  have e3 : vv a b c ψ₀ θ q = vv a b' c' ψ₀ θ q := by
    rw [vv, vv, v₁, v₁, (s (some 1)).1, (s (some 0)).1]
  have d1 : ∀ d, fderiv ℝ (pt a b c ψ₀ θ) q d = fderiv ℝ (pt a b' c' ψ₀ θ) q d := fun d ↦ by
    rw [(derivs H θ q d).1, (derivs H θ q d).1, (s none).2, (s (some 0)).2]
  have d2 : ∀ d, fderiv ℝ (gg a b c ψ₀ θ) q d = fderiv ℝ (gg a b' c' ψ₀ θ) q d := fun d ↦ by
    rw [(derivs H θ q d).2.1, (derivs H θ q d).2.1, (s none).2, (s (some 0)).2]
  have d3 : ∀ d, fderiv ℝ (vv a b c ψ₀ θ) q d = fderiv ℝ (vv a b' c' ψ₀ θ) q d := fun d ↦ by
    rw [(derivs H θ q d).2.2, (derivs H θ q d).2.2, (s (some 1)).2, (s (some 0)).2]
  obtain ⟨v1, v2⟩ := P.val θ hθ q hq
  obtain ⟨v1', v2'⟩ := P'.val θ hθ' q hq
  obtain ⟨hs, hd⟩ := P.der θ hθ q hq
  obtain ⟨-, hd'⟩ := P'.der θ hθ' q hq
  simp only at v1 v2 v1' v2' hs hd hd'
  rw [← e1] at v1' v2' hd'
  refine ⟨e1, by rw [v1, v1', e2], by rw [v2, v2', e3], ?_, ?_⟩
  · ext1 y
    obtain ⟨d, rfl⟩ := hs y
    have := (hd' d).1
    rw [(hd d).1]
    change fderiv ℝ (gg a b c ψ₀ θ) q d = _
    change fderiv ℝ (fun x ↦ G' (θ, x)) (pt a b c ψ₀ θ q) (fderiv ℝ (pt a b' c' ψ₀ θ) q d) =
      fderiv ℝ (gg a b' c' ψ₀ θ) q d at this
    rw [d2, ← this, ← d1]
  · ext1 y
    obtain ⟨d, rfl⟩ := hs y
    have := (hd' d).2
    rw [(hd d).2]
    change fderiv ℝ (vv a b c ψ₀ θ) q d = _
    change fderiv ℝ (fun x ↦ V' (θ, x)) (pt a b c ψ₀ θ q) (fderiv ℝ (pt a b' c' ψ₀ θ) q d) =
      fderiv ℝ (vv a b' c' ψ₀ θ) q d at this
    rw [d3, ← this, ← d1]

/-! ### The rulings are straight -/

lemma L_line (u : Pr) (k : Option (Fin 2)) (v Y : ℝ) : L a b c ψ₀ u k !₂[v, Y] =
    L a b c ψ₀ u k !₂[v, 0] + Y * (L a b c ψ₀ u k !₂[v, 1] - L a b c ψ₀ u k !₂[v, 0]) := by
  simp [L, T]
  ring

/-- **The rulings are straight lines** in the original coordinates, and the fields are affine on
them. -/
theorem lines (θ : Th) (v Y : ℝ) : pt a b c ψ₀ θ !₂[v, Y] = pt a b c ψ₀ θ !₂[v, 0] +
    Y • (pt a b c ψ₀ θ !₂[v, 1] - pt a b c ψ₀ θ !₂[v, 0]) ∧ gg a b c ψ₀ θ !₂[v, Y] =
    gg a b c ψ₀ θ !₂[v, 0] + Y * (gg a b c ψ₀ θ !₂[v, 1] - gg a b c ψ₀ θ !₂[v, 0]) ∧ vv a b c ψ₀ θ
    !₂[v, Y] = vv a b c ψ₀ θ !₂[v, 0] + Y • (vv a b c ψ₀ θ !₂[v, 1] - vv a b c ψ₀ θ !₂[v, 0]) := by
  have h := fun k ↦ L_line (a := a) (b := b) (c := c) (ψ₀ := ψ₀) θ.1 k v Y
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [pt, pt₀, h none, h (some 0), T]
      ring
    · simp [pt]
  · simp only [gg]
    rw [h none, h (some 0)]
    ring
  · ext i
    fin_cases i
    · simp [vv, h (some 0)]
    · simp [vv, v₁, h (some 0), h (some 1)]
      ring

/-! ### The reference strip -/

/-- **The reference strip between two knots**: the scalar is `∫∫ ψ₀` and the first component of the
vector is `∫ (∫ ψ₀)²`. -/
theorem ref_same (H : LB ψ₀) {q : ℝ²} (h : Same b c ψ₀ (q 0)) :
    L a b c ψ₀ 0 none q = ∫ s in a..q 0, ∫ t in a..s, ψ₀ t ∧ L a b c ψ₀ 0 (some 0) q =
    ∫ s in a..q 0, (∫ t in a..s, ψ₀ t) ^ 2 ∧ L a b c ψ₀ 0 (some 1) q = 0 := by
  have z0 : ∀ s, z 0 s = 0 := fun s ↦ by simp [z, ql_nil]
  have τ0 : ∀ s, τ 0 s = s := fun s ↦ by simp [τ, ql_nil]
  have eψ : ψa ψ₀ 0 = ψ₀ := funext fun s ↦ by simp [ψa, ψ, ql_nil]
  have key : ∀ k, L a b c ψ₀ 0 k q = ∫ s in a..q 0, ∫ t in a..s, da a ψ₀ 0 k t := fun k ↦ by
    have hk := (f_da (a := a) (ψ₀ := ψ₀) H k).lb 0
    have p := LB.parts hk (.of_continuous (continuous_const (y := (1 : ℝ)))) a (q 0)
    obtain ⟨h1, h2, h3⟩ := I_eq (a := a) H 0 k h
    rw [L, h1, h2, h3, T_zero]
    simp only [z0, τ0]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_zero, neg_zero, zero_mul,
      add_zero] at p ⊢
    rw [intervalIntegral.integral_add ((hk.mul (.of_continuous (by fun_prop))).int _ _)
      ((hk.prim a).int _ _)] at p
    have e : ∫ s in a..q 0, da a ψ₀ 0 k s * (s - a) =
        (∫ s in a..q 0, da a ψ₀ 0 k s * s) - (∫ s in a..q 0, da a ψ₀ 0 k s) * a := by
      have hi : IntervalIntegrable (fun s ↦ da a ψ₀ 0 k s * s) volume a (q 0) :=
        (hk.mul (.of_continuous continuous_id)).int _ _
      rw [← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_sub hi ((hk.int _ _).mul_const _)]
      exact integral_congr fun s _ ↦ by ring
    rw [e] at p
    linarith
  refine ⟨by rw [key]; simp only [da, eψ], ?_, ?_⟩
  · rw [key]
    refine integral_congr fun s _ ↦ ?_
    rw [← integral_primitive_mul H.int]
    refine integral_congr fun t _ ↦ ?_
    simp only [da, pa, eψ, ite_true]
    ring
  · rw [key]
    have : ∀ t, da a ψ₀ 0 (some 1) t = 0 := fun t ↦ by simp [da, pa, z0]
    simp [this]

/-- **The reference strip as a polynomial**, also outside of the interval between the knots. -/
theorem ref_poly (H : LB ψ₀) : ∃ h s R : ℝ, s = ∫ t in a..b, ψ₀ t ∧ ∀ q : ℝ², L a b c ψ₀ 0 none q =
    h + s * (q 0 - b) + c / 2 * (q 0 - b) ^ 2 ∧ L a b c ψ₀ 0 (some 0) q = R + s ^ 2 * (q 0 - b) +
    s * c * (q 0 - b) ^ 2 + c ^ 2 / 3 * (q 0 - b) ^ 3 ∧ L a b c ψ₀ 0 (some 1) q = 0 := by
  have z0 : ∀ s, z 0 s = 0 := fun s ↦ by simp [z, ql_nil]
  have τ0 : ∀ s, τ 0 s = s := fun s ↦ by simp [τ, ql_nil]
  have eψ : ψa ψ₀ 0 = ψ₀ := funext fun s ↦ by simp [ψa, ψ, ql_nil]
  have eψ' : ψe c 0 = fun _ ↦ c := funext fun s ↦ by simp [ψe, ql_nil]
  obtain ⟨s, hs⟩ : ∃ s, s = ∫ t in a..b, ψ₀ t := ⟨_, rfl⟩
  have e0 : ∀ v, pe a b c ψ₀ 0 0 v = s + c * (v - b) := fun v ↦ by
    simp [pe, pr, eψ, eψ', hs]
    ring
  have e1 : ∀ v, pe a b c ψ₀ 0 1 v = 0 := fun v ↦ by simp [pe, pr, z0]
  refine ⟨s * b - ∫ t in a..b, ψ₀ t * t, s, s ^ 2 * b - ∫ t in a..b, da a ψ₀ 0 (some 0) t * t,
    hs, fun q ↦ ⟨?_, ?_, ?_⟩⟩
  · have i0 : I₀ a b c ψ₀ 0 none (q 0) = s + c * (q 0 - b) := e0 _
    have i1 : I₁ a b c ψ₀ 0 none (q 0) = 0 := by simp [I₁, pr, z0]
    have i2 :
        I₂ a b c ψ₀ 0 none (q 0) = -((∫ t in a..b, ψ₀ t * t) + c * ((q 0 ^ 2 - b ^ 2) / 2)) := by
      simp only [I₂, pr, da, de, eψ, eψ', τ0]
      rw [intervalIntegral.integral_const_mul, integral_id]
    rw [L, i0, i1, i2, T_zero]
    ring
  · have i0 : I₀ a b c ψ₀ 0 (some 0) (q 0) = (s + c * (q 0 - b)) ^ 2 := by
      have := exact_coef (a := a) (b := b) (c := c) H 0 1 0 (q 0)
      have h0 : I₀ a b c ψ₀ 0 none (q 0) = s + c * (q 0 - b) := e0 _
      rw [h0] at this
      linarith
    have i1 : I₁ a b c ψ₀ 0 (some 0) (q 0) = 0 := by simp [I₁, pr, z0]
    have i2 : I₂ a b c ψ₀ 0 (some 0) (q 0) =
        -((∫ t in a..b, da a ψ₀ 0 (some 0) t * t) + ((c * (s - c * b) * q 0 ^ 2 +
        2 * c ^ 2 / 3 * q 0 ^ 3) - (c * (s - c * b) * b ^ 2 + 2 * c ^ 2 / 3 * b ^ 3))) := by
      simp only [I₂, pr, τ0]
      congr 2
      refine integral_eq_sub_of_hasDerivAt (f :=
        fun t ↦ c * (s - c * b) * t ^ 2 + 2 * c ^ 2 / 3 * t ^ 3) (fun t _ ↦ ?_) ?_
      · refine (((hasDerivAt_pow 2 t).const_mul (c * (s - c * b))).add
          ((hasDerivAt_pow 3 t).const_mul (2 * c ^ 2 / 3))).congr_deriv ?_
        simp only [de, eψ', e0]
        push_cast
        ring
      · simp only [de, eψ', e0]
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [L, i0, i1, i2, T_zero]
    ring
  · have hd : ∀ t, da a ψ₀ 0 (some 1) t = 0 := fun t ↦ by simp [da, pa, z0]
    have hd' : ∀ t, de a b c ψ₀ 0 (some 1) t = 0 := fun t ↦ by simp only [de, e1, mul_zero]
    simp [L, I₀, I₁, I₂, pr, hd, hd']

end Pc

end Confinement
