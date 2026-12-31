/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapData
import Confinement.Strips.Fold
import Confinement.Strips.Mode

/-!
# The rounded crease and the constant mode: sizes

[CM], Section 6.1. A family of functions, depending on the tooth `T`, has size `a` if `|F| ≤ K a`
and `F` is Lipschitz with constant `K a / ε`, at all points of the strip in the tooth (`Sc`). This
is stable under products, and gives the bounds for the scalar, the vector and the gradient of the
pair with a constant mode (`mode_lip`, `mode_jet`).
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A continuous function which has a bounded derivative up to finitely many points is Lipschitz. -/
lemma lip_off_finite {f f' : ℝ → ℝ} {K : ℝ} (hc : Continuous f) {S : Set ℝ} (hS : S.Finite)
    (h : ∀ t ∉ S, HasDerivAt f (f' t) t ∧ |f' t| ≤ K) (x y : ℝ) : |f x - f y| ≤ K * |x - y| := by
  classical
  wlog hxy : y < x generalizing x y
  · rcases (not_lt.1 hxy).lt_or_eq with h1 | h1
    · rw [abs_sub_comm, abs_sub_comm x]
      exact this y x h1
    · rw [h1]
      simp
  rw [abs_of_pos (sub_pos.2 hxy)]
  obtain ⟨n, hn⟩ : ∃ n, (hS.toFinset.filter (fun t ↦ y < t ∧ t < x)).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
  by_cases he : ∃ p ∈ S, y < p ∧ p < x
  · obtain ⟨p, hp, h1, h2⟩ := he
    have k1 := ih _ (by
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun t ht ↦ ?_, fun h ↦ ?_⟩)
      · simp only [Finset.mem_filter] at ht ⊢
        exact ⟨ht.1, ht.2.1, ht.2.2.trans h2⟩
      · have : p ∈ hS.toFinset.filter (fun t ↦ y < t ∧ t < p) := by
          rw [h]
          simp [hp, h1, h2]
        simp at this) p y h1 rfl
    have k2 := ih _ (by
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun t ht ↦ ?_, fun h ↦ ?_⟩)
      · simp only [Finset.mem_filter] at ht ⊢
        exact ⟨ht.1, h1.trans ht.2.1, ht.2.2⟩
      · have : p ∈ hS.toFinset.filter (fun t ↦ p < t ∧ t < x) := by
          rw [h]
          simp [hp, h1, h2]
        simp at this) x p h2 rfl
    calc |f x - f y| = |(f x - f p) + (f p - f y)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add k2 k1
      _ = _ := by ring
  · push Not at he
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope f f' hxy hc.continuousOn fun t ht ↦
      (h t fun hS ↦ (he t hS ht.1).not_gt ht.2).1
    have h3 := (h c fun hS ↦ (he c hS hc1.1).not_gt hc1.2).2
    rw [hc2, abs_div, abs_of_pos (sub_pos.2 hxy), div_le_iff₀ (sub_pos.2 hxy)] at h3
    exact h3

lemma lp_iff {K : ℝ} {f : ℝ² → ℝ} {y : ℝ²} :
    Lp K f y ↔ ∀ᶠ z in 𝓝 y, |f z - f y| ≤ K * ‖z - y‖ := Iff.rfl

/-- Composition with a function of one variable. -/
lemma Lp.comp_lip {K C : ℝ} {f : ℝ² → ℝ} {y : ℝ²} (h : Lp K f y) {φ : ℝ → ℝ} (hC : 0 ≤ C)
    (hφ : ∀ᶠ t in 𝓝 (f y), |φ t - φ (f y)| ≤ C * |t - f y|) : Lp (C * K) (fun z ↦ φ (f z)) y := by
  filter_upwards [h, h.continuousAt.eventually hφ] with z h1 h2
  rw [Real.norm_eq_abs] at h1 ⊢
  exact h2.trans (by rw [mul_assoc]; gcongr)

lemma ev_deriv {φ : ℝ → ℝ} {m C δ x : ℝ} (h : HasDerivAt φ m x) (hm : |m| ≤ C) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 x, |φ t - φ x| ≤ (C + δ) * |t - x| := by
  filter_upwards [(hasDerivAt_iff_isLittleO.1 h).def hδ] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at ht
  have e : φ t - φ x = (φ t - φ x - (t - x) * m) + (t - x) * m := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left hm (abs_nonneg (t - x))
  linarith

namespace Th

open Bx

variable {k : Cst}

/-- The width, as a function of `X = x / w₀` and of `x`. -/
noncomputable def ω (T : Th k) (X : ℝ) : ℝ := Tent.ξ 1 T.sl T.sr (T.w₀ / 4) (T.w₀ * X) + T.z
noncomputable def ω₁ (T : Th k) (X : ℝ) : ℝ := Tent.ξ₁ 1 T.sl T.sr (T.w₀ / 4) (T.w₀ * X) * T.w₀
noncomputable def ω₂ (T : Th k) (X : ℝ) : ℝ :=
  Tent.ξ₂ 1 T.sl T.sr (T.w₀ / 4) (T.w₀ * X) * T.w₀ * T.w₀
noncomputable def ξ (T : Th k) (x : ℝ) : ℝ := T.ε * T.ω (x / T.w₀)
noncomputable def ξ₁ (T : Th k) (x : ℝ) : ℝ := T.ω₁ (x / T.w₀) / T.l

/-- The variables along and across the crease. -/
noncomputable def X (T : Th k) (q : ℝ²) : ℝ := q 0 / T.w₀
noncomputable def τ (T : Th k) (q : ℝ²) : ℝ := q 1 / T.ξ (q 0)

/-- The rounded crease, and its gradient. -/
noncomputable def H (T : Th k) : ℝ² → ℝ := Fold.H T.d T.ξ T.A
noncomputable def Z (T : Th k) : Fin 2 → ℝ² → ℝ := Fold.Z T.d T.ξ T.ξ₁ T.A T.Ψ
noncomputable def gH (T : Th k) (j : Fin 2) (q : ℝ²) : ℝ :=
  if j = 0 then T.d * (T.ξ₁ (q 0) * (T.A (T.τ q) - T.τ q * T.A₁ (T.τ q))) else T.d * T.A₁ (T.τ q)

/-- The increment of the scalar, and the pair with a mode. The function `R` is the first component
of the vector. -/
noncomputable def L (s : ℝ) (T : Th k) (q : ℝ²) : ℝ := s * T.σ * (T.w₀ * T.l) * (bf (T.X q) / 2)
noncomputable def mG (s : ℝ) (T : Th k) (q : ℝ²) : ℝ := T.H q + L s T q
noncomputable def mV (s : ℝ) (R : ℝ → ℝ) (T : Th k) (j : Fin 2) (q : ℝ²) : ℝ :=
  T.Z j q + 2 * L s T q * T.gH j q + if j = 0 then T.w₀ * T.l ^ 2 * R (T.X q) else 0

/-- The smallness condition. -/
def Sm (T : Th k) : Prop := small k * (T.ε / T.l ^ 3) ≤ 1 / 4

/-- The points of the strip. -/
def Rg (T : Th k) (q : ℝ²) : Prop := |T.X q| < 3 / 2 ∧ |T.τ q| ≤ 1

section

variable {T : Th k}

lemma small_ge (k : Cst) : 400 * k.Λ ≤ small k := by
  have hD : 1 ≤ k.D ^ 2 := one_le_pow₀ k.hD
  have hK : 1 ≤ k.K ^ 3 := one_le_pow₀ k.hK
  have h : 1 ≤ k.D ^ 2 * k.K ^ 3 := one_le_mul_of_one_le_of_one_le hD hK
  have hΛ : 0 ≤ k.Λ := by linarith [k.hΛ]
  calc _ = 20 * k.Λ * (20 * 1) := by ring
    _ ≤ 20 * k.Λ * (20 * (k.D ^ 2 * k.K ^ 3)) := by gcongr
    _ = _ := by rw [small]; ring

lemma Sm.ε (h : T.Sm) :
    k.Λ * (T.ε / T.l ^ 3) ≤ 1 / 1600 ∧ k.Λ * T.ε ≤ 1 / 1600 ∧ T.ε ≤ 1 / 1600 := by
  have hl := T.hl
  have hε := T.hε
  have h0 : 0 < T.ε / T.l ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_right (small_ge k) h0.le
  have h2 : T.ε ≤ T.ε / T.l ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_one₀ (n := 3) hl.le T.hl1]
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith [k.hΛ] : 0 ≤ k.Λ)
  have h4 := mul_le_mul_of_nonneg_right k.hΛ hε.le
  have h5 : small k * (T.ε / T.l ^ 3) ≤ 1 / 4 := h
  refine ⟨by linarith, by linarith, by linarith⟩

lemma Sm.w (h : T.Sm) : k.Λ * T.w₀ ≤ 1 / 1600 := by
  have h2 := h.ε.2.1
  have hΛ : 0 ≤ k.Λ * T.ε := by have := k.hΛ; have := T.hε; positivity
  calc _ = k.Λ * T.ε * T.l := by rw [w₀]; ring
    _ ≤ k.Λ * T.ε * 1 := by gcongr; exact T.hl1
    _ ≤ _ := by linarith

lemma dω (X : ℝ) : HasDerivAt T.ω (T.ω₁ X) X := by
  have h : HasDerivAt (fun X ↦ T.w₀ * X) T.w₀ X :=
    ((hasDerivAt_id' X).const_mul T.w₀).congr_deriv (mul_one _)
  exact ((Tent.ξ_deriv (T.w₀ * X)).comp X h).add_const T.z

lemma dω₁ (X : ℝ) : HasDerivAt T.ω₁ (T.ω₂ X) X := by
  have h : HasDerivAt (fun X ↦ T.w₀ * X) T.w₀ X :=
    ((hasDerivAt_id' X).const_mul T.w₀).congr_deriv (mul_one _)
  exact ((Tent.ξ₁_deriv (T.w₀ * X)).comp X h).mul_const T.w₀

lemma bω (h : T.Sm) {X : ℝ} (hX : |X| < 2) : |T.ω X - 1| ≤ 1 / 100 ∧ |T.ω₁ X| ≤ k.Λ * T.w₀ ∧
    |T.ω₂ X| ≤ 8 * (k.Λ * T.w₀) := by
  obtain ⟨h1, h2, h3⟩ := (T.tn (true, true) h).bω X hX
  exact ⟨h1.trans (by change 15 / 2 * (k.Λ * T.w₀) ≤ _; linarith [h.w]), h2, h3⟩

lemma ω_pos (h : T.Sm) {X : ℝ} (hX : |X| < 2) : 99 / 100 ≤ T.ω X ∧ T.ω X ≤ 101 / 100 := by
  have := abs_le.1 (bω h hX).1
  constructor <;> linarith

lemma ξ_pos (h : T.Sm) {q : ℝ²} (hX : |T.X q| < 2) : 0 < T.ξ (q 0) :=
  mul_pos T.hε (by
    have := (ω_pos h hX).1
    change 0 < T.ω (T.X q)
    linarith)

lemma dX (x : ℝ) : HasDerivAt (fun x ↦ x / T.w₀) (1 / T.w₀) x := (hasDerivAt_id' x).div_const T.w₀

lemma dξ (x : ℝ) : HasDerivAt T.ξ (T.ξ₁ x) x := by
  refine (((dω (x / T.w₀)).comp x (dX x)).const_mul T.ε).congr_deriv ?_
  have := T.hε.ne'
  have := T.hl.ne'
  rw [ξ₁, w₀]
  field_simp

lemma dξ₁ (x : ℝ) : HasDerivAt T.ξ₁ (T.ω₂ (x / T.w₀) / (T.w₀ * T.l)) x := by
  refine (((dω₁ (x / T.w₀)).comp x (dX x)).div_const T.l).congr_deriv ?_
  have := T.w₀_pos.ne'
  have := T.hl.ne'
  field_simp

/-! ### Functions of the profile -/

lemma A₁_big {t : ℝ} (h : 1 < |t|) : |T.A₁ t| = 1 ∧ T.A₂ t = 0 := by
  have key : ∀ t, 1 < t → T.A₁ t = 1 := fun t ht ↦ by
    have h1 : HasDerivAt T.A 1 t := (hasDerivAt_id' t).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [(T.P.out s (hs.le.trans (le_abs_self s))).1, abs_of_pos (by linarith)])
    exact (T.P.deriv t).unique h1
  refine ⟨?_, by rw [T.P.even₂, T.P.out₂ _ h]⟩
  rcases lt_abs.1 h with h1 | h1
  · rw [key t h1, abs_one]
  · have := T.odd₁ t
    rw [key _ h1] at this
    rw [show T.A₁ t = -1 by linarith, abs_neg, abs_one]

lemma A₁_le (t : ℝ) : |T.A₁ t| ≤ k.K := by
  rcases le_or_gt |t| 1 with h | h
  · exact (T.P.bound t h).2.1
  · rw [(A₁_big h).1]
    exact k.hK

/-- The exceptional points. -/
def Ex (k : Cst) : Set ℝ := {t | |t| ∈ ({0, 1 / 2 - k.h, 1 / 2, 1 / 2 + k.h, 1 - k.h, 1} : Set ℝ)}

lemma ex_finite (k : Cst) : (Ex k).Finite := by
  have h : ({0, 1 / 2 - k.h, 1 / 2, 1 / 2 + k.h, 1 - k.h, 1} : Set ℝ).Finite := by simp
  refine (h.union (h.image fun t ↦ -t)).subset fun t ht ↦ ?_
  rcases abs_choice t with e | e
  · exact .inl (by rw [← e]; exact ht)
  · exact .inr ⟨|t|, ht, by simp [e]⟩

lemma lip_A₁ (x y : ℝ) : |T.A₁ x - T.A₁ y| ≤ k.K * |x - y| :=
  lip_off_finite T.P.cont₁ (ex_finite k) (f' := T.A₂) (fun t ht ↦ ⟨T.P.deriv₁ t ht, by
    rcases le_or_gt |t| 1 with h | h
    · exact (T.P.bound t h).2.2.1
    · rw [(A₁_big h).2, abs_zero]
      linarith [k.hK]⟩) x y

/-! ### Sizes -/

/-- The family `F` has size `a`. -/
def Sc (a : Th k → ℝ) (F : Th k → ℝ² → ℝ) : Prop := (∀ T, 0 ≤ a T) ∧
    ∃ K, 0 ≤ K ∧ ∀ T, T.Sm → ∀ q, T.Rg q → |F T q| ≤ K * a T ∧ Lp (K * a T / T.ε) (F T) q

variable {a b : Th k → ℝ} {F G : Th k → ℝ² → ℝ}

lemma Sc.mono (h : Sc a F) (hb : ∀ T, T.Sm → a T ≤ b T) (h0 : ∀ T, 0 ≤ b T) : Sc b F := by
  obtain ⟨ha, K, hK, h⟩ := h
  refine ⟨h0, K, hK, fun T hT q hq ↦ ⟨(h T hT q hq).1.trans ?_, (h T hT q hq).2.mono ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (hb T hT) hK
  · have := T.hε
    gcongr
    exact hb T hT

lemma Sc.congr' (h : Sc a F) (e : ∀ T q, G T q = F T q) : Sc a G := by
  obtain rfl : G = F := funext fun T ↦ funext fun q ↦ e T q
  exact h

lemma Sc.add (hF : Sc a F) (hG : Sc a G) : Sc a fun T q ↦ F T q + G T q := by
  obtain ⟨ha, K, hK, h1⟩ := hF
  obtain ⟨-, K', hK', h2⟩ := hG
  refine ⟨ha, K + K', by positivity, fun T hT q hq ↦ ?_⟩
  obtain ⟨a1, a2⟩ := h1 T hT q hq
  obtain ⟨b1, b2⟩ := h2 T hT q hq
  refine ⟨(abs_add_le _ _).trans (by linarith), (a2.add b2).mono (le_of_eq (by ring))⟩

lemma Sc.mul (hF : Sc a F) (hG : Sc b G) : Sc (fun T ↦ a T * b T) fun T q ↦ F T q * G T q := by
  obtain ⟨ha, K, hK, h1⟩ := hF
  obtain ⟨hb, K', hK', h2⟩ := hG
  refine ⟨fun T ↦ mul_nonneg (ha T) (hb T), 3 * (K * K'), by positivity, fun T hT q hq ↦ ?_⟩
  obtain ⟨a1, a2⟩ := h1 T hT q hq
  obtain ⟨b1, b2⟩ := h2 T hT q hq
  have hε := T.hε
  have ha := ha T
  have hb := hb T
  have hp : 0 ≤ K * a T * (K' * b T) := by positivity
  refine ⟨?_, ?_⟩
  · rw [abs_mul]
    refine (mul_le_mul a1 b1 (abs_nonneg _) (by positivity)).trans ?_
    linarith
  · filter_upwards [a2, b2, Metric.ball_mem_nhds q hε] with z h1 h2 h3
    rw [Real.norm_eq_abs] at h1 h2 ⊢
    rw [Metric.mem_ball, dist_eq_norm] at h3
    have hn := norm_nonneg (z - q)
    have e : F T z * G T z - F T q * G T q = (F T z - F T q) * G T q + F T q * (G T z - G T q) +
        (F T z - F T q) * (G T z - G T q) := by ring
    have c1 : |(F T z - F T q) * G T q| ≤ K * a T / T.ε * ‖z - q‖ * (K' * b T) := by
      rw [abs_mul]
      exact mul_le_mul h1 b1 (abs_nonneg _) (by positivity)
    have c2 : |F T q * (G T z - G T q)| ≤ K * a T * (K' * b T / T.ε * ‖z - q‖) := by
      rw [abs_mul]
      exact mul_le_mul a1 h2 (abs_nonneg _) (by positivity)
    have h1' : |F T z - F T q| ≤ K * a T := h1.trans (by
      calc _ ≤ K * a T / T.ε * T.ε := by gcongr
        _ = _ := by field_simp)
    have c3 : |(F T z - F T q) * (G T z - G T q)| ≤ K * a T * (K' * b T / T.ε * ‖z - q‖) := by
      rw [abs_mul]
      exact mul_le_mul h1' h2 (abs_nonneg _) (by positivity)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add c1 c2) c3).trans (le_of_eq ?_)
    ring

/-- Constants. -/
lemma Sc.par {c : Th k → ℝ} (h0 : ∀ T, 0 ≤ a T) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ T, T.Sm → |c T| ≤ K * a T) : Sc a fun T _ ↦ c T := ⟨h0, K,
    hK, fun T hT q _ ↦ ⟨h T hT, (lp_const (c T)).mono (by have := T.hε; have := h0 T; positivity)⟩⟩

lemma Sc.const (c : ℝ) : Sc (fun _ : Th k ↦ 1) fun _ _ ↦ c :=
  Sc.par (fun _ ↦ zero_le_one) (abs_nonneg c) fun _ _ ↦ (mul_one _).ge

lemma Sc.smul (c : ℝ) (h : Sc a F) : Sc a fun T q ↦ c * F T q :=
  ((Sc.const c).mul h).mono (fun _ _ ↦ (one_mul _).le) h.1

lemma Sc.sub (hF : Sc a F) (hG : Sc a G) : Sc a fun T q ↦ F T q - G T q := by
  simpa [sub_eq_add_neg] using hF.add (hG.smul (-1))

lemma lp_X (T : Th k) (q : ℝ²) : Lp (1 / T.w₀) T.X q := .of_forall fun z ↦ by
  have hw := T.w₀_pos
  rw [Real.norm_eq_abs, X, X, ← sub_div, abs_div, abs_of_pos hw]
  have : |z 0 - q 0| ≤ ‖z - q‖ := abs_coord_le (z - q) 0
  rw [div_mul_eq_mul_div, one_mul]
  gcongr

/-- Functions of `X`. -/
lemma sc_lip {φ : Th k → ℝ → ℝ} (h0 : ∀ T, 0 ≤ a T) {K : ℝ} (hK : 0 ≤ K) (h : ∀ T, T.Sm →
    ∀ x, |x| < 2 → |φ T x| ≤ K * a T ∧ ∀ᶠ t in 𝓝 x, |φ T t - φ T x| ≤ K * a T * T.l * |t - x|) :
    Sc a fun T q ↦ φ T (T.X q) := by
  refine ⟨h0, K, hK, fun T hT q hq ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h T hT (T.X q) (by linarith [hq.1])
  have := T.hl
  have := T.hε
  have := h0 T
  refine ⟨h1, ((lp_X T q).comp_lip (by positivity) h2).mono (le_of_eq ?_)⟩
  rw [w₀]
  field_simp

lemma sc_X {φ φ' : Th k → ℝ → ℝ} (h0 : ∀ T, 0 < a T) {K : ℝ} (hK : 0 ≤ K) (h : ∀ T, T.Sm →
    ∀ x, |x| < 2 → |φ T x| ≤ K * a T ∧ HasDerivAt (φ T) (φ' T x) x ∧ |φ' T x| ≤ K * a T * T.l) :
    Sc a fun T q ↦ φ T (T.X q) :=
  sc_lip (fun T ↦ (h0 T).le) (K := K + 1) (by positivity) fun T hT x hx ↦ by
    obtain ⟨h1, h2, h3⟩ := h T hT x hx
    have hl := T.hl
    have := h0 T
    refine ⟨h1.trans (by nlinarith),
      (ev_deriv h2 h3 (by positivity : 0 < a T * T.l)).mono fun t ht ↦ ht.trans (le_of_eq ?_)⟩
    ring

lemma one_div_l (T : Th k) : 1 ≤ 1 / T.l ∧ T.l * (1 / T.l) = 1 :=
  ⟨by rw [le_div_iff₀ T.hl]; linarith [T.hl1], mul_one_div_cancel T.hl.ne'⟩

lemma sc_ω : Sc (fun _ : Th k ↦ 1) fun T q ↦ T.ω (T.X q) := by
  refine sc_X (φ := ω) (φ' := ω₁) (fun _ ↦ one_pos) (K := 2)
      (by norm_num) fun T hT x hx ↦ ⟨?_, dω x, ?_⟩
  · have := ω_pos hT hx
    rw [abs_of_pos (by linarith)]
    linarith
  · refine (bω hT hx).2.1.trans ?_
    calc _ = k.Λ * T.ε * T.l := by rw [w₀]; ring
      _ ≤ 2 * 1 * T.l := by
        have := T.hl
        exact mul_le_mul_of_nonneg_right (by linarith [hT.ε.2.1]) this.le

lemma sc_ω₁ : Sc (fun T : Th k ↦ T.ε) fun T q ↦ T.ω₁ (T.X q) := by
  have hΛ := k.hΛ
  refine sc_X (φ := ω₁) (φ' := ω₂) (fun T ↦ T.hε) (K := 8 * k.Λ)
      (by positivity) fun T hT x hx ↦ ⟨?_, dω₁ x, ?_⟩
  · refine (bω hT hx).2.1.trans ?_
    have hε := T.hε
    calc _ = k.Λ * T.ε * T.l := by rw [w₀]; ring
      _ ≤ k.Λ * T.ε * 1 := by gcongr; exact T.hl1
      _ ≤ _ := by nlinarith [mul_pos (by linarith : 0 < k.Λ) hε]
  · refine (bω hT hx).2.2.trans (le_of_eq ?_)
    rw [w₀]
    ring

lemma bb_abs {x : ℝ} : |bb x| ≤ 1 / 2 := by
  rcases bump_cases x with ⟨-, -, e, -⟩ | ⟨⟨h, h'⟩, -, e, -⟩ | ⟨⟨h, h'⟩, -, e, -⟩
    | ⟨⟨h, h'⟩, -, e, -⟩ | ⟨-, -, e, -⟩ <;> rw [e, abs_le] <;> constructor <;> linarith

/-- Fixed functions of `X` with bounded derivative. -/
lemma sc_fun {φ φ' : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, |x| < 2 → |φ x| ≤ K ∧ HasDerivAt φ (φ' x) x ∧ |φ' x| ≤ K) :
    Sc (fun T : Th k ↦ 1 / T.l) fun T q ↦ φ (T.X q) :=
  sc_X (φ := fun _ ↦ φ) (φ' := fun _ ↦ φ') (fun T ↦ one_div_pos.2 T.hl) hK fun T _ x hx ↦ by
    obtain ⟨h1, h2, h3⟩ := h x hx
    obtain ⟨l1, l2⟩ := T.one_div_l
    refine ⟨h1.trans (by nlinarith), h2, h3.trans (le_of_eq ?_)⟩
    linear_combination (-K) * l2

lemma sc_bf : Sc (fun T : Th k ↦ 1 / T.l) fun T q ↦ bf (T.X q) :=
  sc_fun (φ := bf) (φ' := bb) zero_le_one fun x _ ↦ ⟨by
    rw [abs_of_nonneg (bf_nonneg x)]
    linarith [bf_le x], bf_deriv x, bb_abs.trans (by norm_num)⟩

lemma pp_lip (x y : ℝ) : |pp x - pp y| ≤ |x - y| := abs_max_sub_max_le_abs x y 0

lemma sc_bb : Sc (fun T : Th k ↦ 1 / T.l) fun T q ↦ bb (T.X q) :=
  sc_lip (φ := fun _ ↦ bb) (fun T ↦ (one_div_pos.2 T.hl).le) (K := 6) (by norm_num) fun T _ x _ ↦ by
    obtain ⟨l1, l2⟩ := T.one_div_l
    refine ⟨bb_abs.trans (by linarith), .of_forall fun t ↦ ?_⟩
    have p := fun c ↦ (pp_lip (t + c) (x + c)).trans_eq (by rw [add_sub_add_right_eq_sub])
    have p' := fun c ↦ (pp_lip (t - c) (x - c)).trans_eq (by rw [sub_sub_sub_cancel_right])
    have p1 := abs_le.1 (p 1)
    have p2 := abs_le.1 (p (1 / 2))
    have p3 := abs_le.1 (p' 1)
    have p4 := abs_le.1 (p' (1 / 2))
    rw [show 6 * (1 / T.l) * T.l = 6 by linear_combination 6 * l2, bb, bb, abs_le]
    constructor <;> linarith

lemma lp_τ (hT : T.Sm) {q : ℝ²} (hq : T.Rg q) : Lp (4 / T.ε) T.τ q := by
  have hX : |T.X q| < 2 := by linarith [hq.1]
  have hξ := ξ_pos hT hX
  have hε := T.hε
  obtain ⟨o1, o2⟩ := ω_pos hT hX
  have h2 := (bω hT hX).2.1
  have x1 : T.ε / 2 ≤ T.ξ (q 0) := by
    change _ ≤ T.ε * T.ω (T.X q)
    nlinarith
  have x2 : |T.ξ₁ (q 0)| ≤ 1 / 2 := by
    change |T.ω₁ (T.X q) / T.l| ≤ _
    rw [abs_div, abs_of_pos T.hl, div_le_iff₀ T.hl]
    refine h2.trans ?_
    calc _ = k.Λ * T.ε * T.l := by rw [w₀]; ring
      _ ≤ 1 / 2 * T.l := by have := T.hl; gcongr; linarith [hT.ε.2.1]
  have h3 := Fold.hasFDerivAt_τ (ξ₁ := T.ξ₁) hξ.ne' (dξ (q 0))
  have h4 : ‖(1 / T.ξ (q 0)) • co 1 - (Fold.τ T.ξ q * T.ξ₁ (q 0) / T.ξ (q 0)) • co 0‖ ≤
      3 / T.ε := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have i1 : 1 / T.ξ (q 0) ≤ 2 / T.ε := by
      rw [div_le_div_iff₀ hξ hε]
      linarith
    have e1 : |1 / T.ξ (q 0)| * ‖co 1‖ ≤ 2 / T.ε * 1 := by
      rw [abs_of_pos (by positivity)]
      exact mul_le_mul i1 (norm_co_le 1) (norm_nonneg _) (by positivity)
    have e2 : |Fold.τ T.ξ q * T.ξ₁ (q 0) / T.ξ (q 0)| * ‖co 0‖ ≤ 1 * (1 / 2) * (2 / T.ε) * 1 := by
      refine mul_le_mul ?_ (norm_co_le 0) (norm_nonneg _) (by positivity)
      rw [div_eq_mul_one_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / T.ξ (q 0))]
      exact mul_le_mul (mul_le_mul hq.2 x2 (abs_nonneg _) zero_le_one) i1 (by positivity)
        (by positivity)
    refine (add_le_add e1 e2).trans (le_of_eq ?_)
    ring
  exact (lp_of_hasFDerivAt h3 (δ := 1 / T.ε) (by positivity) h4).mono (le_of_eq (by ring))

/-- Functions of `τ`. -/
lemma sc_τ' {φ : Th k → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ T : Th k, ∀ t, |t| ≤ 1 → |φ T t| ≤ K ∧ ∀ᶠ s in 𝓝 t, |φ T s - φ T t| ≤ K * |s - t|) :
    Sc (fun _ : Th k ↦ 1) fun T q ↦ φ T (T.τ q) := by
  refine ⟨fun _ ↦ zero_le_one, 4 * K, by positivity, fun T hT q hq ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h T _ hq.2
  refine ⟨h1.trans (by linarith), ((lp_τ hT hq).comp_lip hK h2).mono (le_of_eq ?_)⟩
  ring

lemma sc_τ : Sc (fun _ : Th k ↦ 1) τ :=
  sc_τ' (φ := fun _ t ↦ t) zero_le_one fun _ t ht ↦ ⟨ht, .of_forall fun s ↦ by rw [one_mul]⟩

lemma sc_A : Sc (fun _ : Th k ↦ 1) fun T q ↦ T.A (T.τ q) :=
  sc_τ' (φ := A) (K := k.K + 1) (by linarith [k.hK]) fun T t ht ↦
    ⟨(T.P.bound t ht).1.trans (by linarith), ev_deriv (T.P.deriv t) (A₁_le t) one_pos⟩

lemma sc_A₁ : Sc (fun _ : Th k ↦ 1) fun T q ↦ T.A₁ (T.τ q) := sc_τ' (φ := A₁) (K := k.K)
    (by linarith [k.hK]) fun T t _ ↦ ⟨A₁_le t, .of_forall fun s ↦ lip_A₁ s t⟩

lemma sc_Ψ : Sc (fun _ : Th k ↦ 1) fun T q ↦ T.Ψ (T.τ q) :=
  sc_τ' (φ := Ψ) (K := k.K ^ 2 + k.K + 2) (by have := k.hK; positivity) fun T t ht ↦ by
    have hK := k.hK
    refine ⟨(T.P.bound t ht).2.2.2.trans (by nlinarith), (ev_deriv (T.P.derivΨ t) (C := k.K ^ 2 + 1)
        ?_ one_pos).mono fun s hs ↦ hs.trans (by gcongr; linarith)⟩
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_pow]
    have := A₁_le (T := T) t
    gcongr

/-! ### The pair -/

lemma εl (T : Th k) (hT : T.Sm) : T.ε ≤ T.l ∧ T.ε * (1 / T.l) ≤ 1 := by
  have hl := T.hl
  have h1 := hT.ε.1
  have h0 : 0 < T.ε / T.l ^ 3 := by have := T.hε; positivity
  have h2 : T.ε / T.l ^ 3 ≤ 1 := by nlinarith [k.hΛ]
  rw [div_le_one (by positivity)] at h2
  have h3 : T.ε ≤ T.l :=
    h2.trans (by simpa using pow_le_pow_of_le_one hl.le T.hl1 (by norm_num : 1 ≤ 3))
  exact ⟨h3, by rw [mul_one_div, div_le_one hl]; exact h3⟩

lemma sc_ε : Sc (fun T : Th k ↦ T.ε) fun T _ ↦ T.ε :=
  Sc.par (fun T ↦ T.hε.le) zero_le_one fun T _ ↦ by rw [abs_of_pos T.hε, one_mul]

lemma sc_d : Sc (fun _ : Th k ↦ 1) fun T _ ↦ T.d := Sc.par (fun _ ↦ zero_le_one)
    (by linarith [k.hD]) fun T _ ↦ by rw [abs_of_pos T.d_pos, mul_one]; exact T.hd1

lemma sc_σ : Sc (fun _ : Th k ↦ 1) fun T _ ↦ T.σ :=
  Sc.par (fun _ ↦ zero_le_one) zero_le_one fun T _ ↦ by rcases T.hσ with h | h <;> simp [h]

lemma sc_ξ : Sc (fun T : Th k ↦ T.ε) fun T q ↦ T.ξ (q 0) :=
  (sc_ε.mul sc_ω).mono (fun _ _ ↦ (mul_one _).le) fun T ↦ T.hε.le

lemma sc_ξ₁ : Sc (fun T : Th k ↦ T.ε * (1 / T.l)) fun T q ↦ T.ξ₁ (q 0) := by
  have h : Sc (fun T : Th k ↦ 1 / T.l) fun T _ ↦ 1 / T.l := Sc.par (fun T ↦ (one_div_pos.2 T.hl).le)
      zero_le_one fun T _ ↦ by rw [abs_of_pos (one_div_pos.2 T.hl), one_mul]
  convert sc_ω₁.mul h using 3 with T q
  rw [mul_one_div]
  rfl

lemma sc_H : Sc (fun T : Th k ↦ T.ε) H :=
  (sc_d.mul (sc_ξ.mul sc_A)).mono (fun T _ ↦ by simp) fun T ↦ T.hε.le

lemma sc_E : Sc (fun _ : Th k ↦ 1) fun T q ↦ T.A (T.τ q) - T.τ q * T.A₁ (T.τ q) :=
  sc_A.sub ((sc_τ.mul sc_A₁).mono (fun _ _ ↦ by simp) fun _ ↦ zero_le_one)

lemma sc_gH₀ : Sc (fun T : Th k ↦ T.ε * (1 / T.l)) fun T ↦ T.gH 0 :=
  (sc_d.mul (sc_ξ₁.mul sc_E)).mono (fun T _ ↦ by simp) sc_ξ₁.1

lemma sc_gH₁ : Sc (fun _ : Th k ↦ 1) fun T ↦ T.gH 1 :=
  (sc_d.mul sc_A₁).mono (fun T _ ↦ by simp) fun _ ↦ zero_le_one

lemma sc_Z (j : Fin 2) : Sc (fun T : Th k ↦ T.ε) fun T ↦ T.Z j := by
  have hd := sc_d.mul (sc_d (k := k))
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have hD : Sc (fun _ : Th k ↦ 1) fun T q ↦ T.A (T.τ q) * T.A (T.τ q) - T.τ q * T.τ q -
        T.τ q * T.Ψ (T.τ q) := (((sc_A.mul sc_A).sub (sc_τ.mul sc_τ)).sub (sc_τ.mul sc_Ψ)).mono
        (fun _ _ ↦ by simp) fun _ ↦ zero_le_one
    have := (hd.mul ((sc_ξ.mul sc_ξ₁).mul hD)).mono (b := fun T ↦ T.ε) (fun T hT ↦ by
      have := (T.εl hT).2
      have := T.hε
      calc _ = T.ε * (T.ε * (1 / T.l)) := by ring
        _ ≤ T.ε * 1 := by gcongr
        _ = _ := mul_one _) fun T ↦ T.hε.le
    convert this using 3 with T q
    change T.d ^ 2 *
      (T.ξ (q 0) * T.ξ₁ (q 0) * (T.A (T.τ q) ^ 2 - T.τ q ^ 2 - T.τ q * T.Ψ (T.τ q))) = _
    ring
  · obtain ⟨-, K, hK, h⟩ := (hd.mul (sc_ξ.mul (sc_τ.add sc_Ψ))).mono (b := fun T ↦ T.ε)
        (fun T hT ↦ by simp) fun T ↦ T.hε.le
    refine ⟨fun T ↦ T.hε.le, K, hK, fun T hT q hq ↦ ?_⟩
    obtain ⟨h1, h2⟩ := h T hT q hq
    have e : ∀ z : ℝ², T.ξ (z 0) ≠ 0 → T.Z 1 z = T.d * T.d * (T.ξ (z 0) * (T.τ z + T.Ψ (T.τ z))) :=
      fun z hz ↦ by
      change T.d ^ 2 * (z 1 + T.ξ (z 0) * T.Ψ (T.τ z)) = _
      rw [τ]
      field_simp
    have h0 := (ξ_pos hT (by linarith [hq.1] : |T.X q| < 2)).ne'
    refine ⟨by change |T.Z 1 q| ≤ _; rw [e q h0]; exact h1, h2.congr ?_⟩
    have hc : ContinuousAt (fun z : ℝ² ↦ T.ξ (z 0)) q :=
      ((dξ (q 0)).continuousAt).comp (f := fun z : ℝ² ↦ z 0) (co 0).continuous.continuousAt
    filter_upwards [hc.eventually_ne h0] with z hz using e z hz

lemma sc_L (s : ℝ) : Sc (fun T : Th k ↦ T.ε * T.l) (L s) := by
  have hw : Sc (fun T : Th k ↦ T.ε * T.l * T.l) fun T _ ↦ T.w₀ * T.l :=
    Sc.par (fun T ↦ by have := T.hε; have := T.hl; positivity) zero_le_one fun T _ ↦ by
      have := T.hε
      have := T.hl
      rw [w₀, abs_of_pos (by positivity), one_mul]
  have :=
    (((sc_σ.smul s).mul hw).mul (sc_bf.smul (1 / 2))).mono (b := fun T ↦ T.ε * T.l) (fun T _ ↦ by
    have := T.one_div_l.2
    exact le_of_eq (by linear_combination T.ε * T.l * this)) fun T ↦ (mul_pos T.hε T.hl).le
  convert this using 3 with T q
  rw [L]
  ring

/-- The components of the pair are Lipschitz, uniformly. -/
lemma sc_mode (s : ℝ) {R R' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ x, |x| < 2 → |R x| ≤ C ∧ HasDerivAt R (R' x) x ∧ |R' x| ≤ C) :
    Sc (fun T : Th k ↦ T.ε) (mG s) ∧ ∀ j, Sc (fun T : Th k ↦ T.ε) fun T ↦ mV s R T j := by
  have l1 : ∀ T : Th k, T.Sm → T.ε * T.l ≤ T.ε := fun T _ ↦ by nlinarith [T.hε, T.hl1]
  have l0 : ∀ T : Th k, 0 ≤ T.ε := fun T ↦ T.hε.le
  refine ⟨sc_H.add ((sc_L s).mono l1 l0), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · have hw : Sc (fun T : Th k ↦ T.ε * T.l) fun T _ ↦ T.w₀ * T.l ^ 2 :=
      Sc.par (fun T ↦ (mul_pos T.hε T.hl).le) zero_le_one fun T _ ↦ by
        have := T.hε
        have := T.hl
        rw [w₀, abs_of_pos (by positivity), one_mul]
        have : T.l ^ 2 ≤ 1 := pow_le_one₀ T.hl.le T.hl1
        calc _ ≤ T.ε * T.l * 1 := by gcongr
          _ = _ := mul_one _
    have h1 := (hw.mul (sc_fun hC hR)).mono (b := fun T ↦ T.ε) (fun T _ ↦ by
      have := T.one_div_l.2
      exact le_of_eq (by linear_combination T.ε * this)) l0
    have h2 := (((sc_L s).smul 2).mul sc_gH₀).mono (b := fun T ↦ T.ε) (fun T hT ↦ by
      have h1 := T.hε
      have h2 := T.one_div_l.2
      have h3 := hT.ε.2.2
      calc _ = T.ε * T.ε := by linear_combination T.ε * T.ε * h2
        _ ≤ T.ε * 1 := by gcongr; linarith
        _ = _ := mul_one _) l0
    exact ((sc_Z 0).add h2).add h1
  · have h2 := (((sc_L s).smul 2).mul sc_gH₁).mono (b := fun T ↦ T.ε)
        (fun T hT ↦ by rw [mul_one]; exact l1 T hT) l0
    refine (((sc_Z 1).add h2).add
        ((Sc.const 0).mul sc_ε |>.mono (b := fun T ↦ T.ε) (fun T _ ↦ (one_mul _).le) l0)).congr' ?_
    intro T q
    simp [mV]

/-- **Lipschitz bounds for the pair with a mode.** -/
theorem mode_lip (s : ℝ) {R R' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ x, |x| < 2 → |R x| ≤ C ∧ HasDerivAt R (R' x) x ∧ |R' x| ≤ C) : ∃ K : ℝ,
    0 ≤ K ∧ ∀ T : Th k, T.Sm → ∀ q, T.Rg q → Lp K (mG s T) q ∧ ∀ j, Lp K (mV s R T j) q := by
  obtain ⟨⟨-, K₁, hK₁, h1⟩, h⟩ := sc_mode (k := k) s hC hR
  obtain ⟨-, K₂, hK₂, h2⟩ := h 0
  obtain ⟨-, K₃, hK₃, h3⟩ := h 1
  refine ⟨K₁ + K₂ + K₃, by positivity, fun T hT q hq ↦ ?_⟩
  have e : ∀ K, K * T.ε / T.ε = K := fun K ↦ mul_div_cancel_right₀ K T.hε.ne'
  have g1 := (h1 T hT q hq).2
  have g2 := (h2 T hT q hq).2
  have g3 := (h3 T hT q hq).2
  rw [e] at g1 g2 g3
  exact ⟨g1.mono (by linarith), Fin.forall_fin_two.2 ⟨g2.mono (by linarith), g3.mono (by linarith)⟩⟩

/-! ### The gradient -/

lemma hasFDerivAt_L (s : ℝ) (q : ℝ²) :
    HasFDerivAt (L s T) ((s * T.σ * T.l * (bb (T.X q) / 2)) • co 0) q := by
  have hX : HasFDerivAt T.X ((1 / T.w₀) • co 0) q :=
    HasDerivAt.comp_hasFDerivAt (f := fun z : ℝ² ↦ z 0) q (dX (T := T) (q 0)) (hasFDerivAt_co 0 q)
  refine ((((bf_deriv _).comp_hasFDerivAt q hX).mul_const (1 / 2)).const_mul
    (s * T.σ * (T.w₀ * T.l))).congr_fderiv ?_ |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · have := T.w₀_pos.ne'
    ext v
    simp
    field_simp
  · change _ * (bf (T.X y) / 2) = _ * (bf (T.X y) * (1 / 2))
    ring

lemma hasFDerivAt_H {q : ℝ²} (h : T.ξ (q 0) ≠ 0) :
    HasFDerivAt T.H (T.gH 0 q • co 0 + T.gH 1 q • co 1) q :=
  Fold.hasFDerivAt_H h (dξ (q 0)) (T.P.deriv _)

lemma hasFDerivAt_mG (s : ℝ) {q : ℝ²} (h : T.ξ (q 0) ≠ 0) : HasFDerivAt (mG s T)
    ((T.gH 0 q + s * T.σ * T.l * (bb (T.X q) / 2)) • co 0 + T.gH 1 q • co 1) q :=
  ((hasFDerivAt_H h).add (hasFDerivAt_L s q)).congr_fderiv (by module)

lemma ev_ξ (hT : T.Sm) {q : ℝ²} (hX : |T.X q| < 2) : ∀ᶠ z in 𝓝 q, T.ξ (z 0) ≠ 0 := by
  have hc : ContinuousAt (fun z : ℝ² ↦ T.ξ (z 0)) q :=
    ((dξ (q 0)).continuousAt).comp (f := fun z : ℝ² ↦ z 0) (co 0).continuous.continuousAt
  exact hc.eventually_ne (ξ_pos hT hX).ne'

/-- **The second derivatives of the scalar are of order `1 / ε`.** -/
theorem mode_jet (s : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ T : Th k, T.Sm → ∀ q, T.Rg q →
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (mG s T) z) ∧ Lp (K / T.ε) (fderiv ℝ (mG s T)) q := by
  have hl : Sc (fun T : Th k ↦ T.l) fun T _ ↦ T.l :=
    Sc.par (fun T ↦ T.hl.le) zero_le_one fun T _ ↦ by rw [abs_of_pos T.hl, one_mul]
  have hb : Sc (fun _ : Th k ↦ 1) fun T q ↦ s * T.σ * T.l * (bb (T.X q) / 2) := by
    convert (((sc_σ.smul s).mul hl).mul (sc_bb.smul (1 / 2))).mono (b := fun _ ↦ 1) (fun T _ ↦ by
      rw [one_mul, T.one_div_l.2]) (fun _ ↦ zero_le_one) using 3 with T q
    ring
  obtain ⟨-, K₀, hK₀, h0⟩ :=
    (sc_gH₀.mono (b := fun _ ↦ 1) (fun T hT ↦ (T.εl hT).2) fun _ ↦ zero_le_one).add hb
  obtain ⟨-, K₁, hK₁, h1⟩ := sc_gH₁ (k := k)
  refine ⟨K₀ + K₁, by positivity, fun T hT q hq ↦ ?_⟩
  have hev := ev_ξ hT (by linarith [hq.1] : |T.X q| < 2)
  refine ⟨hev.mono fun z hz ↦ (hasFDerivAt_mG s hz).differentiableAt, ?_⟩
  have g0 := (h0 T hT q hq).2
  have g1 := (h1 T hT q hq).2
  filter_upwards [g0, g1, hev] with z z0 z1 z2
  rw [(hasFDerivAt_mG s z2).fderiv, (hasFDerivAt_mG s hev.self_of_nhds).fderiv]
  rw [Real.norm_eq_abs, mul_one] at z0 z1
  have e : ∀ a b a' b' : ℝ, (a • co 0 + b • co 1 - (a' • co 0 + b' • co 1) : ℝ² →L[ℝ] ℝ) =
      (a - a') • co 0 + (b - b') • co 1 := fun a b a' b' ↦ by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have i0 := mul_le_mul z0 (norm_co_le 0) (norm_nonneg _) ((abs_nonneg _).trans z0)
  have i1 := mul_le_mul z1 (norm_co_le 1) (norm_nonneg _) ((abs_nonneg _).trans z1)
  refine (add_le_add i0 i1).trans (le_of_eq ?_)
  ring

end

end Th

end Confinement
