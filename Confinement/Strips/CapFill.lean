/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapBox

/-!
# The filled boxes in the tooth

[CM], Section 6.1. In each of the four boxes there is a pair with uniform bounds, which takes the
values of the crease on the seams, the ones of the exterior cylinder at the ends, and is equal to
the mode close to the free sides (`Th.pieces`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The sign. -/
noncomputable def ss (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

namespace Th

open Bx

variable {k : Cst}

/-- The exterior cylinder. -/
noncomputable def cG (T : Th k) (q : ℝ²) : ℝ := T.d * |q 1| + T.σ * (T.w₀ * T.l) * bf (T.X q)
noncomputable def cV (T : Th k) (j : Fin 2) (q : ℝ²) : ℝ := if j = 0 then T.w₀ * T.l ^ 2 *
    bR (T.X q) else T.d ^ 2 * q 1 + 2 * T.d * (T.σ * (T.w₀ * T.l) * bf (T.X q)) * ss (q 1)

/-- The affine interpolation of the width, and the coordinate `(ξ̄ - |y|) / w₀`. -/
noncomputable def ωb (T : Th k) (X : ℝ) : ℝ :=
  1 + T.z - (T.sl + T.sr) * T.w₀ / 2 + (T.sl - T.sr) * T.w₀ / 2 * X

/-- The pair in a box. -/
structure Piece (c C A K r : ℝ) (T : Th k) (i : Ix) (G : ℝ² → ℝ) (V : Fin 2 → ℝ² → ℝ) : Prop where
  lipG : ∀ q q', |G q - G q'| ≤ K * ‖q - q'‖
  lipV : ∀ j q q', |V j q - V j q'| ≤ K * ‖q - q'‖
  seam : ∀ q, |T.X q| = 1 → h0 i.1 ≤ (T.fr i).η q → (T.fr i).η q ≤ 3 →
    G q = mG 0 T q ∧ ∀ j, V j q = mV 0 bR T j q
  bot : i.1 = true → ∀ q, |T.X q| ≤ 1 → (T.fr i).η q = 0 → G q = T.cG q ∧ ∀ j, V j q = T.cV j q
  free : ∀ q, ∀ s : ℝ, (s = 1 ∨ s = -1) → (i.1 = true → s = 1) → |T.X q| < 1 → 3 - r <
    s * (T.fr i).η q → s * (T.fr i).η q ≤ 3 → G q = mG s T q ∧ ∀ j, V j q = mV s Box.Rm T j q
  side : i.1 = true → ∀ q, (T.fr i).loc q ∈ Rect.Ω (h0 i.1) → |T.X q| ≤ 3 / 8 → 0 ≤ tc i * q 1 →
    |G q - T.cG q| ≤ A * (T.w₀ * T.l) * (T.fr i).η q ^ 2
  /-- second-order agreement with the crease at the seams, and with the cylinder at the end, except
  in the corners -/
  touchS : ∀ q, |T.X q| = 1 → h0 i.1 < (T.fr i).η q → (T.fr i).η q < 3 → (T.fr i).η q ≠ 0 →
    ∀ᶠ z in 𝓝 q, (T.fr i).loc z ∈ Rect.Ω (h0 i.1) → |G z - T.H z| ≤ A / T.ε * ‖z - q‖ ^ 2
  touchE : i.1 = true → ∀ q, |T.X q| < 1 → |T.X q| ≠ 1 / 2 → (T.fr i).η q = 0 →
    ∀ᶠ z in 𝓝 q, (T.fr i).loc z ∈ Rect.Ω (h0 i.1) → |G z - T.cG z| ≤ A / T.ε * ‖z - q‖ ^ 2
  jet : ∀ q, (T.fr i).loc q ∈ Rect.Ω (h0 i.1) →
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ G z) ∧ Lp (A / T.ε) (fderiv ℝ G) q
  defect : ∀ᵐ q, (T.fr i).loc q ∈ Rect.Ω (h0 i.1) →
    ∀ d : ℝ², c * T.l ^ 2 * Bx.hh i.1 ((T.fr i).loc q) ^ 2 * ‖d‖ ^ 2 ≤ qs G V q d ∧
    qs G V q d ≤ C * T.l ^ 2 * Bx.hh i.1 ((T.fr i).loc q) ^ 2 * ‖d‖ ^ 2

lemma Piece.mono {c C A K r c' C' A' K' r' : ℝ} {T : Th k} {i : Ix} {G : ℝ² → ℝ}
    {V : Fin 2 → ℝ² → ℝ} (h : Piece c C A K r T i G V) (hc : c' ≤ c) (hC : C ≤ C') (hA : A ≤ A')
    (hK : K ≤ K') (hr : r' ≤ r) : Piece c' C' A' K' r' T i G V where
  lipG q q' := (h.lipG q q').trans (by gcongr)
  lipV j q q' := (h.lipV j q q').trans (by gcongr)
  seam := h.seam
  bot := h.bot
  free q s h1 h2 h3 h4 h5 := h.free q s h1 h2 h3 (by linarith) h5
  side h1 q h2 h3 h4 := (h.side h1 q h2 h3 h4).trans (by have := T.w₀_pos; have := T.hl; gcongr)
  touchS q h1 h2 h3 h4 :=
    (h.touchS q h1 h2 h3 h4).mono fun z hz hzΩ ↦ (hz hzΩ).trans (by have := T.hε; gcongr)
  touchE hi q h1 h2 h3 :=
    (h.touchE hi q h1 h2 h3).mono fun z hz hzΩ ↦ (hz hzΩ).trans (by have := T.hε; gcongr)
  jet q hq := ⟨(h.jet q hq).1, (h.jet q hq).2.mono (by have := T.hε; gcongr)⟩
  defect :=
    h.defect.mono fun q h hq d ↦ ⟨le_trans (by gcongr) (h hq d).1, (h hq d).2.trans (by gcongr)⟩

variable {T : Th k} {i : Ix}

lemma lift_congr {g g' : ℝ² → ℝ} {v v' : Fin 2 → ℝ² → ℝ}
    {q : ℝ²} (h : g ((T.fr i).loc q) = g' ((T.fr i).loc q))
    (hv : ∀ j, v j ((T.fr i).loc q) = v' j ((T.fr i).loc q)) :
    (T.fr i).lG g q = (T.fr i).lG g' q ∧ ∀ j, (T.fr i).lV g v j q = (T.fr i).lV g' v' j q := by
  have h1 : (T.fr i).lG g q = (T.fr i).lG g' q := by rw [Fr.lG, Fr.lG, h]
  refine ⟨h1, fun j ↦ ?_⟩
  rw [Fr.lV, Fr.lV, Fr.u₁, Fr.u₁, h1, hv 0, hv 1]

lemma ωb_pos (hT : T.Sm) {X : ℝ} (hX : |X| < 2) :
    9 / 10 ≤ T.ωb X ∧ T.ωb X ≤ T.ω X + 1 / 100 * T.l := by
  have h1 := ((T.tn (true, true) hT).br X hX).1
  have e : (T.tn (true, true) hT).r X = T.ε / T.w₀ * (T.ω X - T.ωb X) := rfl
  change |(T.tn (true, true) hT).r X| ≤ 19 / 2 * (k.Λ * T.ε) at h1
  have hl := T.hl
  have hε := T.hε
  have e2 : T.ω X - T.ωb X = T.l * (T.tn (true, true) hT).r X := by
    rw [e, w₀]
    field_simp
  have h2 := abs_le.1 (h1.trans (by linarith [hT.ε.2.1] : _ ≤ (1 / 100 : ℝ)))
  have h3 := (ω_pos hT hX).1
  have h4 := T.hl1
  constructor <;> nlinarith

lemma η_eq (i : Ix) (q : ℝ²) :
    (T.fr i).η q = th i * (q 1 - tc i * (T.ε * T.ωb (T.X q))) / T.w₀ := rfl

lemma ss_mul {t w : ℝ} (hw : 0 < w) (ht : t = 1 ∨ t = -1) : ss (t * w) = t ∧ |t * w| = w := by
  rcases ht with rfl | rfl
  · rw [one_mul, ss, ite_eq_left hw.le, abs_of_pos hw]
    exact ⟨rfl, rfl⟩
  · rw [neg_one_mul, abs_neg, abs_of_pos hw, ss, ite_eq_right (by linarith)]
    exact ⟨rfl, rfl⟩

/-- The values at the end of the tooth. -/
lemma bot_eq (hT : T.Sm) (hi : i.1 = true) {q : ℝ²} (hX : |T.X q| ≤ 1) (hη : (T.fr i).η q = 0)
    {g : ℝ² → ℝ} {v : Fin 2 → ℝ² → ℝ} (hg : g ((T.fr i).loc q) = bf (T.X q))
    (hv : ∀ j, v j ((T.fr i).loc q) = if j = 0 then bR (T.X q) else 0) :
    (T.fr i).lG g q = T.cG q ∧ ∀ j, (T.fr i).lV g v j q = T.cV j q := by
  obtain ⟨a1, a2, a3⟩ := T.end_val hi
  have ht := tc_sq hi
  have ht' : tc i = 1 ∨ tc i = -1 := mul_self_eq_one_iff.1 ht
  have hw : 0 < T.ε * T.ωb (T.X q) :=
    mul_pos T.hε (by linarith [(ωb_pos hT (by linarith : |T.X q| < 2)).1])
  obtain ⟨w, hw'⟩ : ∃ w, w = T.ε * T.ωb (T.X q) := ⟨_, rfl⟩
  have hw0 := T.w₀_pos
  have hy : q 1 = tc i * w := by
    rw [η_eq, div_eq_zero_iff, mul_eq_zero] at hη
    rcases hη with (h | h) | h
    · rcases th_or i with h' | h' <;> rw [h'] at h <;> norm_num at h
    · rw [hw']
      linarith
    · exact absurd h hw0.ne'
  rw [← hw'] at hw
  obtain ⟨s1, s2⟩ := ss_mul hw ht'
  have b0 : (T.fr i).b = 0 := by
    change T.d * (T.A (tc i) - tc i * T.A₁ (tc i)) = 0
    rw [a1, a3, ht]
    ring
  have p0 : (T.fr i).p₀ = 0 := by rw [Fr.p₀, b0]; ring
  have p1 : (T.fr i).p₁ = T.d * tc i := by
    change T.d * T.A₁ (tc i) = _
    rw [a3]
  have k0 : (T.fr i).κ₀ = 0 := by
    change T.d ^ 2 * (T.fr i).o₁ * (T.fr i).o₀ * T.A (tc i) * (T.A (tc i) - T.A₁ (tc i) * tc i) /
      T.l ^ 4 = 0
    rw [a1, a3, ht]
    ring
  have k1 : (T.fr i).κ₁ = 0 := by
    change -(th i * T.d ^ 2 * (T.fr i).o₀ * (T.A₁ (tc i) ^ 2 * tc i - T.Ψ (tc i) - tc i)) /
      T.l ^ 3 = 0
    rw [a2, a3]
    linear_combination (-(th i * T.d ^ 2 * (T.fr i).o₀ * tc i / T.l ^ 3)) * ht
  have ϖ0 : (T.fr i).ϖ = 0 := by
    change th i * T.d ^ 2 * (T.fr i).o₁ * (T.A (tc i) * T.A₁ (tc i) - T.Ψ (tc i) - tc i) / T.l ^ 3 =
      0
    rw [a1, a2, a3]
    ring
  have hG : (T.fr i).lG g q = T.d * w + T.σ * (T.w₀ * T.l) * bf (T.X q) := by
    rw [Fr.lG, b0, p1, hy, hg]
    change _ + _ + T.σ * (T.w₀ * T.l) * _ = _
    linear_combination T.d * w * ht
  have hu : (T.fr i).u₁ v q = 0 := by
    rw [Fr.u₁, hv 1, k1, ϖ0]
    simp
  refine ⟨by rw [hG, cG, hy, s2], Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [Fr.lV, hu, hv 0, k0, ϖ0, p0, cV]
    simp only [ite_true]
    change T.w₀ * T.l ^ 2 * _ - _ + _ - _ = _
    ring
  · rw [Fr.lV, hu, hG, b0, p0, p1, cV, hy, s1]
    simp only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    linear_combination (-(T.d ^ 2 * w * tc i)) * ht

/-- The scalar near the end, compared to the one of the cylinder. -/
lemma lG_end (hi : i.1 = true) {q : ℝ²} (hy : 0 ≤ tc i * q 1) (g : ℝ² → ℝ) :
    (T.fr i).lG g q - T.cG q = T.σ * (T.w₀ * T.l) * (g ((T.fr i).loc q) - bf (T.X q)) := by
  obtain ⟨a1, a2, a3⟩ := T.end_val hi
  have ht := tc_sq hi
  have b0 : (T.fr i).b = 0 := by
    change T.d * (T.A (tc i) - tc i * T.A₁ (tc i)) = 0
    rw [a1, a3, ht]
    ring
  have p1 : (T.fr i).p₁ = T.d * tc i := by
    change T.d * T.A₁ (tc i) = _
    rw [a3]
  have ha : |q 1| = tc i * q 1 := by
    have h1 : |tc i| = 1 := by rcases mul_self_eq_one_iff.1 ht with h | h <;> rw [h] <;> simp
    rw [← abs_of_nonneg hy, abs_mul, h1, one_mul]
  rw [Fr.lG, b0, p1, cG, ha]
  change _ + _ + T.σ * (T.w₀ * T.l) * _ - _ = _
  ring

/-- On the seams all modes are equal to the crease. -/
lemma mode_seam (s : ℝ) {q : ℝ²} (hX : |T.X q| = 1) :
    mG s T q = mG 0 T q ∧ ∀ j, mV s Box.Rm T j q = mV 0 bR T j q := by
  have hL : ∀ s, L s T q = 0 := fun s ↦ by rw [L, bf_zero hX.ge]; ring
  have hR : Box.Rm (T.X q) = bR (T.X q) := by
    obtain ⟨b, hb⟩ := ps_or (q := (!₂[T.X q, 0] : ℝ²)) ((abs_eq zero_le_one).1 hX).symm
    exact (ps_val hb).2
  refine ⟨by rw [mG, mG, hL, hL], fun j ↦ ?_⟩
  rw [mV, mV, hL, hL, hR]

/-- **The pairs in the boxes.** -/
theorem pieces (k : Cst) :
    ∃ δ c C A K r : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ 0 < A ∧ 0 < K ∧ (0 < r ∧ r ≤ 1) ∧ ∀ T : Th k,
    T.Sm → 8 * T.l ≤ k.h → T.ε / T.l ^ 3 ≤ δ → ∀ i : Ix, ∃ G V, Piece c C A K r T i G V := by
  have main : ∀ b : Bool, ∃ δ c C A K r : ℝ,
      0 < δ ∧ 0 < c ∧ 0 < C ∧ 0 < A ∧ 0 < K ∧ (0 < r ∧ r ≤ 1) ∧ ∀ T : Th k, T.Sm → 8 * T.l ≤ k.h →
      T.ε / T.l ^ 3 ≤ δ → ∀ i : Ix, i.1 = b → ∃ G V, Piece c C A K r T i G V := fun b ↦ by
    obtain ⟨C₀, hC₀, HP⟩ := exists_par k
    obtain ⟨δ₀, c, C, A, L, r, hδ₀, hc, hC, hA, hL, hr, HF⟩ := filled b
    have hD := k.hD
    have hK := k.hK
    have hΛ := k.hΛ
    have hsm : 0 < small k := by linarith [small_ge k]
    obtain ⟨M, hM⟩ : ∃ M, M = k.D * k.K := ⟨_, rfl⟩
    have hM1 : 1 ≤ M := by rw [hM]; exact one_le_mul_of_one_le_of_one_le hD hK
    refine ⟨min (min (1 / 100) δ₀ / (C₀ * small k)) (1 / (16 * (k.D ^ 2 * k.K ^ 2 * k.Λ))),
      c / 2, 2 * C, 4 * A, 12 * (M * (M + L)), r,
      by positivity, by positivity, by positivity, by positivity, by positivity,
      hr, fun T hT hl hδ i hib ↦ ?_⟩
    subst hib
    have d1 := hδ.trans (min_le_left _ _)
    have d2 := hδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at d1 d2
    have hε := T.hε
    have hlp := T.hl
    have hεr : T.ε ≤ T.ε / T.l ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_le_one₀ (n := 3) hlp.le T.hl1]
    have hBd : (T.fr i).Bd M := by
      rw [hM]
      refine T.bd i ?_
      have := mul_le_mul_of_nonneg_right hεr (by positivity : 0 ≤ 16 * (k.D ^ 2 * k.K ^ 2 * k.Λ))
      linarith
    have d3 : C₀ * (small k * (T.ε / T.l ^ 3)) ≤ min (1 / 100) δ₀ := by linarith
    obtain ⟨p, hp, hg, hv, hf⟩ := HP T i hT (d3.trans (min_le_left _ _))
    obtain ⟨G, V, F⟩ := HF p hf (hp.trans (d3.trans (min_le_right _ _)))
    have hML : 2 * M + 2 * L ≤ 12 * (M * (M + L)) := by nlinarith [mul_pos (by linarith : 0 < M) hL]
    refine ⟨(T.fr i).lG G, (T.fr i).lV G V,
      ⟨fun q q' ↦ ?_, fun j q q' ↦ Fr.lip_lV hBd hL.le F.lG F.lV j q q', fun q hX h1 h2 ↦ ?_,
      fun hi q hX hη ↦ ?_, fun q s hs hi hX h1 h2 ↦ ?_, fun hi q hq hX hy ↦ ?_,
      fun q hX h1 h2 h3 ↦ ?_, fun hi q hX hX' hη ↦ ?_, fun q hq ↦ ?_, ?_⟩⟩
    · exact (Fr.lip_lG hBd hL.le F.lG q q').trans (by gcongr)
    · have h3 : -3 ≤ (T.fr i).η q := le_trans (by cases i.1 <;> norm_num [h0]) h1
      have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → (i.1 = true → s = 1) → 0 ≤ s * (T.fr i).η q →
          (T.fr i).lG G q = mG 0 T q ∧ ∀ j, (T.fr i).lV G V j q = mV 0 bR T j q :=
        fun s hs hi h ↦ by
        obtain ⟨f1, f2⟩ := F.seam ((T.fr i).loc q) s hs hX h1 h2 h
        obtain ⟨g1, g2⟩ := lift_congr (T := T) (i := i) f1 f2
        obtain ⟨m1, m2⟩ := mode_lift hT hl hg hv hs hi (by rw [hX]; norm_num)
            (abs_lt.2 ⟨by linarith, by linarith⟩) (.inr ⟨hX, h⟩)
        obtain ⟨n1, n2⟩ := mode_seam s hX
        exact ⟨g1.trans (m1.trans n1), fun j ↦ (g2 j).trans ((m2 j).trans (n2 j))⟩
      rcases le_total 0 ((T.fr i).η q) with h | h
      · exact key 1 (.inl rfl) (fun _ ↦ rfl) (by linarith)
      · by_cases hi : i.1 = true
        · refine key 1 (.inl rfl) (fun _ ↦ rfl) ?_
          rw [hi] at h1
          simp only [h0, Bool.cond_true] at h1
          linarith
        · exact key (-1) (.inr rfl) (fun h ↦ absurd h hi) (by linarith)
    · obtain ⟨f1, f2⟩ := F.bot hi ((T.fr i).loc q) hX hη
      exact bot_eq hT hi hX hη f1 f2
    · obtain ⟨f1, f2⟩ := F.free ((T.fr i).loc q) s hs hi hX h1 h2
      obtain ⟨g1, g2⟩ := lift_congr (T := T) (i := i) f1 f2
      have h3 : |(T.fr i).η q| < 4 := by
        rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith [hr.2]
      obtain ⟨m1, m2⟩ := mode_lift hT hl hg hv hs hi (by linarith) h3 (.inl (by linarith [hr.2]))
      exact ⟨g1.trans m1, fun j ↦ (g2 j).trans (m2 j)⟩
    · have hw := T.w₀_pos
      have hσ : |T.σ| = 1 := by rcases T.hσ with h | h <;> simp [h]
      rw [lG_end hi hy, abs_mul, abs_mul, hσ, one_mul, abs_of_pos (by positivity : 0 < T.w₀ * T.l)]
      have h1 : |G ((T.fr i).loc q) - bf (T.X q)| ≤ A * (T.fr i).η q ^ 2 := F.side hi _ hq hX
      calc _ ≤ T.w₀ * T.l * (A * (T.fr i).η q ^ 2) := by gcongr
        _ ≤ T.w₀ * T.l * (4 * A * (T.fr i).η q ^ 2) := by gcongr; linarith
        _ = _ := by ring
    · -- the seams
      have hw := T.w₀_pos
      have h30 : -3 ≤ h0 i.1 := by cases i.1 <;> norm_num [h0]
      obtain ⟨s, hs, hsq⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (T.fr i).η q := by
        rcases h3.lt_or_gt with h | h
        · exact ⟨-1, .inr rfl, by linarith⟩
        · exact ⟨1, .inl rfl, by linarith⟩
      have his : i.1 = true → s = 1 := fun hi ↦ by
        rcases hs with h | h
        · exact h
        · rw [hi] at h1
          rw [h] at hsq
          simp only [h0, Bool.cond_true] at h1
          linarith
      have c : ContinuousAt (T.fr i).loc q := Fr.continuous_loc.continuousAt
      filter_upwards [c.eventually (F.touchS ((T.fr i).loc q) s hs hX h1 h2 hsq),
        H_near hT hl hg hs his hX (abs_lt.2 ⟨by linarith, by linarith⟩) hsq] with z z1 z2 hz
      have a1 : |G ((T.fr i).loc z) - gC s p ((T.fr i).loc z)| ≤ A * (1 - |T.X z|) ^ 2 := z1 hz
      have hσ : |T.σ| = 1 := by rcases T.hσ with h | h <;> simp [h]
      have e1 : (T.fr i).lG G z - T.H z =
          T.σ * (T.w₀ * T.l) * (G ((T.fr i).loc z) - gC s p ((T.fr i).loc z)) := by
        rw [z2, Fr.lG, Fr.lG]
        change _ + T.σ * (T.w₀ * T.l) * _ - (_ + T.σ * (T.w₀ * T.l) * _) = _
        ring
      have hX1 : |T.X z| < 1 := abs_lt.2 hz.1
      have a2 : 1 - |T.X z| ≤ ‖z - q‖ / T.w₀ := by
        rw [← hX]
        refine (abs_sub_abs_le_abs_sub _ _).trans ?_
        rw [X, X, ← sub_div, abs_div, abs_of_pos hw, abs_sub_comm]
        have : |z 0 - q 0| ≤ ‖z - q‖ := abs_coord_le (z - q) 0
        gcongr
      have a3 : (1 - |T.X z|) ^ 2 ≤ (‖z - q‖ / T.w₀) ^ 2 := pow_le_pow_left₀ (by linarith) a2 2
      rw [e1, abs_mul, abs_mul, hσ, one_mul, abs_of_pos (by positivity : 0 < T.w₀ * T.l)]
      calc _ ≤ T.w₀ * T.l * (A * (‖z - q‖ / T.w₀) ^ 2) := by gcongr; exact a1.trans (by gcongr)
        _ = A / T.ε * ‖z - q‖ ^ 2 := by rw [w₀]; field_simp
        _ ≤ _ := by gcongr; linarith
    · -- the end
      have hw := T.w₀_pos
      have ht : 0 < tc i * q 1 := by
        have h1 := η_eq (T := T) i q
        rw [hη] at h1
        have h2 := (ωb_pos hT (X := T.X q) (by linarith)).1
        have h3 := tc_sq hi
        have h4 : th i ≠ 0 := by rcases th_or i with h | h <;> rw [h] <;> norm_num
        have h5 : q 1 = tc i * (T.ε * T.ωb (T.X q)) := by
          have : th i * (q 1 - tc i * (T.ε * T.ωb (T.X q))) = 0 := by
            rcases div_eq_zero_iff.1 h1.symm with h | h
            · exact h
            · exact absurd h hw.ne'
          linarith [(mul_eq_zero.1 this).resolve_left h4]
        rw [h5, ← mul_assoc, h3, one_mul]
        have : 0 < T.ωb (T.X q) := by linarith
        positivity
      have c : ContinuousAt (T.fr i).loc q := Fr.continuous_loc.continuousAt
      have c1 : ContinuousAt (fun z : ℝ² ↦ tc i * z 1) q :=
        (continuous_const.mul (co 1).continuous).continuousAt
      filter_upwards [c.eventually (F.touchE hi ((T.fr i).loc q) hX hX' hη),
        c1.eventually (lt_mem_nhds ht)] with z z1 z2 hz
      have a1 : |G ((T.fr i).loc z) - bf (T.X z)| ≤ A * (T.fr i).η z ^ 2 := z1 hz
      have hσ : |T.σ| = 1 := by rcases T.hσ with h | h <;> simp [h]
      have a2 : |(T.fr i).η z| ≤ 2 / T.w₀ * ‖z - q‖ := by
        have h1 : |((T.fr i).loc z - (T.fr i).loc q) 1| ≤ _ := abs_coord_le _ 1
        have h2 : ((T.fr i).loc z - (T.fr i).loc q) 1 = (T.fr i).η z - (T.fr i).η q := rfl
        rw [h2, hη, sub_zero] at h1
        exact h1.trans (Fr.norm_loc_sub hBd.k z q)
      have a3 : (T.fr i).η z ^ 2 ≤ (2 / T.w₀ * ‖z - q‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) a2 2
      rw [lG_end hi z2.le, abs_mul, abs_mul, hσ, one_mul,
        abs_of_pos (by positivity : 0 < T.w₀ * T.l)]
      calc _ ≤ T.w₀ * T.l * (A * (2 / T.w₀ * ‖z - q‖) ^ 2) := by gcongr; exact a1.trans (by gcongr)
        _ = 4 * A / T.ε * ‖z - q‖ ^ 2 := by rw [w₀]; field_simp; norm_num; ring
    · have ho := (Rect.isOpen (h₀ := h0 i.1)).mem_nhds hq
      exact Fr.jet_lG hBd hA.le (mem_of_superset ho fun z hz ↦ F.diff z hz)
        (mem_of_superset ho fun z hz ↦ F.hess z hz _ hq)
    · have hVd : ∀ᵐ z : ℝ², ∀ j, DifferentiableAt ℝ (V j) z := by
        rw [ae_all_iff]
        intro j
        have : LipschitzWith ⟨L, hL.le⟩ (V j) := LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [Real.dist_eq, dist_eq_norm]
          exact F.lV j x y
        exact this.ae_differentiableAt
      filter_upwards [Fr.ae_loc (F := T.fr i) hVd, Fr.ae_loc (F := T.fr i) F.defect]
          with q h1 h2 hq d
      have := Fr.defect_lift hBd (F.diff _ hq) h1
          (mul_nonneg hc.le (sq_nonneg (Bx.hh i.1 ((T.fr i).loc q))))
          (mul_nonneg hC.le (sq_nonneg (Bx.hh i.1 ((T.fr i).loc q)))) (h2 hq) d
      constructor
      · exact le_trans (le_of_eq (by change _ = _ / 2 * T.l ^ 2 * _; ring)) this.1
      · exact this.2.trans (le_of_eq (by change _ * T.l ^ 2 * _ = _; ring))
  obtain ⟨δ, c, C, A, K, r, h1, h2, h3, h4, h5, ⟨h6, h6'⟩, H⟩ := main true
  obtain ⟨δ', c', C', A', K', r', k1, k2, k3, k4, k5, ⟨k6, -⟩, H'⟩ := main false
  refine ⟨min δ δ', min c c', max C C', max A A', max K K',
    min r r', by positivity, by positivity, by positivity, by positivity,
    by positivity, ⟨by positivity, (min_le_left _ _).trans h6'⟩, fun T hT hl hδ i ↦ ?_⟩
  cases hi : i.1
  · obtain ⟨G, V, h⟩ := H' T hT hl (hδ.trans (min_le_right _ _)) i hi
    exact ⟨G, V, h.mono (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (min_le_right _ _)⟩
  · obtain ⟨G, V, h⟩ := H T hT hl (hδ.trans (min_le_left _ _)) i hi
    exact ⟨G, V, h.mono (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (min_le_left _ _)⟩

end Th

end Confinement
