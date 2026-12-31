/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapStrip

/-!
# The cap in an edge strip

[CM], Section 6.2 together with (6.7): the row of teeth, the strips of Lemma 6.2 for both sides of
the crease and the transport, for given differences `p₁, p₂, ω, u, u₂, h` of the pairs of the two
sites at the cut (`exists_edge_cap`).
-/

open Set MeasureTheory Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Bx

/-- The chain on the right. -/
lemma chain_end (n : ℕ) {x : ℝ} (hx : 2 * n + 1 ≤ x) :
    chainΦ n x = 0 ∧ ∑ m ∈ Finset.Icc (-(n : ℤ)) n, bR (x - 2 * m) = (2 * n + 1) / 6 := by
  have hm : ∀ m ∈ Finset.Icc (-(n : ℤ)) n, 1 ≤ x - 2 * m :=
    fun m hm ↦ by linarith [(mem_chain n hm).2]
  refine ⟨Finset.sum_eq_zero fun m hm' ↦ bf_zero ((hm m hm').trans (le_abs_self _)), ?_⟩
  rw [Finset.sum_congr rfl fun m hm' ↦ Th.bR_right (hm m hm'), Finset.sum_const, Int.card_Icc,
    nsmul_eq_mul]
  have : (((n : ℤ) + 1 - -n).toNat : ℝ) = 2 * n + 1 := by
    rw [show (n : ℤ) + 1 - -n = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast
    ring
  rw [this]
  ring

/-- **The correction on the right is a change of gauge** which does not depend on the side `ν`. -/
lemma Adj.gauge {n : ℕ} {d ν σ w l : ℝ} {P : Six.Par} {S μ r : ℝ} (hσ : σ ^ 2 = 1)
    (hw : 0 < w) (hl : 0 < l) (H : Sd.Hy S μ r P) {P₁ P₂ ω A C₁ C₂ : ℝ}
    (hR : ∀ q : ℝ², |q 1| < w * r → (2 * n + 1) * w ≤ q 0 → Edge.F n σ w l P q =
    P₁ * q 0 + P₂ * q 1 + A ∧ Edge.W n w l P 0 q = P₁ ^ 2 * q 0 + (P₁ * P₂ - (ω - 2 * ν * d * P₁)) *
    q 1 + ((2 * n + 1) / 6 * (w * l ^ 2) + C₁) ∧ Edge.W n w l P 1 q =
    (P₁ * P₂ + (ω - 2 * ν * d * P₁)) * q 0 + P₂ ^ 2 * q 1 + (C₂ - 2 * ν * d * A)) {q : ℝ²}
    (hq : |q 1| < w * r) (hx : w / 4 ≤ q 0) : (∀ j, p n σ w l P j q = if j = 0 then P₁ else P₂) ∧
    g n d ν σ w l P q = P₁ * q 0 + P₂ * q 1 + A ∧ ∀ j,
    u n d ν σ w l P j q = 2 * (if j = 0 then P₁ else P₂) * Edge.G n d ν σ w l 0 q + if j = 0 then
    P₁ ^ 2 * q 0 + (P₁ * P₂ - ω) * q 1 + C₁ else (P₁ * P₂ + ω) * q 0 + P₂ ^ 2 * q 1 + C₂ := by
  have key := Sd.right (n := n) H (P₁ := σ * P₁ / l) (P₂ := σ * P₂ / l) (θ :=
      (ω - 2 * ν * d * P₁) / l ^ 2) (A := σ * A / (w * l)) (C₁ := C₁ / (w * l ^ 2)) (C₂ :=
      (C₂ - 2 * ν * d * A) / (w * l ^ 2)) (fun z hz hz0 ↦ by
      have e : w⁻¹ • (w • z) = z := inv_smul_smul₀ hw.ne' z
      have e' : ∀ j, (w • z) j = w * z j := fun j ↦ rfl
      obtain ⟨r1, r2, r3⟩ := hR (w • z) (by
        rw [e', abs_mul, abs_of_pos hw]
        gcongr) (by
        rw [e', mul_comm]
        gcongr)
      rw [Edge.F, e, e', e'] at r1
      rw [Edge.W, e, e', e'] at r2 r3
      change σ * (w * l) * Sd.Fh n P z = _ at r1
      change w * l ^ 2 * Sd.Wh n P 0 z = _ at r2
      change w * l ^ 2 * Sd.Wh n P 1 z = _ at r3
      refine ⟨?_, ?_, ?_⟩
      · field_simp
        linear_combination σ * r1 - w * l * Sd.Fh n P z * hσ
      · field_simp
        linear_combination 6 * r2 - 6 * w * (P₁ ^ 2 * z 0 + P₁ * P₂ * z 1) * hσ
      · field_simp
        linear_combination r3 - w * (P₁ * P₂ * z 0 + P₂ ^ 2 * z 1) * hσ) (fun z hz hz0 ↦ by
      obtain ⟨z1, z2, z3⟩ := Sd.zero_eq (n := n) z
      obtain ⟨c1, c2⟩ := chain_end n hz0
      exact ⟨by rw [z1, c1], by rw [z2, c2], z3⟩) (mem_sc hw hq) (by
      rw [Edge.sc, le_div_iff₀ hw]
      linarith)
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  rw [Edge.sc, Edge.sc] at k3 k4 k5
  have hg : g n d ν σ w l P q = P₁ * q 0 + P₂ * q 1 + A := by
    rw [g_eq, k3]
    field_simp
    linear_combination (P₁ * q 0 + P₂ * q 1 + A) * hσ
  have hG : Edge.G n d ν σ w l 0 q = ν * d * q 1 + σ * (w * l) * Sd.Fh n 0 (w⁻¹ • q) := rfl
  refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, hg, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [p, ite_eq_left rfl, ite_eq_left rfl, k1]
    field_simp
    linear_combination P₁ * hσ
  · rw [p, ite_eq_right one_ne_zero, ite_eq_right one_ne_zero, k2]
    field_simp
    linear_combination P₂ * hσ
  · rw [u_eq, k4, hG]
    simp only [ite_true]
    field_simp
    linear_combination (P₁ ^ 2 * q 0 + P₁ * P₂ * q 1) * hσ
  · rw [u_eq, k5, hG, hg]
    simp only [one_ne_zero, ite_false]
    field_simp
    linear_combination (P₁ * P₂ * q 0 + P₂ ^ 2 * q 1) * hσ

namespace Th

open Lift

variable {k : Cst}

/-- The gauge on the right: the gradient, and the affine part of the vector. -/
noncomputable def ga (p₁ p₂ ω u u₂ h : ℝ) (j : Fin 2) : ℝ :=
  if j = 0 then P₁ p₁ u h else Lift.P₂ p₁ p₂ ω u u₂ h
noncomputable def gm (d p₁ p₂ ω u u₂ h : ℝ) (j : Fin 2) (q : ℝ²) : ℝ :=
  if j = 0 then P₁ p₁ u h ^ 2 * q 0 + (P₁ p₁ u h * Lift.P₂ p₁ p₂ ω u u₂ h - ω' p₁ p₂ ω u u₂ h) *
    q 1 + Cp₁ p₁ u h else (P₁ p₁ u h * Lift.P₂ p₁ p₂ ω u u₂ h + ω' p₁ p₂ ω u u₂ h) * q 0 +
    Lift.P₂ p₁ p₂ ω u u₂ h ^ 2 * q 1 + (Cp₂ d 1 p₁ p₂ ω u u₂ h + 2 * d * Ap p₁ u h)

/-- **The cap in an edge strip.** For the two sides `ν = ± 1` of the crease the pair is the strip of
Lemma 6.2, which connects the crease on the left with the pair of the other site on the right. In
the teeth the defect is comparable with `β²`. -/
theorem exists_edge_cap (k : Cst) (n : ℕ) {Y : ℝ} (hY : 0 < Y) :
    ∃ δ ζ₀ c C K : ℝ, 0 < δ ∧ 0 < ζ₀ ∧ 0 < c ∧ 0 < C ∧ 0 < K ∧ ∀ T : Th k, T.z = 0 → T.l ≤ δ →
    T.ε / T.l ^ 3 ≤ δ → ∀ p₁ p₂ ω u u₂ h ζ : ℝ, u = (2 * n + 1) / 6 * (T.w₀ * T.l ^ 2) → u ≤ 1 →
    0 ≤ ζ → ζ ≤ ζ₀ → |p₁| ≤ ζ * u → |p₂| ≤ ζ * u → |ω| ≤ ζ * u → |u₂| ≤ ζ * u → |h| ≤ ζ * u →
    ∃ P : ℝ → Six.Par, (∀ ν, ν = 1 ∨ ν = -1 → ‖P ν‖ ≤ K * (ζ * T.w₀) ∧ (∀ q : ℝ², |q 1| < Y → ∀ v,
    qs (Edge.G n T.d ν T.σ T.w₀ T.l (P ν)) (Edge.Z n T.d ν T.σ T.w₀ T.l (P ν)) q v = 0) ∧ (∀ q : ℝ²,
    |q 1| < Y → q 0 ≤ -((2 * n + 1) * T.w₀) → Edge.G n T.d ν T.σ T.w₀ T.l (P ν) q = ν * T.d * q 1 ∧
    Edge.Z n T.d ν T.σ T.w₀ T.l (P ν) 0 q = 0 ∧ Edge.Z n T.d ν T.σ T.w₀ T.l (P ν) 1 q = T.d ^ 2 *
    q 1) ∧ ∀ (q : ℝ²) (x : ℝ), |q 1| < Y → (2 * n + 1) * T.w₀ ≤ q 0 → q 0 = Lift.X (u₂ / u)
    (Lift.cc u h) x (q 1) (gR T.d p₁ p₂ h (ν * q 1) x (q 1)) (vR₁ T.d p₁ p₂ ω u (ν * q 1) x (q 1)) →
    Edge.G n T.d ν T.σ T.w₀ T.l (P ν) q = Lift.H (Lift.cc u h) (gR T.d p₁ p₂ h (ν * q 1) x (q 1))
    (vR₁ T.d p₁ p₂ ω u (ν * q 1) x (q 1)) ∧ Edge.Z n T.d ν T.σ T.w₀ T.l (P ν) 0 q =
    vR₁ T.d p₁ p₂ ω u (ν * q 1) x (q 1) ∧ Edge.Z n T.d ν T.σ T.w₀ T.l (P ν) 1 q =
    Z₂ (u₂ / u) (vR₁ T.d p₁ p₂ ω u (ν * q 1) x (q 1)) (vR₂ T.d p₁ p₂ ω u₂ (ν * q 1) x (q 1))) ∧
    ∃ G V, TRow T n P (ga p₁ p₂ ω u u₂ h) (Ap p₁ u h) (gm T.d p₁ p₂ ω u u₂ h) c C K K G V := by
  have hD := k.hD
  obtain ⟨K₁, ζ₁, hK₁, hζ₁, H₁⟩ := exists_edge_strip n (D := k.D) (by linarith) hY
  obtain ⟨S, hS, hS'⟩ := Six.exists_ql_bound
  obtain ⟨δ₂, c, C, A, K, hδ₂, hc, hC, hA, hK, H₂⟩ := row k n
  obtain ⟨δ₃, K₃, hδ₃, hK₃, H₃⟩ := transport k n hc hA hK
  refine ⟨min δ₂ (min δ₃ (min 1 (Y / 4))), min ζ₁ (1 / (8 * S * K₁)),
    c / 2, C + c / 2, K₁ + K₃, by positivity, by positivity, by positivity,
    by positivity, by positivity, fun T hz hl hδ p₁ p₂ ω u u₂ h ζ hu hu1 hζ hζ0 h1 h2 h3 h4 h5 ↦ ?_⟩
  simp only [le_min_iff] at hl hδ hζ0
  obtain ⟨d1, d2, d3, d4⟩ := hδ
  have hl0 := T.hl
  have hl1 := T.hl1
  have hε := T.hε
  have hw := T.w₀_pos
  have e3 : T.ε ≤ T.ε / T.l ^ 3 := le_div_self hε.le (by positivity) (pow_le_one₀ hl0.le hl1)
  have hw1 : T.w₀ ≤ 1 := w_le.trans (e3.trans d3)
  have E := fun ν hν ↦ H₁ T.d ν T.σ T.w₀ T.l p₁ p₂ ω u u₂ h ζ d_abs hν T.hσ hw hw1 hl0 hl1 hu hu1 hζ
      hζ0.1 h1 h2 h3 h4 h5
  obtain ⟨Pa, a1, -, -, a4, a5, a6, a7⟩ := E 1 (.inl rfl)
  obtain ⟨Pb, b1, -, -, b4, b5, b6, b7⟩ := E (-1) (.inr rfl)
  have hσ2 : T.σ ^ 2 = 1 := by rcases T.hσ with h | h <;> rw [h] <;> norm_num
  -- the sizes
  have hsm : S * (K₁ * (ζ * T.w₀)) * (4 / T.l) ≤ T.ε / 2 := by
    have := hζ0.2
    rw [le_div_iff₀ (by positivity)] at this
    calc
      S * (K₁ * (ζ * T.w₀)) * (4 / T.l) = ζ * (8 * S * K₁) * (T.ε / 2) := by
        rw [w₀]; field_simp; ring
      _ ≤ 1 * (T.ε / 2) := by gcongr
      _ = _ := one_mul _
  have hr : 1 ≤ 4 / T.l := by
    rw [le_div_iff₀ hl0]
    linarith
  have hyp : ∀ {Q : Six.Par}, ‖Q‖ ≤ K₁ * (ζ * T.w₀) → Sd.Hy S (K₁ * (ζ * T.w₀)) (4 / T.l) Q :=
    fun hQ ↦ ⟨hS, hS', hQ, hr, by linarith⟩
  have hYε : 4 * T.ε ≤ Y := by linarith
  have lift : ∀ {q : ℝ²}, |q 1| < T.w₀ * (4 / T.l) → |q 1| < Y := fun hq ↦ by
    rw [w_r] at hq
    linarith
  have ha := fun (q : ℝ²) (hq : |q 1| < 4 * T.ε) (hx : T.w₀ / 4 ≤ q 0) ↦ Adj.gauge (n := n)
      (d := T.d) (ν := 1) (σ := T.σ) (l := T.l) (P₁ := P₁ p₁ u h) (P₂ := Lift.P₂ p₁ p₂ ω u u₂ h)
      (ω := ω' p₁ p₂ ω u u₂ h) (A := Ap p₁ u h) (C₁ := Cp₁ p₁ u h) (C₂ := Cp₂ T.d 1 p₁ p₂ ω u u₂ h +
      2 * T.d * Ap p₁ u h) hσ2 hw hl0 (hyp a1) (fun z hz hz0 ↦ by
      obtain ⟨r1, r2, r3⟩ := a6 z (lift hz) hz0
      rw [ωp] at r2 r3
      refine ⟨r1, by rw [r2, hu], by rw [r3]; ring⟩) (by rwa [w_r]) hx
  have hb := fun (q : ℝ²) (hq : |q 1| < 4 * T.ε) (hx : T.w₀ / 4 ≤ q 0) ↦ Adj.gauge (n := n)
      (d := T.d) (ν := -1) (σ := T.σ) (l := T.l) (P₁ := P₁ p₁ u h) (P₂ := Lift.P₂ p₁ p₂ ω u u₂ h)
      (ω := ω' p₁ p₂ ω u u₂ h) (A := Ap p₁ u h) (C₁ := Cp₁ p₁ u h) (C₂ := Cp₂ T.d 1 p₁ p₂ ω u u₂ h +
      2 * T.d * Ap p₁ u h) hσ2 hw hl0 (hyp b1) (fun z hz hz0 ↦ by
      obtain ⟨r1, r2, r3⟩ := b6 z (lift hz) hz0
      rw [ωp] at r2 r3
      refine ⟨r1, by rw [r2, hu], by rw [r3, Cp₂, Cp₂]; ring⟩) (by rwa [w_r]) hx
  obtain ⟨P, hP⟩ : ∃ P : ℝ → Six.Par, P = fun ν ↦ if ν = 1 then Pa else Pb := ⟨_, rfl⟩
  have hP1 : P 1 = Pa := by rw [hP]; exact ite_eq_left rfl
  have hP2 : P (-1) = Pb := by rw [hP]; exact ite_eq_right (by norm_num)
  have hKw : K₁ * (ζ * T.w₀) ≤ (K₁ + K₃) * (ζ * T.w₀) := by gcongr; linarith
  refine ⟨P, ?_, ?_⟩
  · rintro ν (rfl | rfl)
    · rw [hP1]
      exact ⟨a1.trans hKw, a4, a5, a7⟩
    · rw [hP2]
      exact ⟨b1.trans hKw, b4, b5, b7⟩
  · obtain ⟨G, V, hR⟩ := H₂ T hz hl.1 d1
    have D :
        Dt T n P S (K₁ * (ζ * T.w₀)) (ga p₁ p₂ ω u u₂ h) (Ap p₁ u h) (gm T.d p₁ p₂ ω u u₂ h) := by
      refine ⟨?_, by linarith, ?_⟩
      · rintro ν (rfl | rfl)
        · rw [hP1]
          exact hyp a1
        · rw [hP2]
          exact hyp b1
      · rintro ν (rfl | rfl) q hq hx
        · simp only [ep, eg, eu, hP1]
          exact ha q hq hx
        · simp only [ep, eg, eu, hP2]
          exact hb q hq hx
    have R := H₃ T hz hl.2.1 d2 G V hR P S _ _ _ _ D
    refine ⟨_, _, R.side, R.left, R.right, R.bdd, fun q hq0 hq ↦ ?_,
      fun q q' ↦ (R.β_lip q q').trans ?_, fun q hq0 hq ↦ ?_, R.defect, R.exact⟩
    · obtain ⟨l1, l2⟩ := R.lip q hq0 hq
      exact ⟨l1.mono (by linarith), fun j ↦ (l2 j).mono (by linarith)⟩
    · gcongr
      linarith
    · obtain ⟨j1, j2⟩ := R.hess q hq0 hq
      exact ⟨j1, j2.mono (by gcongr; linarith)⟩

end Th

end Confinement
