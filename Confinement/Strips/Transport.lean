/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Blend

/-!
# The transport of the strips to the cap

[CM], Section 6.2. The row of teeth is attached on both sides, for `|y| ≥ 2 ε`, to the perturbed
strips of Lemma 6.2. The correction costs `2 (G - F) ∇²g`, and this is controlled since `G` and `F`
agree to second order at the end of a tooth. In the middle, `|y| < ε / 4`, the corrections of the
two sides are glued; there `β` is of order `λ` and all errors are of order `ε`.
-/

open Set MeasureTheory Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Bx

namespace Th

variable {k : Cst} {T : Th k} {n : ℕ} {c C A K : ℝ} {P : ℝ → Six.Par} {G : ℝ² → ℝ}
  {V : Fin 2 → ℝ² → ℝ} {S μ : ℝ} {a : Fin 2 → ℝ} {a' : ℝ} {m : Fin 2 → ℝ² → ℝ}

/-- The Lipschitz constant of the unperturbed strip. -/
noncomputable def N (k : Cst) (n : ℕ) : ℝ := k.D + Adj.M n + 1

lemma pm {ν : ℝ} (h : ν = 1 ∨ ν = -1) : |ν| = 1 := by rcases h with rfl | rfl <;> simp

lemma σ1 : |T.σ| = 1 := pm T.hσ

lemma d_abs : |T.d| ≤ k.D := by
  have : 0 < 1 / k.D := by have := k.hD; positivity
  rw [abs_of_pos (this.trans_le T.hd)]
  exact T.hd1

lemma w_r : T.w₀ * (4 / T.l) = 4 * T.ε := by
  have := T.hl
  rw [w₀]
  field_simp

lemma N_pos (k : Cst) (n : ℕ) : 641 ≤ N k n := by
  have := (Adj.M_ge n).1
  have := k.hD
  rw [N]
  linarith

/-! ### The corrections of the two sides -/

section

variable (H : Dt T n P S μ a a' m)
include H

lemma Dt.bounds {ν : ℝ} (hν : ν = 1 ∨ ν = -1) {q : ℝ²} (hq : |q 1| < 4 * T.ε) :
    Lp (3 * Adj.M n * T.ε) (T.eg n P ν) q ∧
    (∀ j, |T.ep n P ν j q| ≤ Adj.M n * T.ε ∧ Lp (Adj.M n) (T.ep n P ν j) q) ∧
    (∀ j, Lp ((3 + 6 * k.D) * Adj.M n * T.ε) (T.eu n P ν j) q) := by
  have hw := T.w₀_pos
  have hl := T.hl
  have hl1 := T.hl1
  have hε := T.hε
  have hD := k.hD
  have hM := (Adj.M_ge n).1
  have hq' : |q 1| < T.w₀ * (4 / T.l) := by rwa [w_r]
  have hy := H.hy ν hν
  have e : ∀ {x : ℝ}, 0 ≤ x → x * T.l * T.ε ≤ x * T.ε := fun {x} hx ↦ by
    calc x * T.l * T.ε ≤ x * 1 * T.ε := by gcongr
      _ = _ := by rw [mul_one]
  refine ⟨(Adj.g_lp hw hl σ1 hy hq' hε H.sm).mono (e (by positivity)), fun j ↦ ?_, fun j ↦
    (Adj.u_lp hw hl hl1 σ1 (pm hν) d_abs hy hq' hε H.sm j).mono (e (by positivity))⟩
  obtain ⟨h1, h2⟩ := Adj.p_le (n := n) (σ := T.σ) hw hl σ1 hy hq' j
  have h3 : Adj.M n * T.l * (S * μ * (4 / T.l)) ≤ Adj.M n * T.l * T.ε := by
    have := H.sm
    gcongr
  refine ⟨(h1.trans h3).trans (e (by linarith)), h2.mono ?_⟩
  rw [div_le_iff₀ hw]
  refine h3.trans (le_of_eq ?_)
  rw [w₀]
  ring

lemma Dt.ref {ν : ℝ} (hν : ν = 1 ∨ ν = -1) {q : ℝ²}
    (hq : |q 1| < 4 * T.ε) : DifferentiableAt ℝ (T.eF n ν) q ∧ Lp (N k n) (T.eF n ν) q :=
  Adj.ref_lp T.w₀_pos T.hl T.hl1 σ1 (pm hν) d_abs (H.hy ν hν) (by rwa [w_r])

lemma Dt.hasG {ν : ℝ} (hν : ν = 1 ∨ ν = -1) {q : ℝ²} (hq : |q 1| < 4 * T.ε) :
    HasFDerivAt (T.eg n P ν) (T.ep n P ν 0 q • co 0 + T.ep n P ν 1 q • co 1) q :=
  Adj.hasG T.w₀_pos (H.hy ν hν) (by rwa [w_r])

lemma Dt.left {ν : ℝ} (hν : ν = 1 ∨ ν = -1) {q : ℝ²} (hq : |q 1| < 4 * T.ε)
    (h : q 0 ≤ -(T.w₀ / 4)) : T.eg n P ν q = 0 ∧ ∀ j, T.ep n P ν j q = 0 ∧ T.eu n P ν j q = 0 := by
  have hw := T.w₀_pos
  obtain ⟨h1, h2, h3, h4⟩ :=
    Sd.left (n := n) (H.hy ν hν) (q := T.w₀⁻¹ • q) (Adj.mem_sc hw (by rwa [w_r])) (by
    rw [Edge.sc, div_le_iff₀ hw]
    linarith)
  have e : T.eg n P ν q = 0 := by rw [eg, Adj.g_eq, h1, sub_self, mul_zero]
  refine ⟨e, fun j ↦ ⟨?_, ?_⟩⟩
  · rw [ep, Adj.p, h3, h4]
    simp
  · rw [eu, Adj.u_eq, h2 j]
    change _ + (if j = 0 then 0 else 2 * ν * T.d * T.eg n P ν q) = 0
    rw [e]
    simp

/-- Outside of the middle the corrections of the two sides are the same, and their gradients are
constant. -/
lemma Dt.side (q : ℝ²) (hq : |q 1| < 4 * T.ε)
    (h : T.w₀ / 4 ≤ |q 0|) : T.eg n P 1 q = T.eg n P (-1) q ∧
    ∀ j, T.ep n P 1 j q = T.ep n P (-1) j q ∧ T.ev n P G 1 j q = T.ev n P G (-1) j q := by
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := .inl rfl
  have h2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := .inr rfl
  rcases le_abs.1 h with h | h
  · obtain ⟨a1, a2, a3⟩ := H.gg 1 h1 q hq h
    obtain ⟨b1, b2, b3⟩ := H.gg (-1) h2 q hq h
    refine ⟨by rw [a2, b2], fun j ↦ ⟨by rw [a1, b1], ?_⟩⟩
    rw [ev, ev, a1, b1, a3, b3]
    ring
  · obtain ⟨a1, a2⟩ := H.left h1 hq (by linarith)
    obtain ⟨b1, b2⟩ := H.left h2 hq (by linarith)
    refine ⟨by rw [a1, b1], fun j ↦ ⟨by rw [(a2 j).1, (b2 j).1], ?_⟩⟩
    rw [ev, ev, (a2 j).1, (b2 j).1, (a2 j).2, (b2 j).2]
    ring

lemma Dt.const {ν : ℝ} (hν : ν = 1 ∨ ν = -1) {q : ℝ²} (hq : |q 1| < 4 * T.ε) (h : T.w₀ / 4 < |q 0|)
    (j : Fin 2) : T.ep n P ν j =ᶠ[𝓝 q] fun _ ↦ T.ep n P ν j q := by
  have h1 : ∀ᶠ z : ℝ² in 𝓝 q, |z 1| < 4 * T.ε :=
    ((co 1).continuous.abs.continuousAt (x := q)).eventually (gt_mem_nhds hq)
  rcases lt_abs.1 h with h | h
  · have h2 : ∀ᶠ z : ℝ² in 𝓝 q, T.w₀ / 4 < z 0 :=
      ((co 0).continuous.continuousAt (x := q)).eventually (lt_mem_nhds h)
    filter_upwards [h1, h2] with z z1 z2
    rw [(H.gg ν hν z z1 z2.le).1, (H.gg ν hν q hq h.le).1]
  · have h2 : ∀ᶠ z : ℝ² in 𝓝 q, z 0 < -(T.w₀ / 4) := ((co 0).continuous.continuousAt
        (x := q)).eventually (gt_mem_nhds (by change q 0 < _; linarith))
    filter_upwards [h1, h2] with z z1 z2
    rw [((H.left hν z1 z2.le).2 j).1, ((H.left hν hq (by linarith)).2 j).1]

end

/-! ### The middle tooth -/

/-- The end of the middle tooth. -/
lemma mid_xb (hT : (T.tooth (mid n)).Sm) (h : Row T n c C A K G V) {q : ℝ²}
    (hX : |q 0 / T.w₀| ≤ 1 / 4) : T.ε / 2 ≤ (T.tooth (mid n)).xb (T.shi (mid n) q) ∧
    (T.tooth (mid n)).xb (T.shi (mid n) q) ≤ 2 * T.ε := by
  have hε := T.hε
  obtain ⟨e1, e2⟩ := mid_eq (T := T) (n := n) q
  have h1 : |(T.tooth (mid n)).X (T.shi (mid n) q)| ≤ 1 / 4 := by
    change |T.Xi (mid n) q| ≤ _; rwa [e1]
  constructor
  · have h2 := (ωb_pos hT (X := (T.tooth (mid n)).X (T.shi (mid n) q)) (by linarith)).1
    change T.ε / 2 ≤ T.ε * _
    nlinarith
  · by_contra hlt
    obtain ⟨p, hp⟩ : ∃ p : ℝ², p = !₂[q 0, 2 * T.ε] := ⟨_, rfl⟩
    have p0 : p 0 = q 0 := by rw [hp]; rfl
    have p1 : p 1 = 2 * T.ε := by rw [hp]; rfl
    obtain ⟨f1, f2⟩ := mid_eq (T := T) (n := n) p
    have hx : (T.tooth (mid n)).X (T.shi (mid n) p) = (T.tooth (mid n)).X (T.shi (mid n) q) := by
      change T.Xi _ _ = T.Xi _ _
      rw [f1, e1, p0]
    have h3 : p ∈ T.Ωr n := ⟨mid n, by rw [hx]; linarith, by
      rw [xb, hx, f2, p1, abs_of_pos (by positivity)]
      exact not_le.1 hlt⟩
    have h4 := (h.bdd p h3).2
    rw [p1, abs_of_pos (by positivity)] at h4
    exact lt_irrefl _ h4

/-- `β` in the middle of the tooth. -/
lemma mid_β {q : ℝ²} (hX : |q 0 / T.w₀| ≤ 1 / 4) :
    T.l * min (3 / 4) (((T.tooth (mid n)).xb (T.shi (mid n) q) - |q 1|) / T.w₀) ≤ T.βr n q := by
  obtain ⟨e1, e2⟩ := mid_eq (T := T) (n := n) q
  rw [βr_eq (i := mid n) (by rw [e1]; linarith)]
  change _ ≤ T.l * max (min (1 - |T.Xi (mid n) q|)
    (((T.tooth (mid n)).xb (T.shi (mid n) q) - |T.shi (mid n) q 1|) / T.w₀)) 0
  have hl := T.hl
  have e3 : T.shi (mid n) q 1 = q 1 := by rw [e2]
  rw [e1, e3]
  gcongr
  exact (min_le_min_right _ (by linarith)).trans (le_max_left _ _)

lemma mid_mem {q : ℝ²} (hX : |q 0 / T.w₀| ≤ 1 / 4)
    (h : |q 1| < (T.tooth (mid n)).xb (T.shi (mid n) q)) : q ∈ T.Ωr n := by
  obtain ⟨e1, e2⟩ := mid_eq (T := T) (n := n) q
  refine ⟨mid n, ?_, ?_⟩
  · change |T.Xi (mid n) q| < 1
    rw [e1]
    linarith
  · rw [e2] at h ⊢
    exact h

/-- The row and the unperturbed strip are close in the middle. -/
lemma gapR (H : Dt T n P S μ a a' m) (hT : (T.tooth (mid n)).Sm)
    (h : Row T n c C A K G V) (hK : 0 ≤ K) (hw4 : T.w₀ ≤ 1 / (4 * k.Λ)) {ν : ℝ}
    (hν : ν = 1 ∨ ν = -1) {q : ℝ²} (hX : |q 0 / T.w₀| ≤ 1 / 4) (hq : |q 1| < 4 * T.ε) :
    |G q - T.eF n ν q| ≤ (K + N k n) * |q 1 - ν * (T.tooth (mid n)).xb (T.shi (mid n) q)| := by
  have hw := T.w₀_pos
  have hε := T.hε
  obtain ⟨x1, x2⟩ := mid_xb hT h hX
  obtain ⟨x, hx⟩ : ∃ x, x = (T.tooth (mid n)).xb (T.shi (mid n) q) := ⟨_, rfl⟩
  rw [← hx] at x1 x2 ⊢
  have hx0 : |q 0| ≤ T.w₀ / 4 := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw] at hX
    linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ², p = !₂[q 0, ν * x] := ⟨_, rfl⟩
  have p0 : p 0 = q 0 := by rw [hp]; rfl
  have p1 : p 1 = ν * x := by rw [hp]; rfl
  have hνx : ν * (ν * x) = x := by rcases hν with rfl | rfl <;> ring
  have p1' : |p 1| = x := by rw [p1, abs_mul, pm hν, one_mul, abs_of_pos (by linarith)]
  obtain ⟨e1, e2⟩ := mid_eq (T := T) (n := n) q
  obtain ⟨f1, f2⟩ := mid_eq (T := T) (n := n) p
  have h0 : G p = T.eF n ν p :=
    (h.ref_near hν (by rw [p0]; linarith) (by rw [p1, hνx]; linarith)).1 (by
    rw [p1', hx, e2, xb, xb]
    refine le_of_eq (congrArg (fun X ↦ T.ε * (T.tooth (mid n)).ωb X) ?_)
    change p 0 / T.w₀ = q 0 / T.w₀
    rw [p0])
  have hbox : ∀ z ∈ segment ℝ p q, |z 0| ≤ 1 / (4 * k.Λ) ∧ |z 1| < 4 * T.ε := fun z hz ↦ by
    have := (convex_box T.w₀ (4 * T.ε)).segment_subset (x := p) (y := q)
        ⟨by rw [p0]; linarith, by rw [p1']; linarith⟩ ⟨by linarith, hq⟩ hz
    exact ⟨this.1.le.trans hw4, this.2⟩
  have h1 := lp_segment fun z hz ↦ ((h.lip z (hbox z hz).1).1.sub (H.ref hν (hbox z hz).2).2)
  rw [h0, sub_self, sub_zero] at h1
  refine h1.trans ?_
  have := N_pos k n
  gcongr
  have := dist_vert q (ν * x)
  rwa [← hp] at this

/-- **The second-order agreement** in terms of `β`. -/
lemma gap (H : Dt T n P S μ a a' m) (hT : (T.tooth (mid n)).Sm) (h : Row T n c C A K G V)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hw4 : T.w₀ ≤ 1 / (4 * k.Λ)) {ν : ℝ} (hν : ν = 1 ∨ ν = -1)
    {q : ℝ²} (hX : |q 0 / T.w₀| ≤ 1 / 4) (hy : 0 ≤ ν * q 1) (hq : q ∈ T.Ωr n) :
    |G q - T.eF n ν q| ≤ (16 * A + 4 * (K + N k n)) * (T.ε / T.l ^ 2) * T.βr n q ^ 2 := by
  have hw := T.w₀_pos
  have hε := T.hε
  have hl := T.hl
  have hl1 := T.hl1
  have hN := N_pos k n
  have hR : 0 ≤ K + N k n := by linarith
  obtain ⟨x1, x2⟩ := mid_xb hT h hX
  have hr := (h.ref_near hν (q := q) (by linarith) hy).2
  have hg := gapR H hT h hK hw4 hν hX (by linarith [(h.bdd q hq).2])
  have hβ := mid_β (n := n) hX
  obtain ⟨e1, e2⟩ := mid_eq (T := T) (n := n) q
  have ha : ν * q 1 = |q 1| := by
    rw [← abs_of_nonneg hy, abs_mul, pm hν, one_mul]
  have hlt : |q 1| < (T.tooth (mid n)).xb (T.shi (mid n) q) := by
    obtain ⟨i, hi1, hi2⟩ := hq
    by_cases him : i = mid n
    · subst him
      rwa [show T.shi (mid n) q 1 = q 1 by rw [e2]] at hi2
    · exfalso
      have h1 : |T.Xi i q| < 1 := hi1
      obtain ⟨h2, h3⟩ := abs_lt.1 h1
      rcases Xi_other (by rw [e1]; linarith : |T.Xi (mid n) q| ≤ 1) him with h4 | h4 <;>
        linarith [h4.2]
  rw [e2] at hβ hg hlt x1 x2
  obtain ⟨x, hx⟩ : ∃ x, x = (T.tooth (mid n)).xb q := ⟨_, rfl⟩
  rw [← hx] at hβ hg hlt x1 x2 hr
  obtain ⟨b, hb⟩ : ∃ b, b = T.βr n q := ⟨_, rfl⟩
  rw [← hb] at hβ ⊢
  have hm : 0 < x - |q 1| := by linarith
  rcases lt_or_ge (x - |q 1|) (3 * T.w₀) with h3 | h3
  · have h4 : T.l * ((x - |q 1|) / (4 * T.w₀)) ≤ b := by
      refine le_trans ?_ hβ
      gcongr
      refine le_min ?_ ?_
      · rw [div_le_iff₀ (by positivity)]
        linarith
      · gcongr
        linarith
    have h5 : (T.l * ((x - |q 1|) / (4 * T.w₀))) ^ 2 ≤ b ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    have h6 : T.ε ≤ T.ε / T.l ^ 2 := le_div_self hε.le (by positivity) (pow_le_one₀ hl.le hl1)
    calc |G q - T.eF n ν q| ≤ A * (T.l / T.w₀) * (x - |q 1|) ^ 2 := hr hlt h3
      _ = 16 * A * T.ε * (T.l * ((x - |q 1|) / (4 * T.w₀))) ^ 2 := by rw [w₀]; field_simp; norm_num
      _ ≤ 16 * A * (T.ε / T.l ^ 2) * b ^ 2 := by gcongr
      _ ≤ (16 * A + 4 * (K + N k n)) * (T.ε / T.l ^ 2) * b ^ 2 := by gcongr; linarith
  · have h4 : T.l * (3 / 4) ≤ b := by
      refine le_trans ?_ hβ
      gcongr
      refine le_min le_rfl ?_
      rw [le_div_iff₀ hw]
      linarith
    have h5 : (T.l * (3 / 4)) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    have h7 : |q 1 - ν * x| ≤ 2 * T.ε := by
      have e : q 1 - ν * x = ν * (|q 1| - x) := by rw [← ha]; rcases hν with rfl | rfl <;> ring
      rw [e, abs_mul, pm hν, one_mul, abs_sub_comm, abs_of_pos hm]
      linarith [abs_nonneg (q 1)]
    calc |G q - T.eF n ν q| ≤ (K + N k n) * (2 * T.ε) := hg.trans (by gcongr)
      _ ≤ 4 * (K + N k n) * (T.ε / T.l ^ 2) * (T.l * (3 / 4)) ^ 2 := by
        have : 4 * (K + N k n) * (T.ε / T.l ^ 2) * (T.l * (3 / 4)) ^ 2 =
            9 / 4 * ((K + N k n) * T.ε) := by field_simp; norm_num
        rw [this]
        have : 0 ≤ (K + N k n) * T.ε := by positivity
        linarith
      _ ≤ (16 * A + 4 * (K + N k n)) * (T.ε / T.l ^ 2) * b ^ 2 := by gcongr; linarith

end Th

end Confinement
