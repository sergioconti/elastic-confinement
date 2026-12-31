/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Transport

/-!
# The cap with the strips attached

[CM], Section 6.2: the row of teeth of `Th.row` is changed so that, for `|y| ≥ 2 ε`, it is the
perturbed strip of Lemma 6.2 on both sides of the crease (`Th.transport`). The estimates in the
teeth are the same as before, with other constants.
-/

open Set MeasureTheory Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Bx

lemma Adj.diffZ {n : ℕ} {d ν σ w l : ℝ} {P : Six.Par} {S μ r : ℝ} (hw : 0 < w) (H : Sd.Hy S μ r P)
    {q : ℝ²} (hq : |q 1| < w * r) (j : Fin 2) : DifferentiableAt ℝ (Edge.Z n d ν σ w l P j) q := by
  have hq' := mem_sc hw hq
  have h1 : DifferentiableAt ℝ (Edge.W n w l P j) q :=
    ((hasFDerivAt_scale (Sd.hasW (n := n) H hq' j)).const_mul (w * l ^ 2)).differentiableAt
  have h2 : DifferentiableAt ℝ (Edge.F n σ w l P) q :=
    ((hasFDerivAt_scale (Sd.hasF (n := n) H hq').2).const_mul (σ * (w * l))).differentiableAt
  have h3 : DifferentiableAt ℝ
      (fun z : ℝ² ↦ if j = 0 then 0 else 2 * ν * d * Edge.F n σ w l P z + d ^ 2 * z 1) q := by
    split_ifs
    · exact differentiableAt_const _
    · exact (h2.const_mul _).add ((hasFDerivAt_co 1 q).differentiableAt.const_mul _)
  exact h1.add h3

namespace Th

variable {k : Cst} {T : Th k} {n : ℕ} {c C A K : ℝ} {P : ℝ → Six.Par} {G : ℝ² → ℝ}
  {V : Fin 2 → ℝ² → ℝ} {S μ : ℝ} {a : Fin 2 → ℝ} {a' : ℝ} {m : Fin 2 → ℝ² → ℝ}

/-- **The row of teeth with the strips attached.** The gauge change on the right is
`a₀ x + a₁ y + a'` for the scalar. -/
structure TRow (T : Th k) (n : ℕ) (P : ℝ → Six.Par) (a : Fin 2 → ℝ) (a' : ℝ) (m : Fin 2 → ℝ² → ℝ)
    (c C A K : ℝ) (G : ℝ² → ℝ) (V : Fin 2 → ℝ² → ℝ) : Prop where
  /-- the strips of Lemma 6.2 on both sides of the crease -/
  side : ∀ ν : ℝ, ν = 1 ∨ ν = -1 → ∀ q : ℝ², |q 0| ≤ 1 / (4 * k.Λ) → 2 * T.ε ≤ ν * q 1 →
    G q = Edge.G n T.d ν T.σ T.w₀ T.l (P ν) q ∧ ∀ j, V j q = Edge.Z n T.d ν T.σ T.w₀ T.l (P ν) j q
  /-- the crease on the left and on the right -/
  left :
    ∀ q : ℝ², |q 1| < 4 * T.ε → q 0 ≤ -((2 * n + 1) * T.w₀) → G q = T.H q ∧ ∀ j, V j q = T.Z j q
  right : ∀ q : ℝ², |q 1| < 4 * T.ε → (2 * n + 1) * T.w₀ ≤ q 0 → G q = T.H q + (a 0 * q 0 +
    a 1 * q 1 + a') ∧ ∀ j, V j q = T.Z j q + T.stp (2 * n + 1) j + 2 * a j * T.H q + m j q
  bdd : ∀ q ∈ T.Ωr n, |q 0| < (2 * n + 1) * T.w₀ ∧ |q 1| < 2 * T.ε
  lip : ∀ q : ℝ², |q 0| ≤ 1 / (4 * k.Λ) → |q 1| < 4 * T.ε → Lp K G q ∧ ∀ j, Lp K (V j) q
  β_lip : ∀ q q', |T.βr n q - T.βr n q'| ≤ A / T.ε * ‖q - q'‖
  /-- the second derivatives of the scalar, also outside of the teeth -/
  hess : ∀ q : ℝ², |q 0| ≤ 1 / (4 * k.Λ) → |q 1| < 4 * T.ε →
    (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ G z) ∧ Lp (A / T.ε) (fderiv ℝ G) q
  defect : ∀ᵐ q, q ∈ T.Ωr n →
    ∀ d : ℝ², c * T.βr n q ^ 2 * ‖d‖ ^ 2 ≤ qs G V q d ∧ qs G V q d ≤ C * T.βr n q ^ 2 * ‖d‖ ^ 2
  exact : ∀ᵐ q : ℝ², |q 0| < 1 / (4 * k.Λ) → |q 1| < 4 * T.ε → q ∉ T.Ωr n → ∀ d, qs G V q d = 0

/-- The constant for the correction of the vector. -/
noncomputable def Lv (k : Cst) (n : ℕ) (K : ℝ) : ℝ := (5 + 6 * k.D + 14 * (K + N k n)) * Adj.M n

lemma Lv_ge (hK : 0 ≤ K) : 5 * Adj.M n ≤ Lv k n K ∧ 0 < Lv k n K := by
  have hM := (Adj.M_ge n).1
  have hN := N_pos k n
  have hD := k.hD
  have : 5 * Adj.M n ≤ Lv k n K := by
    rw [Lv]
    gcongr
    linarith
  exact ⟨this, by linarith⟩

/-- The standing assumptions. -/
structure St (T : Th k) (n : ℕ) (P : ℝ → Six.Par) (S μ : ℝ) (a : Fin 2 → ℝ) (a' : ℝ)
    (m : Fin 2 → ℝ² → ℝ) (c C A K : ℝ) (G : ℝ² → ℝ) (V : Fin 2 → ℝ² → ℝ) : Prop where
  H : Dt T n P S μ a a' m
  hT : (T.tooth (mid n)).Sm
  h : Row T n c C A K G V
  hK : 0 ≤ K
  hA : 0 ≤ A
  hw : (2 * n + 1) * T.w₀ < 1 / (4 * k.Λ)
  hl : T.l ≤ 1 / 3
  hε : T.ε ≤ 1

section

variable (X : St T n P S μ a a' m c C A K G V)
include X

lemma St.w4 : T.w₀ < 1 / (4 * k.Λ) := by
  have := T.w₀_pos
  have : 0 ≤ (n : ℝ) * T.w₀ := by positivity
  linarith [X.hw]

/-- The correction of the vector is Lipschitz with a small constant. -/
lemma St.ev_lp {ν : ℝ} (hν : ν = 1 ∨ ν = -1) (j : Fin 2) {q : ℝ²} (hq0 : |q 0| ≤ 1 / (4 * k.Λ))
    (hq : |q 1| < 4 * T.ε) : Lp (Lv k n K * T.ε) (T.ev n P G ν j) q := by
  have hw := T.w₀_pos
  have hε := T.hε
  have hK := X.hK
  have hM := (Adj.M_ge n).1
  have hN := N_pos k n
  have hD := k.hD
  obtain ⟨-, b2, b3⟩ := X.H.bounds hν hq
  obtain ⟨p1, p2⟩ := b2 j
  have hGF := (X.h.lip q hq0).1.sub (X.H.ref hν hq).2
  have hR : 0 ≤ K + N k n := by linarith
  have key : Lp ((2 + 14 * (K + N k n)) * Adj.M n * T.ε)
      (fun z ↦ 2 * ((G z - T.eF n ν z) * T.ep n P ν j z)) q := by
    rcases le_or_gt |q 0| (T.w₀ / 4) with h | h
    · have hX : |q 0 / T.w₀| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
        linarith
      have g1 := gapR X.H X.hT X.h hK X.w4.le hν hX hq
      obtain ⟨x1, x2⟩ := mid_xb X.hT X.h hX
      have g2 : |G q - T.eF n ν q| ≤ (K + N k n) * (6 * T.ε) := g1.trans (by
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, pm hν, one_mul,
          abs_of_pos (by linarith : 0 < (T.tooth (mid n)).xb (T.shi (mid n) q))]
        linarith)
      refine ((Lp.smul hGF p2 (by linarith) hR g2 p1 (by positivity : 0 < Adj.M n * T.ε)).cmul
        2).mono (le_of_eq ?_)
      rw [abs_two]
      ring
    · refine (hGF.cmul (2 * T.ep n P ν j q)).mono ?_ |>.congr ?_
      · rw [abs_mul, abs_two]
        calc _ ≤ 2 * (Adj.M n * T.ε) * (K + N k n) := by gcongr
          _ ≤ _ := by
            have : 0 ≤ (2 + 12 * (K + N k n)) * Adj.M n * T.ε := by positivity
            linarith
      · filter_upwards [X.H.const hν hq h j] with z hz
        rw [hz]
        ring
  refine (((b3 j).add key).mono (le_of_eq (by rw [Lv]; ring))).congr (.of_forall fun z ↦ ?_)
  rw [ev]
  ring

lemma St.small (q : ℝ²) (hq : |q 1| < 4 * T.ε) :
    |T.eg n P 1 q - T.eg n P (-1) q| ≤ 6 * Adj.M n * T.ε * T.w₀ ∧
    ∀ j, |T.ev n P G 1 j q - T.ev n P G (-1) j q| ≤ 2 * (Lv k n K * T.ε) * T.w₀ := by
  have hε := T.hε
  have hM := (Adj.M_ge n).1
  have hL := (Lv_ge (k := k) (n := n) X.hK).2
  constructor
  · exact mid_small (by positivity) T.w₀_pos X.w4
        (fun z hz ↦ ((X.H.bounds (.inl rfl) hz.2).1.sub (X.H.bounds (.inr rfl) hz.2).1).mono
        (le_of_eq (by ring))) (fun z hz h ↦ sub_eq_zero.2 (X.H.side (G := G) z hz h).1) hq
  · exact fun j ↦ mid_small (by positivity) T.w₀_pos X.w4
      (fun z hz ↦ ((X.ev_lp (.inl rfl) j hz.1.le hz.2).sub (X.ev_lp (.inr rfl) j hz.1.le hz.2)).mono
      (le_of_eq (by ring))) (fun z hz h ↦ sub_eq_zero.2 ((X.H.side z hz h).2 j).2) hq

omit X in
lemma w_le : T.w₀ ≤ T.ε := by
  have := T.hε
  rw [w₀]
  exact mul_le_of_le_one_right this.le T.hl1

/-- The change of the pair is Lipschitz with a small constant. -/
lemma St.diff_lp {q : ℝ²} (hq0 : |q 0| ≤ 1 / (4 * k.Λ)) (hq : |q 1| < 4 * T.ε) :
    Lp (12 * Lv k n K * T.ε) (fun z ↦ T.tG n P G z - G z) q ∧
    ∀ j, Lp (12 * Lv k n K * T.ε) (fun z ↦ T.tV n P G V j z - V j z) q := by
  have hε := T.hε
  have hε1 := X.hε
  have hM := (Adj.M_ge n).1
  obtain ⟨hL5, hL⟩ := Lv_ge (k := k) (n := n) X.hK
  obtain ⟨s1, s2⟩ := X.small q hq
  have hw := T.w₀_pos
  have hwε : T.w₀ ≤ T.ε := w_le
  constructor
  · refine ((blend_lp hε (L := 3 * Adj.M n * T.ε) (by positivity) (X.H.bounds (.inl rfl) hq).1
        (X.H.bounds (.inr rfl) hq).1 (s1.trans ?_)).mono ?_).congr
        (.of_forall fun z ↦ by simp only [tG]; ring)
    · calc 6 * Adj.M n * T.ε * T.w₀ ≤ 6 * Adj.M n * T.ε * T.ε := by gcongr
        _ = _ := by ring
    · calc 12 * (3 * Adj.M n * T.ε) = 12 * (3 * Adj.M n) * T.ε := by ring
        _ ≤ _ := by gcongr; linarith
  · refine fun j ↦ ((blend_lp hε (L := Lv k n K * T.ε) (by positivity) (X.ev_lp (.inl rfl) j hq0 hq)
        (X.ev_lp (.inr rfl) j hq0 hq) ((s2 j).trans ?_)).mono (le_of_eq (by ring))).congr
        (.of_forall fun z ↦ by simp only [tV]; ring)
    gcongr

/-- Outside of `|x| ≤ w₀ / 4`, `|y| ≤ ε / 4` only one of the corrections is active. -/
lemma St.loc {q : ℝ²} (hq : |q 1| < 4 * T.ε) (h : T.w₀ / 4 < |q 0| ∨ T.ε / 4 < |q 1|) :
    ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧ 0 ≤ ν * q 1 ∧ (∀ᶠ z in 𝓝 q, T.tG n P G z = G z + T.eg n P ν z) ∧
    ∀ᶠ z in 𝓝 q, ∀ j, T.tV n P G V j z = V j z + T.ev n P G ν j z := by
  have hε := T.hε
  obtain ⟨ν, hν, h0⟩ : ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧ 0 ≤ ν * q 1 := by
    rcases le_total 0 (q 1) with h | h
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have ha : |q 1| = ν * q 1 := by rw [← abs_of_nonneg h0, abs_mul, pm hν, one_mul]
  have hev : ∀ᶠ z : ℝ² in 𝓝 q, T.ε / 4 ≤ ν * z 1 ∨
      (T.eg n P 1 z = T.eg n P (-1) z ∧ ∀ j, T.ev n P G 1 j z = T.ev n P G (-1) j z) := by
    rcases h with h | h
    · have h1 : ∀ᶠ z : ℝ² in 𝓝 q, |z 1| < 4 * T.ε :=
        ((co 1).continuous.abs.continuousAt (x := q)).eventually (gt_mem_nhds hq)
      have h2 : ∀ᶠ z : ℝ² in 𝓝 q, T.w₀ / 4 < |z 0| :=
        ((co 0).continuous.abs.continuousAt (x := q)).eventually (lt_mem_nhds h)
      filter_upwards [h1, h2] with z z1 z2
      obtain ⟨a1, a2⟩ := X.H.side (G := G) z z1 z2.le
      exact .inr ⟨a1, fun j ↦ (a2 j).2⟩
    · rw [ha] at h
      have h1 : ∀ᶠ z : ℝ² in 𝓝 q, T.ε / 4 < ν * z 1 :=
        ((continuous_const.mul (co 1).continuous).continuousAt (x := q)
          (f := fun z : ℝ² ↦ ν * z 1)).eventually (lt_mem_nhds h)
      filter_upwards [h1] with z z1 using .inl z1.le
  have e : ∀ f : ℝ → ℝ, (if ν = 1 then f 1 else f (-1)) = f ν := fun f ↦ by
    rcases hν with rfl | rfl
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right (by norm_num)]
  refine ⟨ν, hν, h0, ?_, ?_⟩
  · filter_upwards [hev] with z hz
    rw [tG, blend_eq (f₁ := T.eg n P 1) (f₂ := T.eg n P (-1)) hε hν (hz.imp id And.left),
        e fun s ↦ T.eg n P s z]
  · filter_upwards [hev] with z hz j
    rw [tV, blend_eq (f₁ := T.ev n P G 1 j) (f₂ := T.ev n P G (-1) j) hε hν
        (hz.imp id fun h ↦ h.2 j), e fun s ↦ T.ev n P G s j z]

/-- **The defect outside of the middle.** -/
lemma St.defect_eq {q : ℝ²} (hq : |q 1| < 4 * T.ε)
    (hG : DifferentiableAt ℝ G q) (hV : ∀ j, DifferentiableAt ℝ (V j) q)
    (hp : ∀ ν, ν = 1 ∨ ν = -1 → ∀ j, DifferentiableAt ℝ (T.ep n P ν j) q)
    (h : T.w₀ / 4 < |q 0| ∨ T.ε / 4 < |q 1|) : ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧ 0 ≤ ν * q 1 ∧
    ∀ d, qs (T.tG n P G) (T.tV n P G V) q d = qs G V q d + 2 * (G q - T.eF n ν q) *
    (fderiv ℝ (T.ep n P ν 0) q d * d 0 + fderiv ℝ (T.ep n P ν 1) q d * d 1) := by
  have hw := T.w₀_pos
  obtain ⟨ν, hν, h0, e1, e2⟩ := X.loc hq h
  refine ⟨ν, hν, h0, fun d ↦ ?_⟩
  have hq' : |q 1| < T.w₀ * (4 / T.l) := by rwa [w_r]
  have hy := X.H.hy ν hν
  have hν2 : ν ^ 2 = 1 := by rcases hν with rfl | rfl <;> norm_num
  have hσ2 : T.σ ^ 2 = 1 := by rcases T.hσ with h | h <;> rw [h] <;> norm_num
  have key := Adj.transport (d := d) hG (X.H.ref hν hq).1 hV
      (fun j ↦ Adj.diffZ (n := n) (d := T.d) (ν := ν) (σ := T.σ) (l := T.l) hw hy.zero hq' j)
      (fun j ↦ Adj.diffZ (n := n) (d := T.d) (ν := ν) (σ := T.σ) (l := T.l) hw hy hq' j)
      (hp ν hν) (X.H.hasG hν hq) (Edge.exact hν2 hσ2 hw hy.zero.dens hy.zero.ord hq' d)
      (Edge.exact hν2 hσ2 hw hy.dens hy.ord hq' d)
  rw [← key]
  refine qs_congr e1 (fun j ↦ ?_) d
  filter_upwards [e2] with z hz
  rw [hz j, ev]
  change _ = V j z + T.eu n P ν j z + _
  ring

/-- Almost every point is good. -/
lemma St.good : ∀ᵐ q : ℝ², |q 0| < 1 / (4 * k.Λ) → |q 1| < 4 * T.ε →
    DifferentiableAt ℝ G q ∧ (∀ j, DifferentiableAt ℝ (V j) q) ∧
    ∀ ν, ν = 1 ∨ ν = -1 → ∀ j, DifferentiableAt ℝ (T.ep n P ν j) q := by
  have ho := isOpen_box (1 / (4 * k.Λ)) (4 * T.ε)
  have hc := convex_box (1 / (4 * k.Λ)) (4 * T.ε)
  have h1 := ae_diff_of_lp ho hc fun q hq ↦ (X.h.lip q hq.1.le).1
  have h2 := ae_all_iff.2 fun j ↦ ae_diff_of_lp ho hc fun q hq ↦ (X.h.lip q hq.1.le).2 j
  have h3 :=
    ae_all_iff.2 fun j ↦ ae_diff_of_lp ho hc fun q hq ↦ ((X.H.bounds (.inl rfl) hq.2).2.1 j).2
  have h4 :=
    ae_all_iff.2 fun j ↦ ae_diff_of_lp ho hc fun q hq ↦ ((X.H.bounds (.inr rfl) hq.2).2.1 j).2
  filter_upwards [h1, h2, h3, h4] with q a1 a2 a3 a4 q0 q1
  refine ⟨a1 ⟨q0, q1⟩, fun j ↦ a2 j ⟨q0, q1⟩, ?_⟩
  rintro ν (rfl | rfl) j
  · exact a3 j ⟨q0, q1⟩
  · exact a4 j ⟨q0, q1⟩

/-- **The defect in the teeth.** -/
lemma St.change {δ : ℝ} (hδ : T.ε / T.l ^ 2 ≤ δ)
    (hδ1 : 4 * Adj.M n * (16 * A + 4 * (K + N k n)) * δ ≤ c / 2)
    (hδ2 : 2 * ((2 + 2 * K + 12 * Lv k n K) * (12 * Lv k n K)) * δ ≤ c / 2) {q : ℝ²}
    (hq : q ∈ T.Ωr n) (hG : DifferentiableAt ℝ G q) (hV : ∀ j, DifferentiableAt ℝ (V j) q)
    (hp : ∀ ν, ν = 1 ∨ ν = -1 → ∀ j, DifferentiableAt ℝ (T.ep n P ν j) q) (d : ℝ²) :
    |qs (T.tG n P G) (T.tV n P G V) q d - qs G V q d| ≤ c / 2 * T.βr n q ^ 2 * ‖d‖ ^ 2 := by
  have hw := T.w₀_pos
  have hε := T.hε
  have hl := T.hl
  have hK := X.hK
  have hA := X.hA
  have hM := (Adj.M_ge n).1
  have hN := N_pos k n
  have hL := (Lv_ge (k := k) (n := n) hK).2
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hc : 0 ≤ c / 2 := le_trans (by positivity) hδ1
  obtain ⟨b1, b2⟩ := X.h.bdd q hq
  have hq1 : |q 1| < 4 * T.ε := by linarith
  have hq0 : |q 0| ≤ 1 / (4 * k.Λ) := (b1.trans X.hw).le
  have hX : |q 0| ≤ T.w₀ / 4 → |q 0 / T.w₀| ≤ 1 / 4 := fun h ↦ by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    linarith
  by_cases h : T.w₀ / 4 < |q 0| ∨ T.ε / 4 < |q 1|
  · obtain ⟨ν, hν, h0, e⟩ := X.defect_eq hq1 hG hV hp h
    rw [e d, add_sub_cancel_left]
    by_cases hx : T.w₀ / 4 < |q 0|
    · have z : ∀ j, fderiv ℝ (T.ep n P ν j) q = 0 :=
        fun j ↦ by rw [(X.H.const hν hq1 hx j).fderiv_eq, fderiv_const_apply]
      rw [z, z]
      simp only [zero_apply, zero_mul, add_zero, mul_zero, abs_zero]
      positivity
    · have g := gap X.H X.hT X.h hK hA X.w4.le hν (hX (not_lt.1 hx)) h0 hq
      have pd : ∀ j, |fderiv ℝ (T.ep n P ν j) q d * d j| ≤ Adj.M n * ‖d‖ ^ 2 := fun j ↦ by
        have := (fderiv ℝ (T.ep n P ν j) q).le_of_opNorm_le
            (fderiv_le_of_lp (by linarith) ((X.H.bounds hν hq1).2.1 j).2) d
        rw [abs_mul]
        calc
          _ ≤ Adj.M n * ‖d‖ * ‖d‖ := mul_le_mul this (coord_le' d j) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have pd2 := (abs_add_le _ _).trans (add_le_add (pd 0) (pd 1))
      rw [abs_mul, abs_mul, abs_two]
      calc
        _ ≤ 2 * ((16 * A + 4 * (K + N k n)) * (T.ε / T.l ^ 2) * T.βr n q ^ 2) *
            (Adj.M n * ‖d‖ ^ 2 + Adj.M n * ‖d‖ ^ 2) := by gcongr
        _ ≤ 2 * ((16 * A + 4 * (K + N k n)) * δ * T.βr n q ^ 2) *
            (Adj.M n * ‖d‖ ^ 2 + Adj.M n * ‖d‖ ^ 2) := by gcongr
        _ = 4 * Adj.M n * (16 * A + 4 * (K + N k n)) * δ * (T.βr n q ^ 2 * ‖d‖ ^ 2) := by ring
        _ ≤ c / 2 * (T.βr n q ^ 2 * ‖d‖ ^ 2) := by gcongr
        _ = _ := by ring
  · push Not at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨x1, x2⟩ := mid_xb X.hT X.h (hX h1)
    have hβ := mid_β (n := n) (hX h1)
    have hβ' : T.l * (3 / 4) ≤ T.βr n q := by
      refine le_trans ?_ hβ
      gcongr
      refine le_min le_rfl ?_
      rw [le_div_iff₀ hw, w₀]
      have : T.ε * T.l ≤ T.ε * (1 / 3) := mul_le_mul_of_nonneg_left X.hl hε.le
      linarith
    obtain ⟨d1, d2⟩ := X.diff_lp hq0 hq1
    have hc1 := (hasFDerivAt_cf (ε := T.ε) q).differentiableAt
    have hg := fun ν hν ↦ (X.H.hasG (ν := ν) hν hq1).differentiableAt
    have hq' : |q 1| < T.w₀ * (4 / T.l) := by rwa [w_r]
    have hv : ∀ ν, ν = 1 ∨ ν = -1 → ∀ j, DifferentiableAt ℝ (T.ev n P G ν j) q := fun ν hν j ↦
      ((Adj.diffZ hw (X.H.hy ν hν) hq' j).sub (Adj.diffZ hw (X.H.hy ν hν).zero hq' j)).add
        (((hG.sub (X.H.ref hν hq1).1).const_mul 2).mul (hp ν hν j))
    have p1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := .inl rfl
    have p2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := .inr rfl
    have hE : 0 ≤ 12 * Lv k n K * T.ε := by positivity
    have key := qs_perturb hE hK hG (hG.add ((hg _ p2).add (hc1.mul ((hg _ p1).sub (hg _ p2))))) hV
        (fun j ↦ (hV j).add ((hv _ p2 j).add (hc1.mul ((hv _ p1 j).sub (hv _ p2 j)))))
        (X.h.lip q hq0).1 d1 d2 d
    refine key.trans ?_
    have hE1 : 12 * Lv k n K * T.ε ≤ 12 * Lv k n K * 1 := by have := X.hε; gcongr
    have s1 : (T.l * (3 / 4)) ^ 2 ≤ T.βr n q ^ 2 := pow_le_pow_left₀ (by positivity) hβ' 2
    have s2 : T.ε ≤ 2 * δ * T.βr n q ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hδ
      calc T.ε ≤ δ * T.l ^ 2 := hδ
        _ ≤ 2 * δ * (T.l * (3 / 4)) ^ 2 := by nlinarith [mul_nonneg hδ0 (sq_nonneg T.l)]
        _ ≤ _ := by gcongr
    calc (2 + 2 * K + 12 * Lv k n K * T.ε) * (12 * Lv k n K * T.ε) * ‖d‖ ^ 2
        ≤ (2 + 2 * K + 12 * Lv k n K) * (12 * Lv k n K * (2 * δ * T.βr n q ^ 2)) * ‖d‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ hE (by positivity)) (sq_nonneg _)
          · linarith
          · gcongr
      _ = 2 * ((2 + 2 * K + 12 * Lv k n K) * (12 * Lv k n K)) * δ * (T.βr n q ^ 2 * ‖d‖ ^ 2) := by
        ring
      _ ≤ c / 2 * (T.βr n q ^ 2 * ‖d‖ ^ 2) := by gcongr
      _ = _ := by ring

/-- **The second derivatives.** -/
lemma St.hess {q : ℝ²} (hq0 : |q 0| ≤ 1 / (4 * k.Λ))
    (hq1 : |q 1| < 4 * T.ε) : (∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (T.tG n P G) z) ∧
    Lp ((A + 433 * Adj.M n) / T.ε) (fderiv ℝ (T.tG n P G)) q := by
  have hw := T.w₀_pos
  have hε := T.hε
  have hε1 := X.hε
  have hM := (Adj.M_ge n).1
  have hwε : T.w₀ ≤ T.ε := w_le
  have p1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := .inl rfl
  have p2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := .inr rfl
  obtain ⟨h1, h2⟩ := X.h.hess q hq0
  have hev : ∀ᶠ z : ℝ² in 𝓝 q, |z 1| < 4 * T.ε :=
    ((co 1).continuous.abs.continuousAt (x := q)).eventually (gt_mem_nhds hq1)
  obtain ⟨B, hB⟩ : ∃ B : Fin 2 → ℝ² → ℝ,
      B = fun j z ↦ T.ep n P (-1) j z + cf T.ε z * (T.ep n P 1 j z - T.ep n P (-1) j z) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ :
      ∃ B' : ℝ² → ℝ, B' = fun z ↦ cf' T.ε z * (T.eg n P 1 z - T.eg n P (-1) z) := ⟨_, rfl⟩
  have hD : ∀ᶠ z in 𝓝 q, HasFDerivAt (T.tG n P G)
      (fderiv ℝ G z + (B 0 z • co 0 + (B 1 z • co 1 + B' z • co 1))) z := by
    filter_upwards [h1, hev] with z z1 z2
    have g1 := X.H.hasG p1 z2
    have g2 := X.H.hasG p2 z2
    refine (z1.hasFDerivAt.add (g2.add ((hasFDerivAt_cf (ε := T.ε) z).mul
        (g1.sub g2)))).congr_fderiv ?_
    rw [hB, hB']
    ext v
    simp
    ring
  refine ⟨hD.mono fun z hz ↦ hz.differentiableAt, ?_⟩
  have lB : ∀ j, Lp (12 * Adj.M n) (B j) q := fun j ↦ by
    obtain ⟨c1, c2⟩ := (X.H.bounds p1 hq1).2.1 j
    obtain ⟨c3, c4⟩ := (X.H.bounds p2 hq1).2.1 j
    rw [hB]
    exact blend_lp hε (by linarith) c2 c4 ((abs_sub _ _).trans (by linarith))
  have lB' : Lp (409 * Adj.M n) B' q := by
    have s1 : |T.eg n P 1 q - T.eg n P (-1) q| ≤ 6 * Adj.M n * T.ε ^ 2 :=
      (X.small q hq1).1.trans (by
      calc 6 * Adj.M n * T.ε * T.w₀ ≤ 6 * Adj.M n * T.ε * T.ε := by gcongr
        _ = _ := by ring)
    have := Lp.smul (cf_lp hε q).2 ((X.H.bounds p1 hq1).1.sub (X.H.bounds p2 hq1).1) (by positivity)
        (by positivity) (cf_mem hε q).2 s1 (by linarith : 0 < Adj.M n)
    rw [hB']
    refine this.mono (le_of_eq ?_)
    field_simp
    ring
  refine ((h2.add ((lp_smul_co (lB 0) 0).add ((lp_smul_co (lB 1) 1).add (lp_smul_co lB' 1)))).mono
    ?_).congr (hD.mono fun z hz ↦ hz.fderiv)
  have : 433 * Adj.M n ≤ 433 * Adj.M n / T.ε := le_div_self (by positivity) hε hε1
  rw [add_div]
  linarith

end

/-- **Transport of the strips to the cap**, [CM], Section 6.2. -/
theorem transport (k : Cst) (n : ℕ) {c C A K : ℝ} (hc : 0 < c)
    (hA : 0 < A) (hK : 0 < K) : ∃ δ K' : ℝ, 0 < δ ∧ 0 < K' ∧ ∀ T : Th k,
    T.z = 0 → T.l ≤ δ → T.ε / T.l ^ 3 ≤ δ → ∀ G V, Row T n c C A K G V → ∀ (P : ℝ → Six.Par)
    (S μ : ℝ) (a : Fin 2 → ℝ) (a' : ℝ) (m : Fin 2 → ℝ² → ℝ), Dt T n P S μ a a' m →
    TRow T n P a a' m (c / 2) (C + c / 2) K' K' (T.tG n P G) (T.tV n P G V) := by
  have hM := (Adj.M_ge n).1
  have hN := N_pos k n
  have hΛ := k.hΛ
  have hL := (Lv_ge (k := k) (n := n) hK.le).2
  have s1 : 0 < small (k.row n) := by linarith [small_ge (k.row n), (k.row n).hΛ]
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q, Q = 4 * Adj.M n * (16 * A + 4 * (K + N k n)) := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q, Q = 2 * ((2 + 2 * K + 12 * Lv k n K) * (12 * Lv k n K)) := ⟨_, rfl⟩
  have q1 : 0 < Q₁ := by rw [hQ₁]; positivity
  have q2 : 0 < Q₂ := by rw [hQ₂]; positivity
  refine ⟨min (1 / 3) (min (1 / (4 * small (k.row n)))
    (min (1 / (8 * k.Λ * (2 * n + 1))) (min (c / (2 * Q₁)) (c / (2 * Q₂))))), A + 433 * Adj.M n +
    (K + 12 * Lv k n K), by positivity, by positivity, fun T hz hl hδ G V h P S μ a a' m H ↦ ?_⟩
  simp only [le_min_iff] at hl hδ
  obtain ⟨d1, d2, d3, d4, d5⟩ := hδ
  have hl0 := T.hl
  have hl1 := T.hl1
  have hε := T.hε
  have hw := T.w₀_pos
  have e3 : T.ε ≤ T.ε / T.l ^ 3 := le_div_self hε.le (by positivity) (pow_le_one₀ hl0.le hl1)
  have e2 : T.ε / T.l ^ 2 ≤ T.ε / T.l ^ 3 :=
    div_le_div_of_nonneg_left hε.le (by positivity) (pow_le_pow_of_le_one hl0.le hl1 (by norm_num))
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  have X : St T n P S μ a a' m c C A K G V := by
    refine ⟨H, ?_, h, hK.le, hA.le, ?_, hl.1, by linarith⟩
    · rw [le_div_iff₀ (by positivity)] at d2
      change small (k.row n) * (T.ε / T.l ^ 3) ≤ 1 / 4
      linarith
    · have h1 : T.w₀ ≤ 1 / (8 * k.Λ * (2 * n + 1)) := (w_le.trans e3).trans d3
      calc (2 * n + 1) * T.w₀ ≤ (2 * n + 1) * (1 / (8 * k.Λ * (2 * n + 1))) := by gcongr
        _ = 1 / (4 * k.Λ) / 2 := by field_simp; norm_num
        _ < 1 / (4 * k.Λ) := half_lt_self (by positivity)
  have p1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := .inl rfl
  have p2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := .inr rfl
  have hwn : T.w₀ / 4 ≤ (2 * n + 1) * T.w₀ := by
    have : 0 ≤ (n : ℝ) * T.w₀ := by positivity
    linarith
  refine ⟨fun ν hν q hq hy ↦ ?_, fun q hq hx ↦ ?_, fun q hq hx ↦ ?_,
    h.bdd, fun q hq0 hq ↦ ?_, fun q q' ↦ (h.β_lip q q').trans ?_, fun q hq0 hq ↦ ?_, ?_, ?_⟩
  · obtain ⟨r1, r2⟩ := h.ref hz hν hq hy
    have r1' : G q = T.eF n ν q := r1
    have hy' : T.ε / 4 ≤ ν * q 1 := by linarith
    have e : ∀ f : ℝ → ℝ, (if ν = 1 then f 1 else f (-1)) = f ν := fun f ↦ by
      rcases hν with rfl | rfl
      · rw [ite_eq_left rfl]
      · rw [ite_eq_right (by norm_num)]
    constructor
    · rw [tG, blend_eq (f₁ := T.eg n P 1) (f₂ := T.eg n P (-1)) hε hν (.inl hy'),
          e fun s ↦ T.eg n P s q, r1, eg, Adj.g]
      ring
    · intro j
      rw [tV, blend_eq (f₁ := T.ev n P G 1 j) (f₂ := T.ev n P G (-1) j) hε hν (.inl hy'),
          e fun s ↦ T.ev n P G s j q, ev, r1', sub_self, r2 j, eu, Adj.u]
      ring
  · obtain ⟨r1, r2⟩ := h.left q hx
    obtain ⟨a1, a2⟩ := H.left p1 hq (by linarith)
    obtain ⟨b1, b2⟩ := H.left p2 hq (by linarith)
    refine ⟨by rw [tG, a1, b1, r1]; ring, fun j ↦ ?_⟩
    rw [tV, ev, ev, (a2 j).1, (a2 j).2, (b2 j).1, (b2 j).2, r2 j]
    ring
  · obtain ⟨r1, r2⟩ := h.right q hx
    obtain ⟨a1, a2⟩ := H.side (G := G) q hq ((hwn.trans hx).trans (le_abs_self _))
    obtain ⟨b1, b2, b3⟩ := H.gg (-1) p2 q hq (hwn.trans hx)
    refine ⟨by rw [tG, a1, b2, r1]; ring, fun j ↦ ?_⟩
    rw [tV, (a2 j).2, ev, b1, b3, r2 j, r1]
    ring
  · obtain ⟨l1, l2⟩ := h.lip q hq0
    obtain ⟨l3, l4⟩ := X.diff_lp hq0 hq
    have hb : K + 12 * Lv k n K * T.ε ≤ A + 433 * Adj.M n + (K + 12 * Lv k n K) := by
      have : 12 * Lv k n K * T.ε ≤ 12 * Lv k n K * 1 := by have := X.hε; gcongr
      linarith
    exact ⟨((l1.add l3).mono hb).congr (.of_forall fun z ↦ by ring),
      fun j ↦ (((l2 j).add (l4 j)).mono hb).congr (.of_forall fun z ↦ by ring)⟩
  · gcongr
    linarith
  · obtain ⟨j1, j2⟩ := X.hess hq0 hq
    exact ⟨j1, j2.mono (div_le_div_of_nonneg_right (by linarith) hε.le)⟩
  · rw [le_div_iff₀ (by positivity)] at d4 d5
    filter_upwards [X.good, h.defect] with q g1 g2 hq d
    obtain ⟨b1, b2⟩ := h.bdd q hq
    obtain ⟨t1, t2, t3⟩ := g1 (b1.trans X.hw) (by linarith)
    have := abs_le.1 (X.change e2 (by rw [← hQ₁]; linarith) (by rw [← hQ₂]; linarith) hq t1 t2 t3 d)
    obtain ⟨u1, u2⟩ := g2 hq d
    constructor <;> linarith [this.1, this.2]
  · filter_upwards [X.good, h.exact] with q g1 g2 q0 q1 hq d
    obtain ⟨t1, t2, t3⟩ := g1 q0 q1
    have hX : |q 0| ≤ T.w₀ / 4 → |q 0 / T.w₀| ≤ 1 / 4 := fun h ↦ by
      rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
      linarith
    have hout : T.w₀ / 4 < |q 0| ∨ T.ε / 4 < |q 1| := by
      by_contra hcon
      push Not at hcon
      exact hq (mid_mem (hX hcon.1) (by linarith [(mid_xb X.hT h (hX hcon.1)).1]))
    obtain ⟨ν, hν, h0, e⟩ := X.defect_eq q1 t1 t2 t3 hout
    rw [e d, g2 q0.le hq d, zero_add]
    by_cases hx : T.w₀ / 4 < |q 0|
    · have z : ∀ j, fderiv ℝ (T.ep n P ν j) q = 0 :=
        fun j ↦ by rw [(H.const hν q1 hx j).fderiv_eq, fderiv_const_apply]
      rw [z, z]
      simp
    · have hX' := hX (not_lt.1 hx)
      have e4 : T.shi (mid n) q = q := (mid_eq q).2
      have : G q = T.eF n ν q := (h.ref_near hν (by linarith) h0).1 (by
        by_contra hlt
        exact hq (mid_mem hX' (by rw [e4]; exact not_le.1 hlt)))
      rw [this, sub_self]
      ring

end Th

end Confinement
