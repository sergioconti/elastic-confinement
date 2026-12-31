/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.BoxAdm

/-!
# The two boxes

[CM], Section 6.1: the filling lemma in the box `(-1, 1) × (0, 3)` at the end of a tooth, and in the
box `(-1, 1) × (-3, 3)` at the change of sign of the curvature of the crease. The width of the
crease may have different slopes at the two seams, as in the middle tooth. The assumptions on the
crease are in `BoxPair.lean`; `BoxTent.lean` shows that they hold in all teeth.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Bx

open Rect Rect.Pc

lemma line_eq {q : ℝ²} {c : ℝ} (h : q 1 = c) : (!₂[q 0, c] : ℝ²) = q := by
  ext j
  revert j
  refine Fin.forall_fin_two.2 ⟨rfl, h.symm⟩

/-- The given values on the seams, on the line `η = c`. -/
lemma line_seam (p : Par) {s : ℝ} (hs : s = 1 ∨ s = -1) {q : ℝ²}
    {b : Bool} (h : q 0 = ps b) {c : ℝ} (hc : |c| < 4) (hsc : 0 ≤ s * c) :
    gF s p !₂[q 0, c] = sG p b c ∧ ip sG p !₂[q 0, c] = sG p b c ∧ ∀ j, vF s j p !₂[q 0, c] =
    sV j p b c + (if j = 0 then bR (q 0) else 0) ∧ ip (sV j) p !₂[q 0, c] = sV j p b c := by
  have h1 : (!₂[q 0, c] : ℝ²) 0 = ps b := h
  have hU : (!₂[q 0, c] : ℝ²) ∈ U := by
    refine ⟨?_, hc⟩
    rw [h1]
    cases b <;> norm_num [ps]
  obtain ⟨a1, a2⟩ := F_seam p hs h1 hU hsc
  exact ⟨a1, ip_seam _ p h1, fun j ↦ ⟨a2 j, ip_seam _ p h1⟩⟩

lemma ps_val {q : ℝ²} {b : Bool} (h : q 0 = ps b) : bf (q 0) = 0 ∧ Box.Rm (q 0) = bR (q 0) := by
  rw [h]
  cases b
  · exact seam_val (.inl rfl)
  · exact seam_val (.inr rfl)

lemma ps_or {q : ℝ²} (h : q 0 = -1 ∨ q 0 = 1) : ∃ b, q 0 = ps b := by
  rcases h with h | h
  exacts [⟨false, h⟩, ⟨true, h⟩]

/-- The values on the seams. -/
lemma E_seam (p : Par) {q : ℝ²} {b : Bool} (h : q 0 = ps b) : gE p q = sG p b (q 1) ∧
    ∀ j, vE j p q = sV j p b (q 1) + if j = 0 then bR (q 0) else 0 := by
  obtain ⟨a1, a2, a3⟩ := line_seam p (.inl rfl) h c3 (by norm_num)
  have e0 : (!₂[q 0, 3] : ℝ²) 0 = q 0 := rfl
  constructor
  · rw [gE, aE, aE, a1, a2, e0, (ps_val h).1, ip_seam _ p h]
    ring
  · intro j
    rw [vE, bE, bE, (a3 j).1, (a3 j).2, e0, ip_seam _ p h]
    ring

lemma M_seam (p : Par) {q : ℝ²} {b : Bool} (h : q 0 = ps b) : gM p q = sG p b (q 1) ∧
    ∀ j, vM j p q = sV j p b (q 1) + if j = 0 then bR (q 0) else 0 := by
  obtain ⟨a1, a2, a3⟩ := line_seam p (.inl rfl) h c3 (by norm_num)
  obtain ⟨b1, b2, b3⟩ := line_seam p (.inr rfl) h c3' (by norm_num)
  have e0 : (!₂[q 0, 3] : ℝ²) 0 = q 0 := rfl
  have e1 : (!₂[q 0, -3] : ℝ²) 0 = q 0 := rfl
  constructor
  · rw [gM, a1, a2, b1, b2, ip_seam _ p h]
    ring
  · intro j
    rw [vM, bM, bM, bM, (a3 j).1, (a3 j).2, (b3 j).1, (b3 j).2, e0, e1, (ps_val h).2, ip_seam _ p h]
    ring

/-! ### The box at the end -/

inductive EI | l | r | a | b | c
inductive EV | v₁ | v₂ | v₃ | v₄

/-- The box at the end of a tooth. -/
noncomputable def boxE : Kind EI EV where
  h₀ := 0
  φ | .l => lu | .r => ru | .a => e₁ | .b => e₂ | .c => e₃
  Φ := {q | q 1 = 3 ∧ |q 0| ≤ 1}
  Gb := gE
  Vb := vE
  fst | .v₁ => (.l, false) | .v₂ => (.r, false) | .v₃ => (.a, true) | .v₄ => (.b, true)
  snd | .v₁ => (.a, false) | .v₂ => (.c, false) | .v₃ => (.b, false) | .v₄ => (.c, true)
  γ | .v₁ => Real.pi / 2 | .v₂ => Real.pi / 2 | .v₃ => Real.pi | .v₄ => Real.pi
  ς | .v₁ => 1 | .v₂ => 1 | .v₃ => -1 | .v₄ => -1

lemma boxE_bdry : frontier (Rect.Ω boxE.h₀) = (⋃ i, sd (boxE.φ i)) ∪ boxE.Φ := by
  change frontier (Rect.Ω 0) = _
  rw [Rect.frontier_eq (by norm_num)]
  ext q
  have hm := mem_sd q
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h | h | h | h⟩
    · exact .inl (mem_iUnion.2 ⟨.l, hm.1.2 ⟨h, h3, h4⟩⟩)
    · exact .inl (mem_iUnion.2 ⟨.r, hm.2.2.1.2 ⟨h, h3, h4⟩⟩)
    · rcases le_total (q 0) (-(1 / 2)) with k | k
      · exact .inl (mem_iUnion.2 ⟨.a, hm.2.2.2.2.1.2 ⟨h, h1, k⟩⟩)
      rcases le_total (q 0) (1 / 2) with k' | k'
      · exact .inl (mem_iUnion.2 ⟨.b, hm.2.2.2.2.2.1.2 ⟨h, k, k'⟩⟩)
      · exact .inl (mem_iUnion.2 ⟨.c, hm.2.2.2.2.2.2.2 ⟨h, k', h2⟩⟩)
    · exact .inr ⟨h, abs_le.2 ⟨h1, h2⟩⟩
  · rintro (h | ⟨h1, h2⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      cases i <;> simp only [boxE, hm] at hi <;> obtain ⟨h1, h2, h3⟩ := hi <;>
        refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩ <;>
        first | exact .inl h1 | exact .inr (.inl h1) | exact .inr (.inr (.inl h1))
    · have h3 := abs_le.1 h2
      exact ⟨⟨h3, by linarith, by linarith⟩, .inr (.inr (.inr h1))⟩

theorem boxE_ok : boxE.Ok where
  ne := ⟨.l⟩
  h₀ := .inl rfl
  inj i j h := by cases i <;> cases j <;> first | rfl | exact absurd h (by simp [boxE])
  noE _ _ := rfl
  sub i q hq := by
    have hm := mem_sd q
    cases i <;> simp only [boxE, hm] at hq <;> obtain ⟨h1, h2, h3⟩ := hq <;>
      exact ⟨⟨by linarith, by linarith⟩, by change (0 : ℝ) ≤ q 1; linarith, by linarith⟩
  Φ_mem q hq := ⟨by rw [hq.1]; norm_num, hq.2⟩
  bdry := boxE_bdry
  foot z hz x hx := by
    obtain ⟨-, h1, h2⟩ := hz
    have h1' : 0 < z 1 := h1
    rcases hx with rfl | rfl
    · exact ⟨.l, (mem_sd _).1.2 ⟨rfl, h1'.le, h2.le⟩⟩
    · exact ⟨.r, (mem_sd _).2.2.1.2 ⟨rfl, h1'.le, h2.le⟩⟩
  top i hi := by
    cases i
    · exact ⟨rfl, by simp [boxE, pt]⟩
    · exact ⟨rfl, by simp [boxE, pt]⟩
    all_goals simp [IsS, boxE] at hi
  ends i b := by
    cases i <;> cases b
    · exact .inr ⟨.v₁, .inl rfl⟩
    · exact .inl ⟨by simp [IsS, boxE], rfl⟩
    · exact .inr ⟨.v₂, .inl rfl⟩
    · exact .inl ⟨by simp [IsS, boxE], rfl⟩
    · exact .inr ⟨.v₁, .inr rfl⟩
    · exact .inr ⟨.v₃, .inl rfl⟩
    · exact .inr ⟨.v₃, .inr rfl⟩
    · exact .inr ⟨.v₄, .inl rfl⟩
    · exact .inr ⟨.v₂, .inr rfl⟩
    · exact .inr ⟨.v₄, .inr rfl⟩
  vtx v := by
    cases v
    exacts [.c₁, .c₂, .k₁, .k₂]
  vtx_inj v v' h := by
    have h0 := congrArg (fun q : ℝ² ↦ q 0) h
    cases v <;> cases v' <;> first | rfl | (exfalso; norm_num [boxE, pt] at h0)
  ucG := uc_gE
  ucV := uc_vE
  b_free p q hq s hs h1 := by
    have hq' : q ∈ frontier (Rect.Ω 0) := hq
    rw [Rect.frontier_eq (by norm_num)] at hq'
    obtain ⟨⟨hX, h3⟩, h⟩ := hq'
    have hs1 : s = 1 := by
      rcases hs with h | h
      · exact h
      · rw [h] at h1
        linarith
    have key : (q 0 = -1 ∨ q 0 = 1) ∨ q 1 = 3 := by
      rcases h with h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · rw [h, mul_zero] at h1
        linarith
      · exact .inr h
    rcases key with h | h
    · obtain ⟨b, hb⟩ := ps_or h
      obtain ⟨a1, a2⟩ := E_seam p hb
      obtain ⟨b1, b2⟩ := F_seam p hs hb (Ωc_sub (by norm_num) ⟨hX, h3⟩) (by linarith)
      exact ⟨a1.trans b1.symm, fun j ↦ (a2 j).trans (b2 j).symm⟩
    · refine ⟨?_, fun j ↦ ?_⟩
      · change gE p q = _
        rw [gE, line_eq h, h, hs1]
        ring
      · change vE j p q = _
        rw [vE, line_eq h, h, hs1]
        ring
  b_seam p q _ b h := E_seam p h
  pos _ hq _ hq' h := pos_E hq hq' h
  b_end _ p hp q h := by
    change gE p q = _ ∧ vE 0 p q = _ ∧ vE 1 p q = _
    obtain ⟨-, l2, l3, -⟩ := hp false
    obtain ⟨-, r2, r3, -⟩ := hp true
    refine ⟨?_, ?_, ?_⟩
    · simp [gE, aE, ip, sG, h]
    · simp [vE, bE, ip, sV, h, l2, r2]
    · simp [vE, bE, ip, sV, h, l3, r3]

/-! ### The box at the change of sign -/

inductive MI | a | b | c | d
inductive MV | l | r

/-- The box at the change of sign. -/
noncomputable def boxM : Kind MI MV where
  h₀ := -3
  φ | .a => lu | .b => ll | .c => ru | .d => rl
  Φ := {q | (q 1 = 3 ∨ q 1 = -3) ∧ |q 0| ≤ 1}
  Gb := gM
  Vb := vM
  fst | .l => (.a, false) | .r => (.c, false)
  snd | .l => (.b, false) | .r => (.d, false)
  γ _ := Real.pi
  ς _ := -1

lemma boxM_bdry : frontier (Rect.Ω boxM.h₀) = (⋃ i, sd (boxM.φ i)) ∪ boxM.Φ := by
  change frontier (Rect.Ω (-3)) = _
  rw [Rect.frontier_eq (by norm_num)]
  ext q
  have hm := mem_sd q
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h | h | h | h⟩
    · rcases le_total 0 (q 1) with k | k
      · exact .inl (mem_iUnion.2 ⟨.a, hm.1.2 ⟨h, k, h4⟩⟩)
      · exact .inl (mem_iUnion.2 ⟨.b, hm.2.1.2 ⟨h, h3, k⟩⟩)
    · rcases le_total 0 (q 1) with k | k
      · exact .inl (mem_iUnion.2 ⟨.c, hm.2.2.1.2 ⟨h, k, h4⟩⟩)
      · exact .inl (mem_iUnion.2 ⟨.d, hm.2.2.2.1.2 ⟨h, h3, k⟩⟩)
    · exact .inr ⟨.inr h, abs_le.2 ⟨h1, h2⟩⟩
    · exact .inr ⟨.inl h, abs_le.2 ⟨h1, h2⟩⟩
  · rintro (h | ⟨h1, h2⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      cases i <;> simp only [boxM, hm] at hi <;> obtain ⟨h1, h2, h3⟩ := hi <;>
        refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩ <;>
        first | exact .inl h1 | exact .inr (.inl h1)
    · have h3 := abs_le.1 h2
      exact ⟨⟨h3, by rcases h1 with h1 | h1 <;> linarith, by rcases h1 with h1 | h1 <;> linarith⟩,
        h1.elim (fun h ↦ .inr (.inr (.inr h))) fun h ↦ .inr (.inr (.inl h))⟩

theorem boxM_ok : boxM.Ok where
  ne := ⟨.a⟩
  h₀ := .inr rfl
  inj i j h := by cases i <;> cases j <;> first | rfl | exact absurd h (by simp [boxM])
  noE i h := by cases i <;> simp [IsE, boxM] at h
  sub i q hq := by
    have hm := mem_sd q
    cases i <;> simp only [boxM, hm] at hq <;> obtain ⟨h1, h2, h3⟩ := hq <;>
      exact ⟨⟨by linarith, by linarith⟩, by change (-3 : ℝ) ≤ q 1; linarith, by linarith⟩
  Φ_mem q hq := ⟨by rcases hq.1 with h | h <;> rw [h] <;> norm_num, hq.2⟩
  bdry := boxM_bdry
  foot z hz x hx := by
    obtain ⟨-, h1, h2⟩ := hz
    have h1' : -3 < z 1 := h1
    rcases hx with rfl | rfl <;> rcases le_total 0 (z 1) with k | k
    · exact ⟨.a, (mem_sd _).1.2 ⟨rfl, k, h2.le⟩⟩
    · exact ⟨.b, (mem_sd _).2.1.2 ⟨rfl, h1'.le, k⟩⟩
    · exact ⟨.c, (mem_sd _).2.2.1.2 ⟨rfl, k, h2.le⟩⟩
    · exact ⟨.d, (mem_sd _).2.2.2.1.2 ⟨rfl, h1'.le, k⟩⟩
  top i _ := by
    cases i
    · exact ⟨.inl rfl, by simp [boxM, pt]⟩
    · exact ⟨.inr rfl, by simp [boxM, pt]⟩
    · exact ⟨.inl rfl, by simp [boxM, pt]⟩
    · exact ⟨.inr rfl, by simp [boxM, pt]⟩
  ends i b := by
    cases i <;> cases b
    · exact .inr ⟨.l, .inl rfl⟩
    · exact .inl ⟨by simp [IsS, boxM], rfl⟩
    · exact .inr ⟨.l, .inr rfl⟩
    · exact .inl ⟨by simp [IsS, boxM], rfl⟩
    · exact .inr ⟨.r, .inl rfl⟩
    · exact .inl ⟨by simp [IsS, boxM], rfl⟩
    · exact .inr ⟨.r, .inr rfl⟩
    · exact .inl ⟨by simp [IsS, boxM], rfl⟩
  vtx v := by
    cases v
    exacts [.s₁, .s₂]
  vtx_inj v v' h := by
    have h0 := congrArg (fun q : ℝ² ↦ q 0) h
    cases v <;> cases v' <;> first | rfl | (exfalso; norm_num [boxM, pt] at h0)
  ucG := uc_gM
  ucV := uc_vM
  b_free p q hq s hs h1 := by
    have hq' : q ∈ frontier (Rect.Ω (-3)) := hq
    rw [Rect.frontier_eq (by norm_num)] at hq'
    obtain ⟨hc, h⟩ := hq'
    have key : (q 0 = -1 ∨ q 0 = 1) ∨ q 1 = 3 * s := by
      rcases h with h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · rcases hs with rfl | rfl
        · linarith
        · exact .inr (by linarith)
      · rcases hs with rfl | rfl
        · exact .inr (by linarith)
        · linarith
    rcases key with h | h
    · obtain ⟨b, hb⟩ := ps_or h
      obtain ⟨a1, a2⟩ := M_seam p hb
      obtain ⟨b1, b2⟩ := F_seam p hs hb (Ωc_sub (by norm_num) hc) (by linarith)
      exact ⟨a1.trans b1.symm, fun j ↦ (a2 j).trans (b2 j).symm⟩
    · rcases hs with rfl | rfl
      · have h' : q 1 = 3 := by linarith
        refine ⟨?_, fun j ↦ ?_⟩
        · change gM p q = _
          rw [gM, line_eq h', h']
          ring
        · change vM j p q = _
          rw [vM, line_eq h', h']
          ring
      · have h' : q 1 = -3 := by linarith
        refine ⟨?_, fun j ↦ ?_⟩
        · change gM p q = _
          rw [gM, line_eq h', h']
          ring
        · change vM j p q = _
          rw [vM, line_eq h', h']
          ring
  b_seam p q _ b h := M_seam p h
  pos _ hq _ hq' h := pos_M hq hq' h
  b_end h := by
    exfalso
    norm_num [boxM] at h

/-- **The filling lemma in the boxes.** All constants are independent of the parameters. -/
theorem fill_box {ι ν : Type} {B : Kind ι ν} (hB : B.Ok) :
    ∃ (δ₀ s c C A : ℝ) (L : ℝ≥0), 0 < δ₀ ∧ 0 < s ∧ 0 < c ∧ ∀ p : Par,
    B.Fits p → p.δ ≤ δ₀ → ∃ (G : ℝ² → ℝ) (V : ℝ² → ℝ²), LipschitzWith L G ∧ LipschitzWith L V ∧
    (∀ q ∈ frontier (Rect.Ω B.h₀), G q = B.Gb p q ∧ V q = !₂[B.Vb 0 p q, B.Vb 1 p q]) ∧
    (∀ z ∈ Rect.Ω B.h₀, z ∈ (B.data p).nearΦ s → G z = (B.data p).GF z ∧ V z = (B.data p).VF z) ∧
    (∀ i, ∀ z ∈ Rect.Ω B.h₀, (fr (B.φ i)).loc z 1 < s * (fr (B.φ i)).loc z 0 →
    (fr (B.φ i)).loc z 1 < s * (ln (B.φ i) - (fr (B.φ i)).loc z 0) → (fr (B.φ i)).loc z 1 < s →
    |G z - (B.data p).gw i z| ≤ A * (fr (B.φ i)).loc z 1 ^ 2 ∧ ‖V z - (B.data p).Vw i z‖ ≤
    A * (fr (B.φ i)).loc z 1 ^ 2) ∧ (∀ z ∈ Rect.Ω B.h₀, DifferentiableAt ℝ G z) ∧
    (∀ q ∈ Rect.Ω B.h₀, ∀ q' ∈ Rect.Ω B.h₀, ‖fderiv ℝ G q - fderiv ℝ G q'‖ ≤ A * ‖q - q'‖) ∧
    ∀ᵐ z, z ∈ Rect.Ω B.h₀ → ∀ d : ℝ², c * (B.data p).h z ^ 2 * ‖d‖ ^ 2 ≤ qs G (comps V) z d ∧
    qs G (comps V) z d ≤ C * (B.data p).h z ^ 2 * ‖d‖ ^ 2 := by
  obtain ⟨M, hM, H⟩ := adm hB
  obtain ⟨μ₀, r₁, hμ₀, hr₁, HF⟩ := PolyData.filling hM
  obtain ⟨m₀, δ₂, hm₀, hδ₂, H'⟩ := H r₁ hr₁
  obtain ⟨s, c, C, A, L, hs, hc, HF'⟩ := HF M m₀ (by linarith) hm₀
  refine ⟨min δ₂ (μ₀ / 3), s, c, C, A, L, by positivity, hs, hc, fun p hf hp ↦ ?_⟩
  have h2 := hp.trans (min_le_left _ _)
  have h3 := hp.trans (min_le_right _ _)
  exact HF' ι ν (B.data p) (3 * p.δ) (by linarith) (H' p hf h2)

end Bx

end Confinement
