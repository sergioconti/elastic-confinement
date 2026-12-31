/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.BoxPoly

/-!
# The filling lemma can be applied in the boxes

[CM], Section 6.1: all assumptions of the filling lemma, with a constant `M` which does not depend
on the parameters.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Bx

open Rect Rect.Pc

variable {ι ν : Type} {B : Kind ι ν} {p : Par}

/-- The boundary values on the pieces. -/
lemma sd_seam {i : Pc} (hi : IsS i) {q : ℝ²}
    (hq : q ∈ sd i) : q 0 = ps (se i) ∧ sg i * q 1 ^ 2 = q 1 * |q 1| ∧ qR i (q 0) = bR (q 0) ∧
    pt i true 0 = q 0 ∧ pt i true 1 = 3 * sg i ∧ 0 ≤ sg i * q 1 ∧ sg i * q 1 ≤ 3 := by
  obtain ⟨-, -, b1, -, -, -, b2, -⟩ := bump_one
  have hm := mem_sd q
  rcases hi with rfl | rfl | rfl | rfl <;> simp only [hm] at hq <;> obtain ⟨h1, h2, h3⟩ := hq
  · rw [h1, abs_of_nonneg h2, b2]
    exact ⟨rfl, by simp only [sg]; ring, rfl,
      rfl, by simp [pt, sg], by simp only [sg]; linarith, by simp only [sg]; linarith⟩
  · rw [h1, abs_of_nonpos h3, b2]
    exact ⟨rfl, by simp only [sg]; ring, rfl,
      rfl, by simp [pt, sg], by simp only [sg]; linarith, by simp only [sg]; linarith⟩
  · rw [h1, abs_of_nonneg h2, b1]
    exact ⟨rfl, by simp only [sg]; ring, rfl,
      rfl, by simp [pt, sg], by simp only [sg]; linarith, by simp only [sg]; linarith⟩
  · rw [h1, abs_of_nonpos h3, b1]
    exact ⟨rfl, by simp only [sg]; ring, rfl,
      rfl, by simp [pt, sg], by simp only [sg]; linarith, by simp only [sg]; linarith⟩

lemma sd_end {i : Pc} (hi : IsE i) {q : ℝ²}
    (hq : q ∈ sd i) : q 1 = 0 ∧ qf i (q 0) = bf (q 0) ∧ qR i (q 0) = bR (q 0) := by
  obtain ⟨-, -, b1, -, -, -, b2, -⟩ := bump_one
  have hm := mem_sd q
  rcases hi with rfl | rfl | rfl <;> simp only [hm] at hq <;> obtain ⟨h1, h2, h3⟩ := hq <;>
      refine ⟨h1, ?_⟩
  · rcases bump_cases (q 0)
      with ⟨h, g1, g2, g3, g4⟩ | ⟨h, g1, g2, g3, g4⟩ | ⟨h, g1, g2, g3, g4⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [g1, g3, show q 0 = -1 by linarith]
      norm_num [qf, qR]
    · rw [g1, g3]
      constructor <;> simp only [qf, qR] <;> ring
    · rw [g1, g3, show q 0 = -(1 / 2) by linarith]
      norm_num [qf, qR]
    · linarith
    · linarith
  · rcases bump_cases (q 0)
      with ⟨h, -⟩ | ⟨h, g1, g2, g3, g4⟩ | ⟨h, g1, g2, g3, g4⟩ | ⟨h, g1, g2, g3, g4⟩ | ⟨h, -⟩
    · linarith
    · rw [g1, g3, show q 0 = -(1 / 2) by linarith]
      norm_num [qf, qR]
    · rw [g1, g3]
      constructor <;> simp only [qf, qR]
    · rw [g1, g3, show q 0 = 1 / 2 by linarith]
      norm_num [qf, qR]
    · linarith
  · rcases bump_cases (q 0)
      with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, g1, g2, g3, g4⟩ | ⟨h, g1, g2, g3, g4⟩ | ⟨h, g1, g2, g3, g4⟩
    · linarith
    · linarith
    · rw [g1, g3, show q 0 = 1 / 2 by linarith]
      norm_num [qf, qR]
    · rw [g1, g3]
      constructor <;> simp only [qf, qR]
    · rw [g1, g3, show q 0 = 1 by linarith]
      norm_num [qf, qR]

lemma comps_two (u v : ℝ² → ℝ) (F : Fin 2 → ℝ² → ℝ) (h0 : F 0 = u) (h1 : F 1 = v) :
    comps (fun z ↦ (!₂[u z, v z] : ℝ²)) = F := by
  funext j
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [h0]
    rfl
  · rw [h1]
    rfl

section

variable (hB : B.Ok)
include hB

lemma frontier_U {q : ℝ²} (hq : q ∈ frontier (Rect.Ω B.h₀)) : q ∈ Rect.Ωc B.h₀ ∧ q ∈ U := by
  have h3 : B.h₀ < 3 ∧ -3 ≤ B.h₀ := by rcases hB.h₀ with h | h <;> rw [h] <;> norm_num
  rw [Rect.frontier_eq h3.1] at hq
  exact ⟨hq.1, Ωc_sub h3.2 hq.1⟩

lemma sepΦ_p {M : ℝ} (hM : 8 ≤ M) (i : ι) {q q' : ℝ²} (hq : q ∈ sd (B.φ i)) (hq' : q' ∈ B.Φ) :
    1 / M ≤ ‖q - q'‖ ∨
    ∃ a, ((B.data p).fr (i, a)).p ∈ B.Φ ∧ ‖q - ((B.data p).fr (i, a)).p‖ ≤ M * ‖q - q'‖ := by
  have hM1 : 1 / M ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hM
  have h1 : |q 1 - q' 1| ≤ ‖q - q'‖ := abs_coord_le (q - q') 1
  have h2 := abs_le.1 h1
  have h3 := (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).1 (hB.Φ_mem q' hq').1
  rcases isS_or (B.φ i) with hi | hi
  · obtain ⟨-, -, -, k1, k2, k3, k4⟩ := sd_seam hi hq
    have key : q' 1 = pt (B.φ i) true 1 → ∃ a, ((B.data p).fr (i, a)).p ∈ B.Φ ∧
        ‖q - ((B.data p).fr (i, a)).p‖ ≤ M * ‖q - q'‖ := fun h ↦ by
      refine ⟨true, ?_, ?_⟩
      · rw [fr_p]
        exact hB.top i hi
      · rw [fr_p]
        refine (vec_norm_le _).trans ?_
        change |q 0 - pt (B.φ i) true 0| + |q 1 - pt (B.φ i) true 1| ≤ _
        rw [k1, sub_self, abs_zero, zero_add, ← h]
        nlinarith [norm_nonneg (q - q')]
    rcases sg_or (B.φ i) with hs | hs <;> rw [hs] at k2 k3 k4 <;> rcases h3 with h3 | h3
    · exact .inr (key (by rw [k2, h3]; norm_num))
    · left; linarith
    · left; linarith
    · exact .inr (key (by rw [k2, h3]; norm_num))
  · obtain ⟨k1, -⟩ := sd_end hi hq
    left
    rcases h3 with h3 | h3 <;> rw [k1, h3] at h2 <;> linarith

lemma bd_exact_p (hp : B.Fits p) (i : ι) {q : ℝ²} (hq : q ∈ sd (B.φ i)) :
    (B.data p).Gb q = (B.data p).gw i q ∧ (B.data p).Vb q = (B.data p).Vw i q := by
  rcases isS_or (B.φ i) with hi | hi
  · obtain ⟨k0, k1, k2, -⟩ := sd_seam hi hq
    have hU : q ∈ U := Ωc_sub (by rcases hB.h₀ with h | h <;> rw [h]; norm_num) (hB.sub i hq)
    obtain ⟨a1, a2⟩ := hB.b_seam p q hU _ k0
    have e1 : (B.data p).gw i q = _ := gw_seam p _ hi q
    have e2 : (B.data p).Vw i q = _ := Vw_seam p _ hi q
    have hy : 1 - ps (se (B.φ i)) * q 0 = 0 := by rw [k0, ps_sq, sub_self]
    rw [e1, e2, hy]
    change B.Gb p q = _ ∧ !₂[B.Vb 0 p q, B.Vb 1 p q] = _
    rw [a1, a2, a2, k2]
    have g1 : sG p (se (B.φ i)) (q 1) = (p.N (se (B.φ i))).g (sg (B.φ i)) 0 (q 1) := by
      rw [sG, Nr.g, ← k1]
      simp only [mul_zero, sub_zero, add_zero]
      ring
    have g2 : sV 0 p (se (B.φ i)) (q 1) =
        (p.N (se (B.φ i))).v₀ (-ps (se (B.φ i))) (sg (B.φ i)) 0 (q 1) := by
      rw [sV, Nr.v₀, ← k1]
      simp only [mul_zero, sub_zero, add_zero, ite_true]
      ring
    have g3 : sV 1 p (se (B.φ i)) (q 1) = (p.N (se (B.φ i))).v₁ (-ps (se (B.φ i))) 0 (q 1) := by
      rw [sV, Nr.v₁]
      simp only [mul_zero, sub_zero, add_zero, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    rw [g1, g2, g3]
    simp only [ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false, add_zero, and_self]
  · obtain ⟨k1, k2, k3⟩ := sd_end hi hq
    obtain ⟨a1, a2, a3⟩ := hB.b_end (hB.noE i hi) p (hp (hB.noE i hi)) q k1
    have e1 : (B.data p).gw i q = _ := gw_end p _ hi q
    have e2 : (B.data p).Vw i q = _ := Vw_end p _ hi q
    rw [e1, e2]
    change B.Gb p q = _ ∧ !₂[B.Vb 0 p q, B.Vb 1 p q] = _
    rw [a1, a2, a3, k2, k3]
    exact ⟨rfl, rfl⟩

omit hB in
lemma vtx_p (hB : B.Ok) (v : ν) : ((B.data p).fr (B.fst v)).p = pt (B.φ (B.fst v).1) (B.fst v).2 ∧
    (∀ z, ((B.data p).fr (B.snd v)).loc z = refR (B.γ v) (((B.data p).fr (B.fst v)).loc z)) ∧
    |(B.data p).κe (B.fst v) 0 - B.ς v * (B.data p).κe (B.snd v) 0| ≤ 3 * p.δ ∧
    |(B.data p).me (B.fst v) 0| ≤ 3 * p.δ ∧ |(B.data p).me (B.snd v) 0| ≤ 3 * p.δ := by
  have hv := hB.vtx v
  have hd := p.hδ
  have hl : ∀ e z, ((B.data p).fr e).loc z 0 = lc (B.φ e.1) e.2 z :=
    fun e z ↦ (PolyData.fr_loc e z).2
  have hl' : ∀ e z, ((B.data p).fr e).loc z 1 = (fr (B.φ e.1)).loc z 1 :=
    fun e z ↦ (PolyData.fr_loc e z).1
  have hκ : ∀ e : ι × Bool, (B.data p).κe e 0 = κp p (B.φ e.1) 0 := fun e ↦ by
    obtain ⟨i, b⟩ := e
    cases b <;> rfl
  have hm : ∀ e : ι × Bool, |mp p (B.φ e.1) (bif e.2 then ln (B.φ e.1) else 0)| ≤ 3 * p.δ →
      |(B.data p).me e 0| ≤ 3 * p.δ := by
    rintro ⟨i, b⟩ h
    cases b
    · exact h
    · change |-mp p (B.φ i) (ln (B.φ i) - 0)| ≤ 3 * p.δ
      rw [sub_zero, abs_neg]
      exact h
  refine ⟨fr_p _, fun z ↦ ?_, ?_, hm _ (vtx_ker p hv).1, hm _ (vtx_ker p hv).2⟩
  · obtain ⟨h1, h2⟩ := vtx_loc hv z
    ext j
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [refR_zero, hl, hl, hl']
      exact h1
    · rw [refR_one, hl', hl, hl']
      exact h2
  · rw [hκ, hκ]
    exact vtx_curv p hv

/-- **The assumptions of the filling lemma.** -/
theorem adm : ∃ M : ℝ, 1 ≤ M ∧ ∀ r₁, 0 < r₁ → ∃ m₀ δ₀ : ℝ, 0 < m₀ ∧ 0 < δ₀ ∧
    ∀ p : Par, B.Fits p → p.δ ≤ δ₀ → (B.data p).Admissible M M (3 * p.δ) r₁ m₀ := by
  obtain ⟨K, hK, HF⟩ := free
  obtain ⟨M₀, hM₀, HS⟩ := side_p
  obtain ⟨A, hA, hA'⟩ := hB.ucG
  obtain ⟨B₀, hB₀, hB₀'⟩ := hB.ucV 0
  obtain ⟨B₁, hB₁, hB₁'⟩ := hB.ucV 1
  obtain ⟨C₁, hC₁, hC₁'⟩ := uc_gF (.inl rfl)
  obtain ⟨C₂, hC₂, hC₂'⟩ := uc_gF (.inr rfl)
  obtain ⟨D₀, hD₀, hD₀'⟩ := uc_vF (.inl rfl) 0
  obtain ⟨D₁, hD₁, hD₁'⟩ := uc_vF (.inl rfl) 1
  obtain ⟨E₀, hE₀, hE₀'⟩ := uc_vF (.inr rfl) 0
  obtain ⟨E₁, hE₁, hE₁'⟩ := uc_vF (.inr rfl) 1
  obtain ⟨M, hM⟩ : ∃ M, M = 64 + K + M₀ + A + B₀ + B₁ + C₁ + C₂ + D₀ + D₁ + E₀ + E₁ := ⟨_, rfl⟩
  have hM8 : 8 ≤ M := by linarith
  have hM1 : 1 / M ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hM8
  have hh : B.h₀ < 3 ∧ -3 ≤ B.h₀ := by rcases hB.h₀ with h | h <;> rw [h] <;> norm_num
  refine ⟨M, by linarith, fun r₁ hr₁ ↦ ?_⟩
  have hsub : frontier (Rect.Ω B.h₀) ⊆ Rect.Ωc B.h₀ := fun q hq ↦ (frontier_U hB hq).1
  obtain ⟨m₀, δ₀, hm₀, hδ₀, HC⟩ :=
    chord_uniform hh.2 hB.ucG hB.ucV isClosed_frontier hsub hB.pos hr₁
  refine ⟨m₀, δ₀, hm₀, hδ₀, fun p hp1 hp0 ↦ ?_⟩
  have hgF :
      ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ q ∈ U, ∀ q' ∈ U, |gF s p q - gF s p q'| ≤ M * ‖q - q'‖ := by
    rintro s (rfl | rfl) q hq q' hq'
    · exact ((hC₁' p).1.2 q hq q' hq').trans (by gcongr; linarith)
    · exact ((hC₂' p).1.2 q hq q' hq').trans (by gcongr; linarith)
  have hvF :
      ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ q ∈ U, ∀ q' ∈ U, ‖VF s p q - VF s p q'‖ ≤ M * ‖q - q'‖ := by
    rintro s (rfl | rfl) q hq q' hq'
    · refine (vec_norm_le _).trans ?_
      change |vF 1 0 p q - vF 1 0 p q'| + |vF 1 1 p q - vF 1 1 p q'| ≤ _
      have m0 := (hD₀' p).1.2 q hq q' hq'
      have m1 := (hD₁' p).1.2 q hq q' hq'
      have m2 : (D₀ + D₁) * ‖q - q'‖ ≤ M * ‖q - q'‖ := by gcongr; linarith
      linarith
    · refine (vec_norm_le _).trans ?_
      change |vF (-1) 0 p q - vF (-1) 0 p q'| + |vF (-1) 1 p q - vF (-1) 1 p q'| ≤ _
      have m0 := (hE₀' p).1.2 q hq q' hq'
      have m1 := (hE₁' p).1.2 q hq q' hq'
      have m2 : (E₀ + E₁) * ‖q - q'‖ ≤ M * ‖q - q'‖ := by gcongr; linarith
      linarith
  have hE : ∀ i, IsE (B.φ i) → ∀ z ∈ Rect.Ω B.h₀, 0 < z 1 := fun i hi z hz ↦ by
    have := hz.2.1
    rwa [hB.noE i hi] at this
  refine
    { isOpen := Rect.isOpen
      conv := Rect.convex
      diam := fun q hq q' hq' ↦ ?_
      nonempty := hB.ne
      inside := fun i z hz ↦ ?_
      length := fun i ↦ by change 1 / M ≤ ln _; linarith [(ln_mem (B.φ i)).1]
      bdry := hB.bdry
      sep := fun i j hij q hq q' hq' ↦ ?_
      sepΦ := fun i q hq q' hq' ↦ sepΦ_p hB hM8 i hq hq'
      ends := fun e ↦ ?_
      vertex_free := fun v h ↦ ?_
      vertex_inj := fun v v' h ↦ hB.vtx_inj v v' ?_
      angle := fun v ↦ (vtx_p hB v).2.1
      type := fun v ↦ vtx_type (by linarith) (hB.vtx v)
      exact := fun i ↦ HS M (by linarith) p _
      grad := fun v ↦ ?_
      curv := fun v ↦ (vtx_p hB v).2.2.1
      kernel := fun v ↦ (vtx_p hB v).2.2.2
      free := fun z hz hn ↦ ?_
      free_side := fun i z hz hn h0 _ h1 ↦ free_side_p hB hM8 i hz hn h0 h1
      free_bdry := fun z hz hn q hq hzq ↦ ?_
      bd_exact := fun i q hq ↦ bd_exact_p hB hp1 i hq
      bd_lip := fun q hq q' hq' ↦ ⟨?_, ?_⟩
      chord := fun q hq q' hq' hr ↦ ?_ }
  · have e : closure (B.data p).Ω = _ := Rect.closure_eq hh.1
    rw [e] at hq hq'
    exact (Rect.diam hh.2 hq hq').trans hM8
  · change 0 < (fr (B.φ i)).loc z 1
    have hl := loc_eq z
    have hE' := hE i
    obtain ⟨⟨x1, x2⟩, -⟩ := id hz
    generalize B.φ i = j at hE'
    cases j <;> simp only [hl] <;> first | linarith | exact hE' (by simp [IsE]) z hz
  · rcases sep_p _ _ (fun h ↦ hij (hB.inj i j h)) hq hq' with h | ⟨a, b, h1, h2⟩
    · left; linarith
    · refine .inr ⟨a, b, ?_, ?_⟩
      · rw [fr_p, fr_p]
        exact h1
      · rw [fr_p]
        nlinarith [norm_nonneg (q - q')]
  · obtain ⟨i, b⟩ := e
    rcases hB.ends i b with ⟨h1, h2⟩ | h
    · left
      rw [fr_p, h2]
      exact hB.top i h1
    · exact .inr h
  · have h' : ((B.data p).fr (B.fst v)).p ∈ B.Φ := h
    rw [fr_p] at h'
    linarith [(hB.Φ_mem _ h').1, (pt_vtx (hB.vtx v)).2.2.2]
  · have h' : ((B.data p).fr (B.fst v)).p = ((B.data p).fr (B.fst v')).p := h
    rwa [fr_p, fr_p] at h'
  · obtain ⟨h1, h3, h4, -⟩ := pt_vtx (hB.vtx v)
    obtain ⟨h2, h5⟩ := nk_vtx (hB.vtx v) fun h ↦ hp1 (hB.noE _ h)
    obtain ⟨a1, a2⟩ := deriv_end (p := p) _ _ h3
    obtain ⟨b1, b2⟩ := deriv_end (p := p) _ _ h4
    rw [← h1, ← h2] at b1 b2
    rw [← h5] at b2
    change fderiv ℝ ((B.data p).gw (B.fst v).1) ((B.data p).fr (B.fst v)).p =
      fderiv ℝ ((B.data p).gw (B.snd v).1) ((B.data p).fr (B.fst v)).p ∧
      fderiv ℝ ((B.data p).Vw (B.fst v).1) ((B.data p).fr (B.fst v)).p =
      fderiv ℝ ((B.data p).Vw (B.snd v).1) ((B.data p).fr (B.fst v)).p
    rw [fr_p]
    exact ⟨a1.fderiv.trans b1.fderiv.symm, a2.fderiv.trans b2.fderiv.symm⟩
  · obtain ⟨s, hs, hsz, hx, hU⟩ := near_free hB (by linarith) hz hn
    have h1 : 1 ≤ |z 1| := by
      rcases hs with rfl | rfl
      · exact le_abs.2 (.inl (by linarith))
      · exact le_abs.2 (.inr (by linarith))
    have hr : 0 ≤ (1 - |z 0|) ^ 2 := by positivity
    rw [h_eq hB hz h1]
    refine (Germ.congr ((HF p s hs z hU hx).mono (K' := M) (A' := M) (c' := 1 / M) (C' := M)
        (by linarith) (by linarith) ?_ ?_) (GF_eq hs (by linarith)) (VF_eq hs (by linarith)))
    · refine mul_le_mul_of_nonneg_right ?_ hr
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · exact mul_le_mul_of_nonneg_right (by linarith) hr
  · obtain ⟨s, hs, hsz, hx, hU⟩ := near_free hB (by linarith) hz hn
    have hqU := (frontier_U hB hq).2
    have h1 : 1 < s * q 1 := by
      have h2 := abs_le.1 (abs_coord_le (z - q) 1)
      have h3 : (z - q) 1 = z 1 - q 1 := rfl
      rw [h3] at h2
      rcases hs with rfl | rfl <;> linarith
    obtain ⟨b1, b2⟩ := hB.b_free p q hq s hs h1
    rw [(GF_eq (B := B) (p := p) hs (by linarith : 0 < s * z 1)).self_of_nhds,
      (VF_eq (B := B) (p := p) hs (by linarith : 0 < s * z 1)).self_of_nhds]
    change |gF s p z - B.Gb p q| ≤ _ ∧ ‖VF s p z - !₂[B.Vb 0 p q, B.Vb 1 p q]‖ ≤ _
    rw [b1, b2, b2]
    exact ⟨hgF s hs z hU q hqU, hvF s hs z hU q hqU⟩
  · exact ((hA' p).1.2 q (frontier_U hB hq).2 q' (frontier_U hB hq').2).trans (by gcongr; linarith)
  · refine (vec_norm_le _).trans ?_
    change |B.Vb 0 p q - B.Vb 0 p q'| + |B.Vb 1 p q - B.Vb 1 p q'| ≤ _
    have m0 := (hB₀' p).1.2 q (frontier_U hB hq).2 q' (frontier_U hB hq').2
    have m1 := (hB₁' p).1.2 q (frontier_U hB hq).2 q' (frontier_U hB hq').2
    have m2 : (B₀ + B₁) * ‖q - q'‖ ≤ M * ‖q - q'‖ := by gcongr; linarith
    linarith
  · have e : comps (B.data p).Vb = fun j ↦ B.Vb j p := comps_two _ _ _ rfl rfl
    rw [e]
    exact HC p hp0 q hq q' hq' hr

end

end Bx

end Confinement
