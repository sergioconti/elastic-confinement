/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.BoxSides
import Confinement.Strips.BoxFree
import Confinement.Strips.BoxChord
import Confinement.Filling.Fill

/-!
# The boxes satisfy the assumptions of the filling lemma

[CM], Section 6.1. The two boxes are treated together. The combinatorial properties, which are
different, are collected in the structure `Kind`; the assumptions (H1)-(H3) of the filling lemma
follow from the bounds in the preceding files.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Bx

open Rect Rect.Pc

/-- The parts of the end. -/
def IsE (i : Pc) : Prop := i = e₁ ∨ i = e₂ ∨ i = e₃

/-- The parts of the seams. -/
def IsS (i : Pc) : Prop := i = lu ∨ i = ll ∨ i = ru ∨ i = rl

lemma isS_or (i : Pc) : IsS i ∨ IsE i := by cases i <;> simp [IsS, IsE]

/-- The slopes of the bump at the ends of the pieces. -/
noncomputable def sl : Pc → Bool → ℝ
  | e₁, true => 1 / 2 | e₂, false => 1 / 2 | e₂, true => -(1 / 2) | e₃, true => -(1 / 2) | _, _ => 0

/-- The admissible pairs of ends, with the angle and the sign. -/
inductive Vtx : Pc × Bool → Pc × Bool → ℝ → ℝ → Prop
  | c₁ : Vtx (lu, false) (e₁, false) (Real.pi / 2) 1
  | c₂ : Vtx (ru, false) (e₃, false) (Real.pi / 2) 1
  | k₁ : Vtx (e₁, true) (e₂, false) Real.pi (-1)
  | k₂ : Vtx (e₂, true) (e₃, true) Real.pi (-1)
  | s₁ : Vtx (lu, false) (ll, false) Real.pi (-1)
  | s₂ : Vtx (ru, false) (rl, false) Real.pi (-1)

/-- The combinatorial part of the data. -/
structure Kind (ι ν : Type) where
  h₀ : ℝ
  φ : ι → Pc
  Φ : Set ℝ²
  Gb : Par → ℝ² → ℝ
  Vb : Fin 2 → Par → ℝ² → ℝ
  fst : ν → ι × Bool
  snd : ν → ι × Bool
  γ : ν → ℝ
  ς : ν → ℝ

/-- The properties which are different for the two boxes. -/
structure Kind.Ok {ι ν : Type} (B : Kind ι ν) : Prop where
  ne : Nonempty ι
  h₀ : B.h₀ = 0 ∨ B.h₀ = -3
  inj : ∀ i j, B.φ i = B.φ j → i = j
  noE : ∀ i, IsE (B.φ i) → B.h₀ = 0
  sub : ∀ i, sd (B.φ i) ⊆ Rect.Ωc B.h₀
  Φ_mem : ∀ q ∈ B.Φ, |q 1| = 3 ∧ |q 0| ≤ 1
  bdry : frontier (Rect.Ω B.h₀) = (⋃ i, sd (B.φ i)) ∪ B.Φ
  foot : ∀ z ∈ Rect.Ω B.h₀, ∀ x : ℝ, (x = -1 ∨ x = 1) → ∃ i, !₂[x, z 1] ∈ sd (B.φ i)
  top : ∀ i, IsS (B.φ i) → pt (B.φ i) true ∈ B.Φ
  ends : ∀ i b, (IsS (B.φ i) ∧ b = true) ∨ ∃ v, (i, b) = B.fst v ∨ (i, b) = B.snd v
  vtx : ∀ v, Vtx (B.φ (B.fst v).1, (B.fst v).2) (B.φ (B.snd v).1, (B.snd v).2) (B.γ v) (B.ς v)
  vtx_inj : ∀ v v', pt (B.φ (B.fst v).1) (B.fst v).2 = pt (B.φ (B.fst v').1) (B.fst v').2 → v = v'
  ucG : UC B.Gb
  ucV : ∀ j, UC (B.Vb j)
  b_free : ∀ p, ∀ q ∈ frontier (Rect.Ω B.h₀), ∀ s : ℝ, (s = 1 ∨ s = -1) → 1 < s * q 1 →
    B.Gb p q = gF s p q ∧ ∀ j, B.Vb j p q = vF s j p q
  b_seam : ∀ p, ∀ q ∈ U, ∀ b, q 0 = ps b → B.Gb p q = sG p b (q 1) ∧
    ∀ j, B.Vb j p q = sV j p b (q 1) + if j = 0 then bR (q 0) else 0
  pos : ∀ q ∈ frontier (Rect.Ω B.h₀), ∀ q' ∈ frontier (Rect.Ω B.h₀), q ≠ q' →
    0 < Gam (B.Gb .ref) (fun j ↦ B.Vb j .ref) q q'
  b_end : B.h₀ = 0 → ∀ p : Par,
    p.Flat → ∀ q : ℝ², q 1 = 0 → B.Gb p q = bf (q 0) ∧ B.Vb 0 p q = bR (q 0) ∧ B.Vb 1 p q = 0

/-- The condition on the parameters: at the end, the crease and the end have the same gradient in
the corners. -/
def Kind.Fits {ι ν : Type} (B : Kind ι ν) (p : Par) : Prop := B.h₀ = 0 → p.Flat

/-- The data of the filling lemma. -/
noncomputable def Kind.data {ι ν : Type} (B : Kind ι ν) (p : Par) : PolyData ι ν where
  Ω := Rect.Ω B.h₀
  F i := Rect.fr (B.φ i)
  ℓ i := ln (B.φ i)
  g i := Gp p (B.φ i)
  V i := Vp p (B.φ i)
  κ i := κp p (B.φ i)
  m i := mp p (B.φ i)
  Φ := B.Φ
  GF z := if 0 < z 1 then gF 1 p z else gF (-1) p z
  VF z := if 0 < z 1 then VF 1 p z else VF (-1) p z
  Gb := B.Gb p
  Vb z := !₂[B.Vb 0 p z, B.Vb 1 p z]
  fst := B.fst
  snd := B.snd
  γ := B.γ
  ς := B.ς

variable {ι ν : Type} {B : Kind ι ν} {p : Par}

/-! ### The ends of the pieces -/

lemma loc_pt (i : Pc) : ((fr i).loc (pt i false) 0 = 0 ∧ (fr i).loc (pt i false) 1 = 0) ∧
    (fr i).loc (pt i true) 0 = ln i ∧ (fr i).loc (pt i true) 1 = 0 := by
  have h := loc_eq (pt i false)
  have h' := loc_eq (pt i true)
  cases i <;> simp only [h, h'] <;> norm_num [pt, ln]

lemma fr_p (e : ι × Bool) : ((B.data p).fr e).p = pt (B.φ e.1) e.2 := by
  obtain ⟨h1, h2⟩ := PolyData.fr_loc (D := B.data p) e (pt (B.φ e.1) e.2)
  change _ = (fr (B.φ e.1)).loc _ 1 at h1
  change _ = bif e.2 then ln (B.φ e.1) - (fr (B.φ e.1)).loc _ 0 else (fr (B.φ e.1)).loc _ 0 at h2
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := loc_pt (B.φ e.1)
  have h3 : ((B.data p).fr e).loc (pt (B.φ e.1) e.2) = 0 := by
    obtain ⟨i, b⟩ := e
    ext j
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [h2]
      cases b
      · exact a1
      · change ln (B.φ i) - _ = 0
        rw [a3, sub_self]
    · rw [h1]
      cases b
      · exact a2
      · exact a4
  have h4 := Frame.norm_loc ((B.data p).fr e) (pt (B.φ e.1) e.2)
  rw [h3, norm_zero] at h4
  exact (sub_eq_zero.1 (norm_eq_zero.1 h4.symm)).symm

/-- The parameters of the derivatives of the exact pairs at the vertices. -/
noncomputable def nk (p : Par) : Pc → Bool → ℝ
  | lu, _ => (p.N false).k | ll, _ => (p.N false).k | ru, _ => -(p.N true).k
  | rl, _ => -(p.N true).k
  | i, b => sl i b

noncomputable def nc (p : Par) : Pc → ℝ
  | lu => (p.N false).c₂ | ll => (p.N false).c₂ | ru => (p.N true).c₂ | rl => (p.N true).c₂ | _ => 0

/-- The crease at a seam, near the point `η = 0`. -/
lemma deriv_seam (N : Nr) (hN : N.w ≠ 0) (e : Bool) (s r : ℝ) {z₀ : ℝ²} (h0 : z₀ 0 = ps e)
    (h1 : z₀ 1 = 0) : HasFDerivAt (fun z : ℝ² ↦ N.g s (1 - ps e * z 0) (z 1))
    ((-ps e * N.k) • co 0) z₀ ∧ HasFDerivAt (fun z : ℝ² ↦ N.v₀ (-ps e) s (1 - ps e * z 0) (z 1) + r)
    ((N.k ^ 2) • co 0 + N.c₂ • co 1) z₀ ∧
    HasFDerivAt (fun z : ℝ² ↦ N.v₁ (-ps e) (1 - ps e * z 0) (z 1)) ((-N.c₂) • co 0) z₀ := by
  have hx := hasFDerivAt_co 0 z₀
  have hη := hasFDerivAt_co 1 z₀
  have hps := ps_sq e
  have hy : HasFDerivAt (fun z : ℝ² ↦ 1 - ps e * z 0) (-(ps e • co 0)) z₀ :=
    (hx.const_mul (ps e)).const_sub 1
  have hy0 : 1 - ps e * z₀ 0 = 0 := by rw [h0, hps, sub_self]
  have hL := hη.sub (hy.const_mul N.b)
  have hL0 : z₀ 1 - N.b * (1 - ps e * z₀ 0) = 0 := by rw [hy0, h1, mul_zero, sub_self]
  obtain ⟨W', hW⟩ :
      ∃ W' : ℝ² →L[ℝ] ℝ, HasFDerivAt (fun z : ℝ² ↦ (N.w + N.a * (1 - ps e * z 0))⁻¹) W' z₀ := by
    have hne : N.w + N.a * (1 - ps e * z₀ 0) ≠ 0 := by rwa [hy0, mul_zero, add_zero]
    exact ⟨_, (hasDerivAt_inv hne).comp_hasFDerivAt z₀ ((hy.const_mul N.a).const_add N.w)⟩
  have pw : ∀ n m : ℕ, HasFDerivAt (fun z : ℝ² ↦ (z 1 - N.b * (1 - ps e * z 0)) ^ (n + 2) *
      (N.w + N.a * (1 - ps e * z 0))⁻¹ ^ m) (0 : ℝ² →L[ℝ] ℝ) z₀ := fun n m ↦ by
    refine ((hL.pow (n + 2)).mul (hW.pow m)).congr_fderiv ?_
    simp only [Pi.sub_apply]
    rw [hL0]
    ext v
    simp
  have p2 := pw 0 1
  simp only [pow_one, zero_add] at p2
  have p3 := pw 1 2
  have p4 := pw 2 3
  refine ⟨?_, ?_, ?_⟩
  · refine ((((p2.mul_const (1 / 2)).const_mul s).add (hy.const_mul N.k)).congr_fderiv
      ?_).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    · ext v
      simp
      ring
    · simp only [Nr.g, Pi.add_apply]
      ring
  · refine (((((((p2.const_mul (s * N.k)).sub (p3.const_mul (N.b / 3))).sub (p4.const_mul (N.a /
      12))).add (hy.const_mul (N.k ^ 2))).const_mul (-ps e)).add (hη.const_mul N.c₂)).add_const
      (N.c₀ + r)).congr_fderiv ?_ |>.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    · ext v
      simp
      linear_combination (N.k ^ 2 * v 0) * hps
    · simp only [Nr.v₀, Pi.add_apply, Pi.sub_apply]
      ring
  · refine (((p3.mul_const (1 / 3)).add (hy.const_mul (ps e * N.c₂))).add_const N.c₁).congr_fderiv
      ?_ |>.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    · ext v
      simp
      linear_combination (N.c₂ * v 0) * hps
    · simp only [Nr.v₁, Pi.add_apply]
      ring

/-- The derivatives of the exact pairs at the vertices. -/
lemma deriv_end (i : Pc) (b : Bool) (h : IsE i ∨ b = false) :
    HasFDerivAt (fun z ↦ Gp p i ((fr i).loc z)) (nk p i b • co 0) (pt i b) ∧
    HasFDerivAt ((fr i).pull (Vp p i))
    (((nk p i b ^ 2) • co 0 + nc p i • co 1 : ℝ² →L[ℝ] ℝ).smulRight (!₂[1, 0] : ℝ²) +
    ((-nc p i) • co 0 : ℝ² →L[ℝ] ℝ).smulRight (!₂[0, 1] : ℝ²)) (pt i b) := by
  have hv : ∀ {f f' : ℝ² → ℝ} {L L' : ℝ² →L[ℝ] ℝ} {q : ℝ²},
      HasFDerivAt f L q → HasFDerivAt f' L' q → HasFDerivAt (fun z ↦ (!₂[f z, f' z] : ℝ²))
      (L.smulRight (!₂[1, 0] : ℝ²) + L'.smulRight (!₂[0, 1] : ℝ²)) q :=
    fun {f f' L L' q} hf hf' ↦ by
      refine ((hf.smul_const (!₂[1, 0] : ℝ²)).add
        (hf'.smul_const (!₂[0, 1] : ℝ²))).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
      ext j
      revert j
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp
  rcases isS_or i with hi | hi
  · have hb : b = false := h.resolve_left (by rcases hi with rfl | rfl | rfl | rfl <;> simp [IsE])
    subst hb
    have hp1 : pt i false 1 = 0 := by rcases hi with rfl | rfl | rfl | rfl <;> simp [pt]
    have hp0 : pt i false 0 = ps (se i) := by
      rcases hi with rfl | rfl | rfl | rfl <;> simp [pt, ps, se]
    have hk : nk p i false = -ps (se i) * (p.N (se i)).k := by
      rcases hi with rfl | rfl | rfl | rfl <;> simp [nk, ps, se]
    have hc : nc p i = (p.N (se i)).c₂ := by rcases hi with rfl | rfl | rfl | rfl <;> simp [nc, se]
    have hR : ∀ x, qR i x = qR i 0 := fun x ↦ by rcases hi with rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨d1, d2, d3⟩ :=
      deriv_seam (p.N (se i)) (by linarith [(w_inv p (se i)).1]) (se i) (sg i) (qR i 0) hp0 hp1
    rw [hk, hc]
    constructor
    · rw [funext (gw_seam p i hi)]
      exact d1
    · rw [funext (Vw_seam p i hi)]
      simp only [hR]
      rw [show (-ps (se i) * (p.N (se i)).k) ^ 2 =
        (p.N (se i)).k ^ 2 by linear_combination ((p.N (se i)).k ^ 2) * ps_sq (se i)]
      exact hv d2 d3
  · rw [funext (gw_end p i hi), funext (Vw_end p i hi)]
    have hx := hasFDerivAt_co 0 (pt i b)
    have hx1 := hasDerivAt_id' (pt i b 0)
    have hk : nk p i b = sl i b := by rcases hi with rfl | rfl | rfl <;> rfl
    have hc : nc p i = 0 := by rcases hi with rfl | rfl | rfl <;> rfl
    have k : HasDerivAt (qf i) (sl i b) (pt i b 0) ∧ HasDerivAt (qR i) (sl i b ^ 2) (pt i b 0) := by
      rcases hi with rfl | rfl | rfl
      · refine ⟨(((hx1.add_const 1).pow 2).div_const 2).congr_deriv ?_,
          (((hx1.add_const 1).pow 3).div_const 3).congr_deriv ?_⟩ <;> cases b <;> norm_num [pt, sl]
      · refine ⟨(((hx1.pow 2).div_const 2).const_sub (1 / 4)).congr_deriv ?_,
          (((hx1.pow 3).div_const 3).const_add (1 / 12)).congr_deriv ?_⟩ <;> cases b <;>
          norm_num [pt, sl]
      · refine ⟨(((hx1.const_sub 1).pow 2).div_const 2).congr_deriv ?_,
          ((((hx1.const_sub 1).pow 3).div_const 3).const_sub (1 / 6)).congr_deriv ?_⟩ <;>
          cases b <;> norm_num [pt, sl]
    rw [hk, hc]
    refine ⟨k.1.comp_hasFDerivAt (pt i b) hx, ?_⟩
    refine (hv (k.2.comp_hasFDerivAt (pt i b) hx) (hasFDerivAt_const (0 : ℝ) (pt i b))).congr_fderiv
      ?_
    ext v j
    simp

/-! ### The vertices -/

lemma pt_vtx {i j : Pc} {a b : Bool} {γ ς : ℝ} (h : Vtx (i, a) (j, b) γ ς) :
    pt i a = pt j b ∧ (IsE i ∨ a = false) ∧ (IsE j ∨ b = false) ∧ |pt i a 1| < 1 := by
  cases h <;> refine ⟨rfl, by simp [IsE], by simp [IsE], by simp [pt]⟩

/-- The gradients at the two sides of a vertex. -/
lemma nk_vtx {i j : Pc} {a b : Bool} {γ ς : ℝ} (h : Vtx (i, a) (j, b) γ ς) (hp : IsE j → p.Flat) :
    nk p i a = nk p j b ∧ nc p i = nc p j := by
  cases h
  · obtain ⟨h1, -, -, h2⟩ := hp (by simp [IsE]) false
    exact ⟨h1, h2⟩
  · obtain ⟨h1, -, -, h2⟩ := hp (by simp [IsE]) true
    exact ⟨by simp [nk, h1, sl], h2⟩
  all_goals exact ⟨rfl, rfl⟩

/-- The first coordinate at an end. -/
noncomputable def lc (i : Pc) (b : Bool) (z : ℝ²) : ℝ :=
  bif b then ln i - (fr i).loc z 0 else (fr i).loc z 0

lemma vtx_loc {i j : Pc} {a b : Bool} {γ ς : ℝ} (h : Vtx (i, a) (j, b) γ ς) (z : ℝ²) :
    lc j b z = Real.cos γ * lc i a z + Real.sin γ * (fr i).loc z 1 ∧
      (fr j).loc z 1 = Real.sin γ * lc i a z - Real.cos γ * (fr i).loc z 1 := by
  have hl := loc_eq z
  cases h <;> simp [lc, hl, ln] <;> ring

lemma vtx_curv (p : Par) {i j : Pc} {a b : Bool} {γ ς : ℝ} (h : Vtx (i, a) (j, b) γ ς) :
    |κp p i 0 - ς * κp p j 0| ≤ 3 * p.δ := by
  have h1 := (w_inv p false).2.2
  have h2 := (w_inv p true).2.2
  have hd := p.hδ
  cases h <;> simp only [κp, sm, seamP, endP, sg, one_mul, neg_mul, neg_neg, sub_neg_eq_add,
    inv_one] <;> first | linarith | (norm_num; linarith)

lemma vtx_ker (p : Par) {i j : Pc} {a b : Bool} {γ ς : ℝ} (h : Vtx (i, a) (j, b) γ ς) :
    |mp p i (bif a then ln i else 0)| ≤ 3 * p.δ ∧ |mp p j (bif b then ln j else 0)| ≤ 3 * p.δ := by
  have h1 := (p.hN false).b
  have h2 := (p.hN true).b
  have hd := p.hδ
  cases h <;> constructor <;> simp [mp, sm, seamP, endP] <;> linarith

lemma vtx_type {M : ℝ} (hM : 4 ≤ M) {i j : Pc} {a b : Bool} {γ ς : ℝ} (h : Vtx (i, a) (j, b) γ ς) :
    VType (1 / M) γ ς := by
  have h1 : 1 / M ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hM
  have h2 := Real.pi_gt_three
  cases h
  · exact .inl ⟨by linarith, by linarith, rfl⟩
  · exact .inl ⟨by linarith, by linarith, rfl⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-! ### The region near the free part -/

section Near

variable (hB : B.Ok)
include hB

lemma near_free {M : ℝ} (hM : 4 ≤ M) {z : ℝ²}
    (hz : z ∈ Rect.Ω B.h₀) (hn : z ∈ (B.data p).nearΦ (1 / M)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 2 < s * z 1 ∧ |z 0| < 1 ∧ z ∈ U := by
  obtain ⟨q, hq, hzq⟩ := hn
  have h1 : 1 / M ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hM
  obtain ⟨h3, -⟩ := hB.Φ_mem q hq
  have h4 : |z 1 - q 1| ≤ ‖z - q‖ := abs_coord_le (z - q) 1
  have h5 := abs_le.1 h4
  have hx : |z 0| < 1 := abs_lt.2 hz.1
  have hU : z ∈ U := by
    refine ⟨by linarith, abs_lt.2 ⟨?_, by linarith [hz.2.2]⟩⟩
    rcases hB.h₀ with h | h <;> linarith [hz.2.1]
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3) |>.1 h3 with h | h
  · exact ⟨1, .inl rfl, by linarith, hx, hU⟩
  · exact ⟨-1, .inr rfl, by linarith, hx, hU⟩

omit hB in
lemma GF_eq {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℝ²} (hz : 0 < s * z 1) :
    (B.data p).GF =ᶠ[𝓝 z] gF s p := by
  rcases hs with rfl | rfl
  · have h : 0 < z 1 := by linarith
    filter_upwards [(co 1).continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact ite_eq_left hy
  · have h : z 1 < 0 := by linarith
    filter_upwards [(co 1).continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact ite_eq_right (not_lt.2 (le_of_lt hy))

omit hB in
lemma VF_eq {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℝ²} (hz : 0 < s * z 1) :
    (B.data p).VF =ᶠ[𝓝 z] VF s p := by
  rcases hs with rfl | rfl
  · have h : 0 < z 1 := by linarith
    filter_upwards [(co 1).continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact ite_eq_left hy
  · have h : z 1 < 0 := by linarith
    filter_upwards [(co 1).continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact ite_eq_right (not_lt.2 (le_of_lt hy))

/-- The distance to the exact sides. -/
lemma h_eq {z : ℝ²} (hz : z ∈ Rect.Ω B.h₀) (h2 : 1 ≤ |z 1|) : (B.data p).h z = 1 - |z 0| := by
  have hx : |z 0| < 1 := abs_lt.2 hz.1
  have hf : ∀ x : ℝ, (x = -1 ∨ x = 1) → !₂[x, z 1] ∈ (B.data p).ex := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hB.foot z hz x hx
    exact mem_iUnion.2 ⟨i, hi⟩
  have hd : ∀ x : ℝ, ‖z - !₂[x, z 1]‖ ≤ |z 0 - x| := fun x ↦ by
    refine (vec_norm_le _).trans ?_
    change |z 0 - x| + |z 1 - z 1| ≤ _
    simp
  refine le_antisymm ?_ ?_
  · rcases le_total 0 (z 0) with h | h
    · refine (infDist_le_dist_of_mem (hf 1 (.inr rfl))).trans ?_
      rw [dist_eq_norm]
      refine (hd 1).trans ?_
      rw [abs_of_nonpos (by linarith [hz.1.2]), abs_of_nonneg h]
      linarith
    · refine (infDist_le_dist_of_mem (hf (-1) (.inl rfl))).trans ?_
      rw [dist_eq_norm]
      refine (hd (-1)).trans ?_
      rw [abs_of_nonneg (by linarith [hz.1.1]), abs_of_nonpos h]
      linarith
  · refine (le_infDist ⟨_, hf 1 (.inr rfl)⟩).2 fun q hq ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    change q ∈ sd (B.φ i) at hi
    rw [dist_eq_norm]
    have g0 : |z 0 - q 0| ≤ ‖z - q‖ := abs_coord_le (z - q) 0
    have g1 : |z 1 - q 1| ≤ ‖z - q‖ := abs_coord_le (z - q) 1
    have hm := mem_sd q
    have n0 := abs_nonneg (z 0)
    have s1 : |q 0| = 1 ∨ q 1 = 0 := by
      generalize B.φ i = j at hi
      cases j <;> simp only [hm] at hi
      · left; rw [hi.1]; simp
      · left; rw [hi.1]; simp
      · left; rw [hi.1]; simp
      · left; rw [hi.1]; simp
      · exact .inr hi.1
      · exact .inr hi.1
      · exact .inr hi.1
    rcases s1 with h | h
    · have := abs_sub_abs_le_abs_sub (q 0) (z 0)
      rw [abs_sub_comm] at this
      linarith
    · rw [h, sub_zero] at g1
      linarith

/-- **(H3)**, next to the seams. -/
lemma free_side_p {M : ℝ} (hM : 8 ≤ M) (i : ι) {z : ℝ²}
    (hz : z ∈ Rect.Ω B.h₀) (hn : z ∈ (B.data p).nearΦ (1 / M))
    (h0 : 0 ≤ (fr (B.φ i)).loc z 0) (h1 : (fr (B.φ i)).loc z 1 < 1 / M) :
    |(B.data p).GF z - (B.data p).gw i z| ≤ M * (fr (B.φ i)).loc z 1 ^ 2 ∧
    ‖fderiv ℝ (B.data p).GF z - fderiv ℝ ((B.data p).gw i) z‖ ≤ M * (fr (B.φ i)).loc z 1 ∧
    ‖(B.data p).VF z - (B.data p).Vw i z - (2 * ((B.data p).GF z - (B.data p).gw i z)) •
    gradv (fderiv ℝ ((B.data p).gw i) z)‖ ≤ M * (fr (B.φ i)).loc z 1 ^ 3 := by
  obtain ⟨s, hs, hsz, hx, hU⟩ := near_free (p := p) hB (by linarith) hz hn
  have hM1 : 1 / M ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hM
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hG := GF_eq (B := B) (p := p) hs (by linarith : 0 < s * z 1)
  have hV := (VF_eq (B := B) (p := p) hs (by linarith : 0 < s * z 1)).self_of_nhds
  -- the piece is a part of a seam, with the sign `s`
  have key : IsS (B.φ i) ∧ sg (B.φ i) = s ∧ ∃ y : ℝ, y = (fr (B.φ i)).loc z 1 ∧ 0 < y ∧
      (z 0 = -1 + y ∧ qR (B.φ i) (z 0) = 0 ∨ z 0 = 1 - y ∧ qR (B.φ i) (z 0) = 1 / 6) ∧
      1 - ps (se (B.φ i)) * z 0 = y := by
    have hl := loc_eq z
    have hE : IsE (B.φ i) → 0 < z 1 := fun h ↦ by
      have := hz.2.1
      rwa [hB.noE i h] at this
    obtain ⟨⟨x1, x2⟩, -⟩ := hz
    generalize B.φ i = j at h0 h1 hE
    cases j <;> simp only [hl] at h0 h1 ⊢ <;> rcases hs with rfl | rfl <;>
      first
      | (exfalso; linarith)
      | exact ⟨by simp [IsS], rfl, _, rfl, by linarith, .inl ⟨by ring, rfl⟩,
          by simp only [ps, se, Bool.cond_true, Bool.cond_false]; ring⟩
      | exact ⟨by simp [IsS], rfl, _, rfl, by linarith, .inr ⟨by ring, rfl⟩,
          by simp only [ps, se, Bool.cond_true]; ring⟩
      | (have hp := hE (by simp [IsE]); exfalso; linarith)
  obtain ⟨hS, hsg, y, hy, hy0, hcase, hye⟩ := key
  rw [← hy] at h1 ⊢
  -- the bump
  have hbump :
      bf (z 0) = y ^ 2 / 2 ∧ |bb (z 0)| = y ∧ |Box.Rm (z 0) - qR (B.φ i) (z 0)| = y ^ 3 / 6 := by
    rcases hcase with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e', e]
      rcases bump_cases (-1 + y) with h | ⟨h, g1, g2, g3, g4⟩ | h | h | h
      · linarith
      · rw [Box.Rm, g1, g2, g3, g4]
        refine ⟨by ring, by rw [abs_of_pos] <;> linarith, ?_⟩
        rw [show (1 + (-1 + y)) ^ 3 / 3 / 4 + (1 + (-1 + y)) ^ 3 / 6 / 2 - 0 = y ^ 3 / 6 by ring,
          abs_of_pos (by positivity)]
      all_goals linarith
    · rw [e', e]
      rcases bump_cases (1 - y) with h | h | h | ⟨h, g1, g2, g3, g4⟩ | h
      · linarith
      · linarith
      · linarith
      · rw [Box.Rm, g1, g2, g3, g4]
        refine ⟨by ring, by rw [abs_neg, abs_of_pos] <;> linarith, ?_⟩
        rw [show (1 / 6 - (1 - (1 - y)) ^ 3 / 3) / 4 + (1 / 4 - (1 - (1 - y)) ^ 3 / 6) / 2 - 1 / 6 =
          -(y ^ 3 / 6) by ring, abs_neg, abs_of_pos (by positivity)]
      · linarith
  obtain ⟨k1, k2, k3⟩ := hbump
  -- the old crease is exact near `z`
  have hex : ∀ᶠ w in 𝓝 z, w ∈ U ∧ 1 / 4 ≤ ps (se (B.φ i)) * w 0 := by
    refine Filter.Eventually.and (isOpen_U.mem_nhds hU) ?_
    have h : (1 / 4 : ℝ) < ps (se (B.φ i)) * z 0 := by linarith
    exact ((continuous_const.mul (co 0).continuous).continuousAt.eventually (lt_mem_nhds h)).mono
      fun x hx ↦ le_of_lt hx
  have hgw : (B.data p).gw i =ᶠ[𝓝 z] gC s p := hex.mono fun w hw ↦ by
    refine (gw_seam p _ hS w).trans ?_
    rw [hsg]
    exact (p.ex s hs _ w hw.1 hw.2).1.symm
  obtain ⟨-, x2, x3⟩ := p.ex s hs _ z hU hex.self_of_nhds.2
  have hVw : (B.data p).Vw i z = !₂[vC s 0 p z + qR (B.φ i) (z 0), vC s 1 p z] := by
    refine (Vw_seam p _ hS z).trans ?_
    rw [hsg, ← x2, ← x3, vC, vC]
    simp only [ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false, zero_add]
  have hdiff : (B.data p).GF z - gC s p z = s * (y ^ 2 / 4) := by
    rw [hG.self_of_nhds, gF, k1]
    ring
  have hy2 : 0 ≤ y ^ 2 := by positivity
  have hy3 : 0 < y ^ 3 := by positivity
  rw [hgw.fderiv_eq, hgw.self_of_nhds, hVw, hG.fderiv_eq, hdiff, (hasFDerivAt_gF hs hU).fderiv, hV]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, hsa, one_mul, abs_of_nonneg (by positivity)]
    nlinarith
  · have e : fderiv ℝ (gC s p) z + (s * (bb (z 0) / 2)) • co 0 - fderiv ℝ (gC s p) z =
        ((s * (bb (z 0) / 2)) • co 0 + (0 : ℝ) • co 1 : ℝ² →L[ℝ] ℝ) := by
      module
    rw [e]
    refine (norm_two_le _ _).trans ?_
    rw [abs_zero, add_zero, abs_mul, hsa, one_mul, abs_div, k2, abs_two]
    nlinarith
  · refine (vec_norm_le _).trans ?_
    have a0 : (VF s p z - !₂[vC s 0 p z + qR (B.φ i) (z 0), vC s 1 p z] - (2 * (s * (y ^ 2 / 4))) •
        gradv (fderiv ℝ (gC s p) z)) 0 = Box.Rm (z 0) - qR (B.φ i) (z 0) := by
      change vF s 0 p z - (vC s 0 p z + qR (B.φ i) (z 0)) -
        2 * (s * (y ^ 2 / 4)) * fderiv ℝ (gC s p) z (e 0) = _
      rw [dC_eq hs hU, vF, k1]
      simp only [ite_true]
      ring
    have a1 : (VF s p z - !₂[vC s 0 p z + qR (B.φ i) (z 0), vC s 1 p z] - (2 * (s * (y ^ 2 / 4))) •
        gradv (fderiv ℝ (gC s p) z)) 1 = 0 := by
      change vF s 1 p z - vC s 1 p z - 2 * (s * (y ^ 2 / 4)) * fderiv ℝ (gC s p) z (e 1) = _
      rw [dC_eq hs hU, vF, k1]
      simp only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
      ring
    rw [a0, a1, abs_zero, add_zero, k3]
    nlinarith

end Near

end Bx

end Confinement
