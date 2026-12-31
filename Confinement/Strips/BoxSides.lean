/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.BoxPair
import Confinement.Strips.Rect

/-!
# The exact sides of the boxes, in the coordinates of the box

[CM], Section 6.1, assumptions (H1) and (H2). The pieces are `Rect.Pc`: the upper and the lower part
of the two seams, and the three parts of the end. All of them are in the family of `Seams.lean`.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Bx

open Rect Rect.Pc

/-- The parameters of the pieces. -/
def sg : Pc → ℝ
  | lu => 1 | ll => -1 | ru => 1 | rl => -1 | e₁ => 1 | e₂ => -1 | e₃ => 1

noncomputable def of : Pc → ℝ
  | e₂ => 1 / 2 | _ => 0

noncomputable def ht : Pc → ℝ
  | e₂ => 1 / 4 | _ => 0

noncomputable def ln : Pc → ℝ
  | e₁ => 1 / 2 | e₂ => 1 | e₃ => 1 / 2 | _ => 3

/-- The seam which contains the piece. -/
def se : Pc → Bool
  | ru => true | rl => true | _ => false

noncomputable def cv : Pc → ℝ
  | e₂ => 1 / 12 | e₃ => -(1 / 6) | _ => 0

/-- The parameters of the exact pair. -/
noncomputable def seamP (N : Nr) (s t r : ℝ) : Seam where
  s := s
  a := 0
  z₀ := N.w
  z₁ := N.a
  b := s * N.b
  k := N.k
  g₀ := 0
  c₀ := s * N.c₁
  c₁ := t * (N.c₀ + r)
  c₂ := -(s * t * N.c₂)

noncomputable def endP (i : Pc) : Seam where
  s := sg i
  a := of i
  z₀ := 1
  z₁ := 0
  b := 0
  k := 0
  g₀ := ht i
  c₀ := cv i
  c₁ := 0
  c₂ := 0

noncomputable def sm (p : Par) : Pc → Seam
  | lu => seamP (p.N false) 1 1 0 | ll => seamP (p.N false) (-1) 1 0
  | ru => seamP (p.N true) 1 (-1) (1 / 6) | rl => seamP (p.N true) (-1) (-1) (1 / 6)
  | e₁ => endP e₁ | e₂ => endP e₂ | e₃ => endP e₃

/-- The scalar and the vector field of a piece, in its coordinates. -/
noncomputable def Gp (p : Par) (i : Pc) : ℝ² → ℝ := (sm p i).G
noncomputable def Vp (p : Par) (i : Pc) : ℝ² → ℝ² := (sm p i).V

noncomputable def κp (p : Par) (i : Pc) : ℝ → ℝ := fun _ ↦ (sm p i).s * (sm p i).z₀⁻¹
noncomputable def mp (p : Par) (i : Pc) : ℝ → ℝ :=
  fun x ↦ -((sm p i).b + (sm p i).z₁ * ((x - (sm p i).a) * (sm p i).z₀⁻¹))

lemma sg_or (i : Pc) : sg i = 1 ∨ sg i = -1 := by cases i <;> simp [sg]

lemma of_mem (i : Pc) : 0 ≤ of i ∧ of i ≤ 1 := by cases i <;> norm_num [of]

lemma ln_mem (i : Pc) : 1 / 2 ≤ ln i ∧ ln i ≤ 3 := by cases i <;> norm_num [ln]

lemma seamP_ok (p : Par) (e : Bool) {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (r : ℝ) :
    (seamP (p.N e) s t r).Ok := by
  obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := p.hN e
  have hd := p.hδ1
  have s1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have t1 : |t| = 1 := by rcases ht with rfl | rfl <;> simp
  refine ⟨hs, by norm_num [seamP], h1.trans (by linarith), h2.trans (by linarith), ?_,
    h4.trans (by linarith), ?_⟩
  · change |s * (p.N e).b| ≤ 1
    rw [abs_mul, s1, one_mul]
    linarith
  · change |-(s * t * (p.N e).c₂)| ≤ 1
    rw [abs_neg, abs_mul, abs_mul, s1, t1, one_mul, one_mul]
    linarith

lemma endP_ok (i : Pc) : (endP i).Ok := ⟨sg_or i, of_mem i, by norm_num [endP], by
    norm_num [endP], by norm_num [endP], by norm_num [endP], by norm_num [endP]⟩

lemma sm_ok (p : Par) (i : Pc) : (sm p i).Ok := by
  cases i
  exacts [seamP_ok p _ (.inl rfl) (.inl rfl) _,
    seamP_ok p _ (.inr rfl) (.inl rfl) _, seamP_ok p _ (.inl rfl) (.inr rfl) _,
    seamP_ok p _ (.inr rfl) (.inr rfl) _, endP_ok _, endP_ok _, endP_ok _]

/-- **(H1)** -/
theorem side_p : ∃ M₀ : ℝ, 1 ≤ M₀ ∧
    ∀ M, M₀ ≤ M → ∀ (p : Par) (i : Pc), Side M (ln i) (Gp p i) (Vp p i) (κp p i) (mp p i) := by
  obtain ⟨M₀, h1, h2⟩ := Seam.side
  exact ⟨M₀, h1, fun M hM p i ↦ h2 M hM _ _ (sm_ok p i) (ln_mem i).2⟩

/-- The quadratic parts of the bump. -/
noncomputable def qf : Pc → ℝ → ℝ
  | e₁ => fun X ↦ (X + 1) ^ 2 / 2 | e₂ => fun X ↦ 1 / 4 - X ^ 2 / 2 | e₃ => fun X ↦ (1 - X) ^ 2 / 2
  | _ => fun _ ↦ 0

/-- **The scalars in the coordinates of the box.** -/
lemma gw_seam (p : Par) (i : Pc) (h : i = lu ∨ i = ll ∨ i = ru ∨ i = rl) (z : ℝ²) :
    Gp p i ((fr i).loc z) = (p.N (se i)).g (sg i) (1 - ps (se i) * z 0) (z 1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨d0, d1⟩, -⟩ := loc_eq z
  rcases h with rfl | rfl | rfl | rfl <;> simp only [Gp, sm, seamP, Seam.G, Seam.u, Seam.w, Seam.ζ,
    Nr.g, sg, se, ps, Bool.cond_true, Bool.cond_false, a0, a1, b0, b1, c0, c1, d0, d1] <;> ring_nf

lemma gw_end (p : Par) (i : Pc) (h : i = e₁ ∨ i = e₂ ∨ i = e₃)
    (z : ℝ²) : Gp p i ((fr i).loc z) = qf i (z 0) := by
  obtain ⟨-, -, -, -, ⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := loc_eq z
  rcases h with rfl | rfl | rfl <;> simp only [Gp, sm, endP, Seam.G, Seam.u, Seam.w, Seam.ζ, sg, of,
    ht, a0, a1, b0, b1, c0, c1, qf] <;> norm_num; ring

/-- The primitives of the squares. -/
noncomputable def qR : Pc → ℝ → ℝ
  | e₁ => fun X ↦ (X + 1) ^ 3 / 3 | e₂ => fun X ↦ 1 / 12 + X ^ 3 / 3
  | e₃ => fun X ↦ 1 / 6 - (1 - X) ^ 3 / 3
  | lu => fun _ ↦ 0 | ll => fun _ ↦ 0 | ru => fun _ ↦ 1 / 6 | rl => fun _ ↦ 1 / 6

lemma pull_eq {F : Frame} {V : ℝ² → ℝ²} {z w : ℝ²} (h : V (F.loc z) = F.R w) : F.pull V z = w := by
  rw [Frame.pull, h, LinearIsometryEquiv.symm_apply_apply]

lemma R_eq (w : ℝ²) : ((fr lu).R w 0 = w 1 ∧ (fr lu).R w 1 = w 0) ∧
    ((fr ll).R w 0 = -w 1 ∧ (fr ll).R w 1 = w 0) ∧ ((fr ru).R w 0 = w 1 ∧ (fr ru).R w 1 = -w 0) ∧
    ((fr rl).R w 0 = -w 1 ∧ (fr rl).R w 1 = -w 0) ∧ ((fr e₁).R w 0 = w 0 ∧ (fr e₁).R w 1 = w 1) ∧
    ((fr e₂).R w 0 = w 0 ∧ (fr e₂).R w 1 = w 1) ∧ ((fr e₃).R w 0 = -w 0 ∧ (fr e₃).R w 1 = w 1) := by
  simp only [fr, rot, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq,
    (sw_c _).1, (sw_c _).2, (nx_c _).1, (nx_c _).2, (ny_c _).1, (ny_c _).2, and_self]

/-- **The vector fields in the coordinates of the box.** -/
lemma Vw_seam (p : Par) (i : Pc) (h : i = lu ∨ i = ll ∨ i = ru ∨ i = rl) (z : ℝ²) :
    (fr i).pull (Vp p i) z = !₂[(p.N (se i)).v₀ (-ps (se i)) (sg i) (1 - ps (se i) * z 0) (z 1) +
    qR i (z 0), (p.N (se i)).v₁ (-ps (se i)) (1 - ps (se i) * z 0) (z 1)] := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨d0, d1⟩, -⟩ := loc_eq z
  obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, ⟨r5, r6⟩, ⟨r7, r8⟩, -⟩ :=
    R_eq !₂[(p.N (se i)).v₀ (-ps (se i)) (sg i) (1 - ps (se i) * z 0) (z 1) + qR i (z 0),
      (p.N (se i)).v₁ (-ps (se i)) (1 - ps (se i) * z 0) (z 1)]
  refine pull_eq (PiLp.ext fun j ↦ ?_)
  rcases h with rfl | rfl | rfl | rfl <;> revert j <;> refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    simp only [r1, r2, r3, r4, r5, r6, r7, r8] <;>
    simp only [Vp, sm, seamP, Seam.V, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Seam.V₀, Seam.V₁, Seam.u, Seam.w, Seam.ζ, Nr.v₀, Nr.v₁, sg, se, ps, Bool.cond_true,
    Bool.cond_false, a0, a1, b0, b1, c0, c1, d0, d1, qR] <;> ring_nf

lemma Vw_end (p : Par) (i : Pc) (h : i = e₁ ∨ i = e₂ ∨ i = e₃) (z : ℝ²) :
    (fr i).pull (Vp p i) z = !₂[qR i (z 0), 0] := by
  obtain ⟨-, -, -, -, ⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := loc_eq z
  obtain ⟨-, -, -, -, ⟨r1, r2⟩, ⟨r3, r4⟩, ⟨r5, r6⟩⟩ := R_eq !₂[qR i (z 0), 0]
  refine pull_eq (PiLp.ext fun j ↦ ?_)
  rcases h with rfl | rfl | rfl <;> revert j <;> refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    simp only [r1, r2, r3, r4, r5, r6] <;> norm_num [Vp, sm, endP, sg, Seam.V, Seam.V₀, Seam.V₁,
    Seam.u, Seam.w, Seam.ζ, of, cv, a0, a1, b0, b1, c0, c1, qR] <;> ring

/-! ### The pieces as sets -/

/-- A piece. -/
def sd (i : Pc) : Set ℝ² := {z | (fr i).loc z 1 = 0 ∧ 0 ≤ (fr i).loc z 0 ∧ (fr i).loc z 0 ≤ ln i}

/-- The initial and the final point. -/
noncomputable def pt (i : Pc) (b : Bool) : ℝ² :=
  match i, b with
  | lu, false => !₂[-1, 0] | ll, false => !₂[-1, 0] | ru, false => !₂[1, 0] | rl, false => !₂[1, 0]
  | e₁, false => !₂[-1, 0] | e₂, false => !₂[-(1 / 2), 0] | e₃, false => !₂[1, 0]
  | lu, true => !₂[-1, 3] | ll, true => !₂[-1, -3] | ru, true => !₂[1, 3] | rl, true => !₂[1, -3]
  | e₁, true => !₂[-(1 / 2), 0] | e₂, true => !₂[1 / 2, 0] | e₃, true => !₂[1 / 2, 0]

lemma mem_sd (z : ℝ²) : (z ∈ sd lu ↔ z 0 = -1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 3) ∧
    (z ∈ sd ll ↔ z 0 = -1 ∧ -3 ≤ z 1 ∧ z 1 ≤ 0) ∧ (z ∈ sd ru ↔ z 0 = 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 3) ∧
    (z ∈ sd rl ↔ z 0 = 1 ∧ -3 ≤ z 1 ∧ z 1 ≤ 0) ∧ (z ∈ sd e₁ ↔ z 1 = 0 ∧ -1 ≤ z 0 ∧ z 0 ≤ -(1 / 2)) ∧
    (z ∈ sd e₂ ↔ z 1 = 0 ∧ -(1 / 2) ≤ z 0 ∧ z 0 ≤ 1 / 2) ∧
    (z ∈ sd e₃ ↔ z 1 = 0 ∧ 1 / 2 ≤ z 0 ∧ z 0 ≤ 1) := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨d0, d1⟩, ⟨e0, e1⟩, ⟨f0, f1⟩, ⟨g0, g1⟩⟩ := loc_eq z
  simp only [sd, mem_ofPred_eq, a0, a1, b0, b1, c0, c1, d0, d1, e0, e1, f0, f1, g0, g1, ln]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> rintro ⟨h1, h2, h3⟩ <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **The separation of the pieces.** -/
theorem sep_p (i j : Pc) (h : i ≠ j) {q q' : ℝ²} (hq : q ∈ sd i) (hq' : q' ∈ sd j) :
    1 / 2 ≤ ‖q - q'‖ ∨ ∃ a b, pt i a = pt j b ∧ ‖q - pt i a‖ ≤ ‖q - q'‖ := by
  have A0 := abs_le.1 (abs_coord_le (q - q') 0)
  have A1 := abs_le.1 (abs_coord_le (q - q') 1)
  have e0 : (q - q') 0 = q 0 - q' 0 := rfl
  have e1 : (q - q') 1 = q 1 - q' 1 := rfl
  rw [e0] at A0
  rw [e1] at A1
  have key : ∀ x y : ℝ, (q 0 = x ∧ |q 1 - y| ≤ ‖q - q'‖) ∨
      (q 1 = y ∧ |q 0 - x| ≤ ‖q - q'‖) → ‖q - !₂[x, y]‖ ≤ ‖q - q'‖ := fun x y hxy ↦ by
      refine (vec_norm_le _).trans ?_
      change |q 0 - x| + |q 1 - y| ≤ _
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, sub_self, abs_zero, zero_add]
        exact h2
      · rw [h1, sub_self, abs_zero, add_zero]
        exact h2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := mem_sd q
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := mem_sd q'
  cases i <;> cases j <;> first
    | exact absurd rfl h
    | (simp only [a1, a2, a3, a4, a5, a6, a7] at hq
       simp only [b1, b2, b3, b4, b5, b6, b7] at hq'
       obtain ⟨h1, h2, h3⟩ := hq
       obtain ⟨k1, k2, k3⟩ := hq'
       first
        | (left; linarith)
        | exact .inr ⟨false, false, rfl, key _ _ (.inl ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩)⟩
        | exact .inr ⟨false, false, rfl, key _ _ (.inr ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩)⟩
        | exact .inr ⟨true, false, rfl, key _ _ (.inr ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩)⟩
        | exact .inr ⟨false, true, rfl, key _ _ (.inr ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩)⟩
        | exact .inr ⟨true, true, rfl, key _ _ (.inr ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩)⟩)

end Bx

end Confinement
