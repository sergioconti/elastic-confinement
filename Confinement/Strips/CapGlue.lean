/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapFill

/-!
# Gluing in the tooth

[CM], Section 6.1. The strip is the union of closed regions: the part outside of the teeth
`|X| ≥ 1`, the exterior cylinder, the two regions with a constant mode, and the four boxes. A family
of functions which agree on the intersections (`Th.Fam`) defines one function (`Th.glue`). It is
Lipschitz if all functions are Lipschitz (`Th.glue_lp`). In the interior of the tooth the function
is equal to one of the family in a neighborhood of each point (`Th.glue_box`, `Th.glue_mode`).
-/

open Set Metric Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Th

open Bx

variable {k : Cst} {T : Th k}

/-- The width of the tooth. -/
noncomputable def xb (T : Th k) (q : ℝ²) : ℝ := T.ε * T.ωb (T.X q)

/-- The tooth. -/
def Ω (T : Th k) : Set ℝ² := {q | |T.X q| < 1 ∧ |q 1| < T.xb q}

/-- The regions. -/
inductive Rgn
  | o₀ | o₁ | m (b : Bool) | p (i : Ix)

instance : Finite Rgn :=
  Finite.of_injective (β := Bool ⊕ Bool ⊕ Ix) (fun
    | .o₀ => .inl true
    | .o₁ => .inl false
    | .m b => .inr (.inl b)
    | .p i => .inr (.inr i)) (by
      intro a b h
      cases a <;> cases b <;> simp_all)

open Rgn

def C (T : Th k) : Rgn → Set ℝ²
  | o₀ => {q | 1 ≤ |T.X q|}
  | o₁ => {q | |T.X q| ≤ 1 ∧ T.xb q ≤ |q 1|}
  | m true => {q | |T.X q| ≤ 1 ∧ 3 * T.w₀ ≤ T.xb q - |q 1| ∧ 3 * T.w₀ ≤ |q 1| - T.xb q / 2}
  | m false => {q | |T.X q| ≤ 1 ∧ |q 1| - T.xb q / 2 ≤ -(3 * T.w₀)}
  | p i => {q | |T.X q| ≤ 1 ∧ h0 i.1 ≤ (T.fr i).η q ∧ (T.fr i).η q ≤ 3}

/-- The open boxes. -/
def B (T : Th k) (i : Ix) : Set ℝ² := {q | (T.fr i).loc q ∈ Rect.Ω (h0 i.1)}

lemma continuous_X : Continuous T.X := by
  unfold X
  exact ((co 0).continuous).div_const _

lemma continuous_xb : Continuous T.xb := by
  unfold xb ωb
  have := continuous_X (T := T)
  fun_prop

lemma continuous_η (i : Ix) : Continuous (T.fr i).η :=
  continuous_iff_continuousAt.2 fun q ↦ (Fr.hasFDerivAt_η q).continuousAt

lemma continuous_ay : Continuous fun q : ℝ² ↦ |q 1| := (co 1).continuous.abs

lemma isClosed_C (r : Rgn) : IsClosed (T.C r) := by
  have h1 := (continuous_X (T := T)).abs
  have h2 := continuous_xb (T := T)
  have h3 := continuous_ay
  rcases r with _ | _ | (_ | _) | i
  · exact isClosed_le continuous_const h1
  · exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 h3)
  · exact (isClosed_le h1 continuous_const).inter
      (isClosed_le (h3.sub (h2.div_const 2)) continuous_const)
  · exact (isClosed_le h1 continuous_const).inter ((isClosed_le continuous_const (h2.sub h3)).inter
      (isClosed_le continuous_const (h3.sub (h2.div_const 2))))
  · exact (isClosed_le h1 continuous_const).inter
      ((isClosed_le continuous_const (continuous_η i)).inter
      (isClosed_le (continuous_η i) continuous_const))

lemma isOpen_Ω : IsOpen T.Ω := (isOpen_lt (continuous_X (T := T)).abs continuous_const).inter
    (isOpen_lt continuous_ay continuous_xb)

lemma isOpen_B (i : Ix) : IsOpen (T.B i) := (Rect.isOpen).preimage Fr.continuous_loc

/-! ### The positions of the regions -/

/-- The width is large compared to the size of the boxes. -/
lemma far (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {q : ℝ²}
    (hX : |T.X q| < 2) : 0 < T.w₀ ∧ 40 * T.w₀ ≤ T.xb q := by
  refine ⟨T.w₀_pos, ?_⟩
  have h1 := (ωb_pos hT hX).1
  have hε := T.hε
  have h2 : T.l ≤ 1 / 512 := by linarith [k.hh1]
  rw [xb, w₀]
  nlinarith

lemma η_end (u : Bool) (q : ℝ²) : T.w₀ * (T.fr (true, u)).η q = T.xb q - sg (true, u) * q 1 := by
  have hw := T.w₀_pos.ne'
  rw [η_eq, xb]
  cases u <;> simp only [th, tc, sg, Bool.cond_true, Bool.cond_false] <;> field_simp <;> ring

lemma η_mid (u : Bool) (q : ℝ²) :
    T.w₀ * (T.fr (false, u)).η q = sg (false, u) * q 1 - T.xb q / 2 := by
  have hw := T.w₀_pos.ne'
  rw [η_eq, xb]
  cases u <;> simp only [th, tc, sg, Bool.cond_true, Bool.cond_false] <;> field_simp; ring

lemma sg_abs (i : Ix) {y : ℝ} (h : 0 < sg i * y) : sg i * y = |y| := by
  rcases sg_or i with e | e <;> rw [e] at h ⊢
  · rw [one_mul, abs_of_pos (by linarith)]
  · rw [neg_one_mul, abs_of_neg (by linarith)]

/-- The closed box at an end. -/
lemma mem_end (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {u : Bool} {q : ℝ²} (hX : |T.X q| ≤ 1)
    (h2 : (T.fr (true, u)).η q ≤ 3) :
    T.w₀ * (T.fr (true, u)).η q = T.xb q - |q 1| ∧ 0 < sg (true, u) * q 1 := by
  obtain ⟨w, f⟩ := far hT hl (by linarith : |T.X q| < 2)
  have e := η_end (T := T) u q
  have h3 := mul_le_mul_of_nonneg_left h2 w.le
  have h4 : 0 < sg (true, u) * q 1 := by linarith
  exact ⟨by rw [e, sg_abs _ h4], h4⟩

/-- The closed box at a change of sign. -/
lemma mem_mid (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {u : Bool} {q : ℝ²}
    (hX : |T.X q| ≤ 1) (h1 : -3 ≤ (T.fr (false, u)).η q) :
    T.w₀ * (T.fr (false, u)).η q = |q 1| - T.xb q / 2 ∧ 0 < sg (false, u) * q 1 := by
  obtain ⟨w, f⟩ := far hT hl (by linarith : |T.X q| < 2)
  have e := η_mid (T := T) u q
  have h3 := mul_le_mul_of_nonneg_left h1 w.le
  have h4 : 0 < sg (false, u) * q 1 := by linarith
  exact ⟨by rw [e, sg_abs _ h4], h4⟩

lemma sg_inj {a b u u' : Bool} {y : ℝ} (h : 0 < sg (a, u) * y)
    (h' : 0 < sg (b, u') * y) : u = u' := by
  cases u <;> cases u' <;> simp only [sg, Bool.cond_true, Bool.cond_false] at h h' <;>
    first | rfl | (exfalso; linarith)

/-- The boxes are disjoint. -/
lemma box_unique (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {i i' : Ix} {q : ℝ²} (h : q ∈ T.C (p i))
    (h' : q ∈ T.C (p i')) : i = i' := by
  obtain ⟨hX, h1, h2⟩ := h
  obtain ⟨-, h1', h2'⟩ := h'
  obtain ⟨w, f⟩ := far hT hl (by linarith : |T.X q| < 2)
  have g2 := mul_le_mul_of_nonneg_left h2 w.le
  have g2' := mul_le_mul_of_nonneg_left h2' w.le
  rcases i with ⟨_ | _, u⟩ <;> rcases i' with ⟨_ | _, u'⟩ <;>
    simp only [h0, Bool.cond_true, Bool.cond_false] at h1 h1'
  · obtain ⟨-, e⟩ := mem_mid hT hl hX h1
    obtain ⟨-, e'⟩ := mem_mid hT hl hX h1'
    rw [sg_inj e e']
  · obtain ⟨e, -⟩ := mem_mid hT hl hX h1
    obtain ⟨e', -⟩ := mem_end hT hl hX h2'
    exfalso
    linarith
  · obtain ⟨e, -⟩ := mem_end hT hl hX h2
    obtain ⟨e', -⟩ := mem_mid hT hl hX h1'
    exfalso
    linarith
  · obtain ⟨-, e⟩ := mem_end hT hl hX h2
    obtain ⟨-, e'⟩ := mem_end hT hl hX h2'
    rw [sg_inj e e']

lemma B_sub {i : Ix} {q : ℝ²} (h : q ∈ T.B i) : q ∈ T.C (p i) :=
  ⟨(abs_lt.2 h.1).le, h.2.1.le, h.2.2.le⟩

/-- Outside of the boxes there is a constant mode. -/
lemma mode_mem (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {q : ℝ²} (hq : q ∈ T.Ω) (hB : ∀ i, q ∉ T.B i) :
    (T.xb q / 2 ≤ |q 1| → q ∈ T.C (m true)) ∧ (¬ T.xb q / 2 ≤ |q 1| → q ∈ T.C (m false)) := by
  obtain ⟨hX, hy⟩ := hq
  obtain ⟨w, f⟩ := far hT hl (by linarith : |T.X q| < 2)
  obtain ⟨u, hu⟩ : ∃ u : Bool, ∀ a, sg (a, u) * q 1 = |q 1| := by
    rcases le_total 0 (q 1) with h | h
    · exact ⟨true, fun a ↦ by simp [sg, abs_of_nonneg h]⟩
    · exact ⟨false, fun a ↦ by simp [sg, abs_of_nonpos h]⟩
  have e1 := η_end (T := T) u q
  have e2 := η_mid (T := T) u q
  rw [hu] at e1 e2
  -- the two boxes
  have b1 : 3 * T.w₀ ≤ T.xb q - |q 1| := by
    by_contra h
    push Not at h
    refine hB (true, u) ⟨abs_lt.1 hX, ?_, ?_⟩
    · change 0 < (T.fr (true, u)).η q
      exact pos_of_mul_pos_right (by rw [e1]; linarith) w.le
    · change (T.fr (true, u)).η q < 3
      exact lt_of_mul_lt_mul_left (by rw [e1]; linarith) w.le
  have b2 : ¬(-(3 * T.w₀) < |q 1| - T.xb q / 2 ∧ |q 1| - T.xb q / 2 < 3 * T.w₀) := by
    rintro ⟨h1, h2⟩
    refine hB (false, u) ⟨abs_lt.1 hX, ?_, ?_⟩
    · change -3 < (T.fr (false, u)).η q
      exact lt_of_mul_lt_mul_left (by rw [e2]; linarith) w.le
    · change (T.fr (false, u)).η q < 3
      exact lt_of_mul_lt_mul_left (by rw [e2]; linarith) w.le
  constructor
  · intro h
    refine ⟨hX.le, b1, ?_⟩
    by_contra h'
    exact b2 ⟨by linarith, by linarith⟩
  · intro h
    refine ⟨hX.le, ?_⟩
    by_contra h'
    exact b2 ⟨by linarith, by linarith⟩

/-! ### Families of functions -/

/-- The sign of the mode. -/
def Sg (b : Bool) : ℝ := bif b then 1 else -1

/-- The functions agree on the intersections, and close to the free sides of the boxes. -/
structure Fam (T : Th k) (r : ℝ) (F : Rgn → ℝ² → ℝ) : Prop where
  e01 : ∀ q, |T.X q| = 1 → T.xb q ≤ |q 1| → F o₀ q = F o₁ q
  e0m : ∀ q b, |T.X q| = 1 → F (m b) q = F o₀ q
  e0p : ∀ q i, |T.X q| = 1 → h0 i.1 ≤ (T.fr i).η q → (T.fr i).η q ≤ 3 → F (p i) q = F o₀ q
  e1p : ∀ q (i : Ix), i.1 = true → |T.X q| ≤ 1 → (T.fr i).η q = 0 → F (p i) q = F o₁ q
  emp : ∀ q (i : Ix) b, (i.1 = true → b = true) → |T.X q| < 1 → 3 - r < Sg b * (T.fr i).η q →
    Sg b * (T.fr i).η q ≤ 3 → F (p i) q = F (m b) q

variable {r : ℝ} {F : Rgn → ℝ² → ℝ}

/-- A box and a mode meet at the free side. -/
lemma box_mode (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {q : ℝ²} {i : Ix} {b : Bool} (h : q ∈ T.C (p i))
    (h' : q ∈ T.C (m b)) : (i.1 = true → b = true) ∧ Sg b * (T.fr i).η q = 3 := by
  obtain ⟨hX, h1, h2⟩ := h
  obtain ⟨w, f⟩ := far hT hl (by linarith : |T.X q| < 2)
  have g2 := mul_le_mul_of_nonneg_left h2 w.le
  have g1 := mul_le_mul_of_nonneg_left h1 w.le
  rcases i with ⟨_ | _, u⟩ <;> simp only [h0, Bool.cond_true, Bool.cond_false] at h1 g1
  · obtain ⟨e, -⟩ := mem_mid hT hl hX h1
    refine ⟨fun h ↦ absurd h (by simp), ?_⟩
    cases b
    · obtain ⟨-, h3⟩ := h'
      have : (T.fr (false, u)).η q ≤ -3 := le_of_mul_le_mul_left (by rw [e]; linarith) w
      simp only [Sg, Bool.cond_false]
      linarith
    · obtain ⟨-, -, h3⟩ := h'
      have : 3 ≤ (T.fr (false, u)).η q := le_of_mul_le_mul_left (by rw [e]; linarith) w
      simp only [Sg, Bool.cond_true]
      linarith
  · obtain ⟨e, -⟩ := mem_end hT hl hX h2
    cases b
    · obtain ⟨-, h3⟩ := h'
      exfalso
      linarith
    · obtain ⟨-, h3, -⟩ := h'
      have : 3 ≤ (T.fr (true, u)).η q := le_of_mul_le_mul_left (by rw [e]; linarith) w
      refine ⟨fun _ ↦ rfl, ?_⟩
      simp only [Sg, Bool.cond_true]
      linarith

lemma mode_unique {q : ℝ²} {b b' : Bool} (h : q ∈ T.C (m b))
    (h' : q ∈ T.C (m b')) : b = b' := by
  have w := T.w₀_pos
  cases b <;> cases b' <;> try rfl
  · exfalso
    linarith [h.2, h'.2.2]
  · exfalso
    linarith [h'.2, h.2.2]

/-- **The functions agree on the intersections.** -/
lemma Fam.cons (hF : Fam T r F) (hr : 0 < r) (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {q : ℝ²} {a b : Rgn}
    (ha : q ∈ T.C a) (hb : q ∈ T.C b) : F a q = F b q := by
  have x1 : q ∈ T.C o₀ → |T.X q| ≤ 1 → |T.X q| = 1 := fun h h' ↦ le_antisymm h' h
  have h01 : q ∈ T.C o₀ → q ∈ T.C o₁ → F o₀ q = F o₁ q := fun h h' ↦ hF.e01 q (x1 h h'.1) h'.2
  have mX : ∀ {b}, q ∈ T.C (m b) → |T.X q| ≤ 1 := fun {b} h ↦ by cases b <;> exact h.1
  have h0m : ∀ b, q ∈ T.C o₀ → q ∈ T.C (m b) → F o₀ q = F (m b) q :=
    fun b h h' ↦ (hF.e0m q b (x1 h (mX h'))).symm
  have h0p : ∀ i, q ∈ T.C o₀ → q ∈ T.C (p i) → F o₀ q = F (p i) q :=
    fun i h h' ↦ (hF.e0p q i (x1 h h'.1) h'.2.1 h'.2.2).symm
  have h1m : ∀ b, q ∈ T.C o₁ → q ∈ T.C (m b) → F o₁ q = F (m b) q := fun b h h' ↦ by
    obtain ⟨w, f⟩ := far hT hl (by linarith [h.1] : |T.X q| < 2)
    exfalso
    cases b
    · linarith [h.2, h'.2]
    · linarith [h.2, h'.2.1]
  have h1p : ∀ i, q ∈ T.C o₁ → q ∈ T.C (p i) → F o₁ q = F (p i) q := fun i h h' ↦ by
    obtain ⟨w, f⟩ := far hT hl (by linarith [h.1] : |T.X q| < 2)
    obtain ⟨hX, h1, h2⟩ := h'
    have g2 := mul_le_mul_of_nonneg_left h2 w.le
    have hy := h.2
    rcases i with ⟨_ | _, u⟩ <;> simp only [h0, Bool.cond_true, Bool.cond_false] at h1
    · obtain ⟨e, -⟩ := mem_mid hT hl hX h1
      exfalso
      linarith
    · obtain ⟨e, -⟩ := mem_end hT hl hX h2
      refine (hF.e1p q (true, u) rfl hX (le_antisymm ?_ h1)).symm
      exact le_of_mul_le_mul_left (by rw [e]; linarith) w
  have hmp : ∀ b i, q ∈ T.C (m b) → q ∈ T.C (p i) → F (m b) q = F (p i) q := fun b i h h' ↦ by
    obtain ⟨g1, g2⟩ := box_mode hT hl h' h
    rcases h'.1.lt_or_eq with h3 | h3
    · exact (hF.emp q i b g1 h3 (by linarith) g2.le).symm
    · rw [hF.e0m q b h3, hF.e0p q i h3 h'.2.1 h'.2.2]
  rcases a with _ | _ | b' | i <;> rcases b with _ | _ | b'' | i'
  · rfl
  · exact h01 ha hb
  · exact h0m _ ha hb
  · exact h0p _ ha hb
  · exact (h01 hb ha).symm
  · rfl
  · exact h1m _ ha hb
  · exact h1p _ ha hb
  · exact (h0m _ hb ha).symm
  · exact (h1m _ hb ha).symm
  · rw [mode_unique ha hb]
  · exact hmp _ _ ha hb
  · exact (h0p _ hb ha).symm
  · exact (h1p _ hb ha).symm
  · exact (hmp _ _ hb ha).symm
  · rw [box_unique hT hl ha hb]

open Classical in
/-- The function defined by the family. -/
noncomputable def glue (T : Th k) (F : Rgn → ℝ² → ℝ) (q : ℝ²) : ℝ :=
  if q ∈ T.Ω then
    if h : ∃ i, q ∈ T.B i then F (p h.choose) q else F (m (decide (T.xb q / 2 ≤ |q 1|))) q
  else if |T.X q| < 1 then F o₁ q else F o₀ q

lemma glue_mem (hT : T.Sm) (hl : 8 * T.l ≤ k.h) (F : Rgn → ℝ² → ℝ)
    (q : ℝ²) : ∃ a, q ∈ T.C a ∧ glue T F q = F a q := by
  by_cases h : q ∈ T.Ω
  · by_cases h' : ∃ i, q ∈ T.B i
    · exact ⟨p h'.choose, B_sub h'.choose_spec, by simp only [glue, h, h', dite_true, ite_true]⟩
    · obtain ⟨m1, m2⟩ := mode_mem hT hl h (fun i hi ↦ h' ⟨i, hi⟩)
      refine ⟨m (decide (T.xb q / 2 ≤ |q 1|)), ?_, by simp only [glue, h, h', dite_false, ite_true]⟩
      by_cases h2 : T.xb q / 2 ≤ |q 1|
      · rw [decide_eq_true h2]
        exact m1 h2
      · rw [decide_eq_false h2]
        exact m2 h2
  · by_cases h2 : |T.X q| < 1
    · refine ⟨o₁, ⟨h2.le, ?_⟩, by simp only [glue, h, h2, ite_false, ite_true]⟩
      by_contra h3
      exact h ⟨h2, not_le.1 h3⟩
    · exact ⟨o₀, not_lt.1 h2, by simp only [glue, h, h2, ite_false]⟩

lemma Fam.glue_eq (hF : Fam T r F) (hr : 0 < r) (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {q : ℝ²} {a : Rgn}
    (ha : q ∈ T.C a) : glue T F q = F a q := by
  obtain ⟨b, hb, e⟩ := glue_mem hT hl F q
  rw [e]
  exact hF.cons hr hT hl hb ha

lemma ev_mem (q : ℝ²) : ∀ᶠ z in 𝓝 q, ∀ a, z ∈ T.C a → q ∈ T.C a := by
  rw [eventually_all]
  intro a
  by_cases h : q ∈ T.C a
  · exact .of_forall fun _ _ ↦ h
  · filter_upwards [(isClosed_C a).isOpen_compl.mem_nhds h] with z hz h' using absurd h' hz

/-- **The glued function is Lipschitz.** -/
theorem Fam.glue_lp (hF : Fam T r F) (hr : 0 < r) (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {K : ℝ} {q : ℝ²}
    (h : ∀ a, q ∈ T.C a → Lp K (F a) q) : Lp K (glue T F) q := by
  have h1 : ∀ᶠ z in 𝓝 q, ∀ a, q ∈ T.C a → ‖F a z - F a q‖ ≤ K * ‖z - q‖ := by
    rw [eventually_all]
    intro a
    by_cases ha : q ∈ T.C a
    · filter_upwards [h a ha] with z hz _ using hz
    · exact .of_forall fun _ h ↦ absurd h ha
  filter_upwards [h1, ev_mem (T := T) q] with z hz hz'
  obtain ⟨a, ha, e⟩ := glue_mem hT hl F z
  rw [e, hF.glue_eq hr hT hl (hz' a ha)]
  exact hz a (hz' a ha)

lemma Fam.glue_box (hF : Fam T r F) (hr : 0 < r) (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {q : ℝ²} {i : Ix}
    (hi : q ∈ T.B i) : glue T F =ᶠ[𝓝 q] F (p i) := by
  filter_upwards [(isOpen_B i).mem_nhds hi] with z hz using hF.glue_eq hr hT hl (B_sub hz)

lemma Fam.glue_mode (hF : Fam T r F) (hr : 0 < r) (hT : T.Sm) (hl : 8 * T.l ≤ k.h) {q : ℝ²}
    (hq : q ∈ T.Ω) {b : Bool} (hb : q ∈ T.C (m b)) : glue T F =ᶠ[𝓝 q] F (m b) := by
  have hn0 : q ∉ T.C o₀ := fun h ↦ absurd hq.1 (not_lt.2 h)
  have hn1 : q ∉ T.C o₁ := fun h ↦ absurd hq.2 (not_lt.2 h.2)
  have hc : ∀ᶠ z in 𝓝 q, ∀ i, q ∈ T.C (p i) → 3 - r < Sg b * (T.fr i).η z := by
    rw [eventually_all]
    intro i
    by_cases h : q ∈ T.C (p i)
    · have h1 := (box_mode hT hl h hb).2
      have h2 : ContinuousAt (fun z ↦ Sg b * (T.fr i).η z) q :=
        (continuous_const.mul (continuous_η i)).continuousAt
      exact (continuousAt_const.eventually_lt h2 (by linarith)).mono fun z hz _ ↦ hz
    · exact .of_forall fun _ h' ↦ absurd h' h
  filter_upwards [ev_mem (T := T) q, isOpen_Ω.mem_nhds hq, hc] with z h1 h2 h3
  obtain ⟨a, ha, e⟩ := glue_mem hT hl F z
  rw [e]
  rcases a with _ | _ | b' | i
  · exact absurd (h1 _ ha) hn0
  · exact absurd (h1 _ ha) hn1
  · rw [mode_unique (h1 _ ha) hb]
  · have hi := h1 _ ha
    obtain ⟨g1, -⟩ := box_mode hT hl hi hb
    refine hF.emp z i b g1 h2.1 (h3 i hi) ?_
    cases b
    · obtain ⟨-, k1, -⟩ := ha
      have hi1 : i.1 = false := by
        cases h : i.1
        · rfl
        · exact absurd (g1 h) (by simp)
      rw [hi1] at k1
      simp only [h0, Sg, Bool.cond_false] at k1 ⊢
      linarith
    · simp only [Sg, Bool.cond_true]
      linarith [ha.2.2]

end Th

end Confinement
