/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Tri
import Confinement.Filling.Fill

/-!
# The junction as a polygon

[CM], Lemma 7.1: the sides of the triangle are divided by the knots into pieces, and on each piece
an exact pair is given. The geometric assumptions of the filling lemma.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Jt

/-- The rotation of the coordinates. -/
noncomputable def rot (t : ℝ²) (h : ‖t‖ = 1) : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun := fr t
  map_add' := fr_add t
  map_smul' := fr_smul t
  invFun := un t
  left_inv := un_fr h
  right_inv := fr_un h
  norm_map' := norm_fr h

/-- The pieces and the vertices. The side `i` has `m i + 1` pieces. -/
abbrev Ix (m : Fin 3 → ℕ) : Type := (i : Fin 3) × Fin (m i + 1)
abbrev Vx (m : Fin 3 → ℕ) : Type := Fin 3 ⊕ (i : Fin 3) × Fin (m i)

/-- The knots on the sides. -/
structure Cuts (d : ℝ) (ℓ : Fin 3 → ℝ) (m : Fin 3 → ℕ) (σ : Fin 3 → ℕ → ℝ) : Prop where
  d_pos : 0 < d
  zero : ∀ i, σ i 0 = 0
  last : ∀ i, σ i (m i + 1) = ℓ i
  gap : ∀ i k, k ≤ m i → σ i k + d ≤ σ i (k + 1)

lemma Cuts.lt {d : ℝ} {ℓ : Fin 3 → ℝ} {m : Fin 3 → ℕ} {σ : Fin 3 → ℕ → ℝ} (C : Cuts d ℓ m σ)
    (i : Fin 3) {a b : ℕ} (h : a < b) (hb : b ≤ m i + 1) : σ i a + d ≤ σ i b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h1 := C.gap i b (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · linarith [ih h (by omega), C.d_pos]
    · rw [h]; exact h1

lemma Cuts.le {d : ℝ} {ℓ : Fin 3 → ℝ} {m : Fin 3 → ℕ} {σ : Fin 3 → ℕ → ℝ} (C : Cuts d ℓ m σ)
    (i : Fin 3) {a b : ℕ} (h : a ≤ b) (hb : b ≤ m i + 1) : σ i a ≤ σ i b := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · linarith [C.lt i h hb, C.d_pos]

lemma Cuts.mem {d : ℝ} {ℓ : Fin 3 → ℝ} {m : Fin 3 → ℕ} {σ : Fin 3 → ℕ → ℝ}
    (C : Cuts d ℓ m σ) (i : Fin 3) {a : ℕ} (h : a ≤ m i + 1) : 0 ≤ σ i a ∧ σ i a ≤ ℓ i :=
  ⟨C.zero i ▸ C.le i (Nat.zero_le a) h, C.last i ▸ C.le i h le_rfl⟩

lemma Cuts.exists_piece {d : ℝ} {ℓ : Fin 3 → ℝ} {m : Fin 3 → ℕ} {σ : Fin 3 → ℕ → ℝ}
    (C : Cuts d ℓ m σ) (i : Fin 3) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ ℓ i) :
    ∃ k : Fin (m i + 1), σ i k ≤ s ∧ s ≤ σ i (k + 1) := by
  have key : ∀ n, n ≤ m i + 1 → s ≤ σ i n → n ≠ 0 → ∃ k < n, σ i k ≤ s ∧ s ≤ σ i (k + 1) :=
    fun n ↦ by
    induction n with
    | zero => exact fun _ _ h ↦ absurd rfl h
    | succ n ih =>
      intro hn hs _
      rcases le_or_gt (σ i n) s with h | h
      · exact ⟨n, Nat.lt_succ_self n, h, hs⟩
      · have : n ≠ 0 := fun h' ↦ by rw [h', C.zero] at h; linarith
        obtain ⟨k, hk, h2⟩ := ih (by omega) h.le this
        exact ⟨k, by omega, h2⟩
  obtain ⟨k, hk, h⟩ := key (m i + 1) le_rfl (by rw [C.last]; exact h1) (by omega)
  exact ⟨⟨k, hk⟩, h⟩

section

variable (Q t : Fin 3 → ℝ²) (nt : ∀ i, ‖t i‖ = 1) (m : Fin 3 → ℕ) (σ : Fin 3 → ℕ → ℝ)

/-- The frame of a piece. -/
noncomputable def Fr (i : Ix m) : Frame := ⟨Q i.1 + σ i.1 i.2 • t i.1, rot (t i.1) (nt i.1)⟩

/-- The values on the boundary. -/
noncomputable def sd (i : Ix m) : Set ℝ² :=
  {z | ht Q t i.1 z = 0 ∧ σ i.1 i.2 ≤ al Q t i.1 z ∧ al Q t i.1 z ≤ σ i.1 (i.2 + 1)}

open Classical in noncomputable def bdv {E : Type} [Zero E] (G : Ix m → ℝ² → E) (z : ℝ²) : E :=
  if h : ∃ i, z ∈ sd Q t m σ i then G h.choose z else 0

/-- **The data for the filling lemma.** The exact pairs `G i`, `W i` are given in the original
coordinates. -/
noncomputable def dat (G : Ix m → ℝ² → ℝ) (W : Ix m → ℝ² → ℝ²)
    (κ μ : Ix m → ℝ → ℝ) : PolyData (Ix m) (Vx m) where
  Ω := Om Q t
  F := Fr Q t nt m σ
  ℓ i := σ i.1 (i.2 + 1) - σ i.1 i.2
  g i q := G i ((Fr Q t nt m σ i).pt q)
  V i q := (Fr Q t nt m σ i).R (W i ((Fr Q t nt m σ i).pt q))
  κ := κ
  m := μ
  Φ := ∅
  GF := 0
  VF := 0
  Gb := bdv Q t m σ G
  Vb := bdv Q t m σ W
  fst := Sum.elim (fun i ↦ (⟨i, 0⟩, false)) fun i ↦ (⟨i.1, i.2.succ⟩, false)
  snd := Sum.elim (fun i ↦ (⟨i + 2, Fin.last _⟩, true)) fun i ↦ (⟨i.1, i.2.castSucc⟩, true)
  γ := Sum.elim (fun i ↦ Real.arccos (-⟪t (i + 2), t i⟫)) fun _ ↦ Real.pi
  ς := Sum.elim (fun _ ↦ 1) fun _ ↦ -1

end

variable {Q t : Fin 3 → ℝ²} {nt : ∀ i, ‖t i‖ = 1} {m : Fin 3 → ℕ} {σ : Fin 3 → ℕ → ℝ}
  {G : Ix m → ℝ² → ℝ} {W : Ix m → ℝ² → ℝ²} {κ μ : Ix m → ℝ → ℝ} {g d : ℝ} {ℓ : Fin 3 → ℝ}

lemma gw_eq (i : Ix m) : (dat Q t nt m σ G W κ μ).gw i = G i := by
  ext1 z
  change G i ((Fr Q t nt m σ i).pt ((Fr Q t nt m σ i).loc z)) = _
  rw [Frame.pt_loc]

lemma Vw_eq (i : Ix m) : (dat Q t nt m σ G W κ μ).Vw i = W i := by
  ext1 z
  change (Fr Q t nt m σ i).R.symm
    ((Fr Q t nt m σ i).R (W i ((Fr Q t nt m σ i).pt ((Fr Q t nt m σ i).loc z)))) = _
  rw [Frame.pt_loc, LinearIsometryEquiv.symm_apply_apply]

lemma loc_eq (i : Ix m) (z : ℝ²) : (Fr Q t nt m σ i).loc z 0 = al Q t i.1 z - σ i.1 i.2 ∧
    (Fr Q t nt m σ i).loc z 1 = ht Q t i.1 z := by
  have h : (Fr Q t nt m σ i).loc z = fr (t i.1) (z - (Q i.1 + σ i.1 i.2 • t i.1)) := rfl
  have h2 := unit_two (nt i.1)
  rw [h]
  constructor
  · simp only [fr, Matrix.cons_val_zero, al]
    rw [← sub_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, nt]
    ring
  · simp [fr, ht, wd_J, wd]
    ring

lemma side_eq (i : Ix m) : (dat Q t nt m σ G W κ μ).side i = sd Q t m σ i := by
  ext z
  obtain ⟨h1, h2⟩ := loc_eq (nt := nt) (σ := σ) i z
  change (Fr Q t nt m σ i).loc z 1 = 0 ∧ 0 ≤ (Fr Q t nt m σ i).loc z 0 ∧
    (Fr Q t nt m σ i).loc z 0 ≤ σ i.1 (i.2 + 1) - σ i.1 i.2 ↔ _
  rw [h1, h2, sd, mem_ofPred_eq, sub_nonneg, sub_le_sub_iff_right]

/-- The end points of the pieces. -/
lemma end_eq (i : Ix m) (b : Bool) :
    ((dat Q t nt m σ G W κ μ).fr (i, b)).p = Q i.1 + σ i.1 (i.2 + bif b then 1 else 0) • t i.1 := by
  cases b
  · rfl
  · change un (t i.1) !₂[σ i.1 (i.2 + 1) - σ i.1 i.2, 0] + (Q i.1 + σ i.1 i.2 • t i.1) = _
    simp only [un, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.cond_true]
    module

/-- The first piece at a vertex is always the one which starts at the vertex. -/
def vk : Vx m → (_ : Fin 3) × ℕ := Sum.elim (fun i ↦ ⟨i, 0⟩) fun i ↦ ⟨i.1, i.2 + 1⟩

lemma vk_spec (v : Vx m) :
    (vk v).2 ≤ m (vk v).1 ∧ ((dat Q t nt m σ G W κ μ).fr ((dat Q t nt m σ G W κ μ).fst v)).p =
    Q (vk v).1 + σ (vk v).1 (vk v).2 • t (vk v).1 := by
  rcases v with i | i
  · exact ⟨Nat.zero_le _, end_eq _ _⟩
  · exact ⟨i.2.2, end_eq _ _⟩

lemma vk_inj {v v' : Vx m} (h : vk v = vk v') : v = v' := by
  rcases v with i | ⟨i, k⟩ <;> rcases v' with j | ⟨j, l⟩ <;>
    simp only [vk, Sum.elim_inl, Sum.elim_inr, Sigma.mk.injEq] at h
  · rw [h.1]
  · obtain ⟨rfl, h⟩ := h
    simp at h
  · obtain ⟨rfl, h⟩ := h
    simp at h
  · obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Nat.add_right_cancel_iff] at h
    rw [Fin.ext h]

section

variable (H : TriG g Q t ℓ) (C : Cuts d ℓ m σ)

include H

lemma sd_point {i : Ix m} {z : ℝ²} (h : z ∈ sd Q t m σ i) : z = Q i.1 + al Q t i.1 z • t i.1 := by
  have := H.decomp i.1 z
  rwa [h.1, zero_smul, add_zero] at this

lemma norm_side (i : Fin 3) (s s' : ℝ) : ‖(Q i + s • t i) - (Q i + s' • t i)‖ = |s - s'| := by
  rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, H.nt, mul_one, Real.norm_eq_abs]

include C

lemma bdry_eq : frontier (Om Q t) = ⋃ i, sd Q t m σ i := by
  rw [H.frontier_eq]
  ext z
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨i, s, h0, h1, rfl⟩
    obtain ⟨k, hk⟩ := C.exists_piece i h0 h1
    obtain ⟨e1, e2, -⟩ := H.point i s
    exact ⟨⟨i, k⟩, e1, by rw [e2]; exact hk⟩
  · rintro ⟨i, h⟩
    have h1 := C.mem i.1 (a := i.2) (by omega)
    have h2 := C.mem i.1 (a := i.2 + 1) (by omega)
    exact ⟨i.1, _, h1.1.trans h.2.1, h.2.2.trans h2.2, sd_point H h⟩

/-- Two pieces of different sides. -/
lemma sep_aux {M : ℝ} (hM : 1 / g ≤ M) (hMd : 1 / (g * d) ≤ M) (a : Fin 3)
    (k : Fin (m a + 1)) (l : Fin (m (a + 1) + 1)) {q q' : ℝ²} (hq : q ∈ sd Q t m σ ⟨a, k⟩)
    (hq' : q' ∈ sd Q t m σ ⟨a + 1, l⟩) : 1 / M ≤ ‖q - q'‖ ∨ (Q a + σ a (k + 1) • t a = Q (a + 1) ∧
    σ (a + 1) l = 0 ∧ ‖q - Q (a + 1)‖ ≤ M * ‖q - q'‖ ∧ ‖q' - Q (a + 1)‖ ≤ M * ‖q - q'‖) := by
  have g0 := H.g_pos
  have d0 := C.d_pos
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  obtain ⟨y, hy⟩ : ∃ y, y = ℓ a - al Q t a q := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = al Q t (a + 1) q' := ⟨_, rfl⟩
  have e : q = Q (a + 1) - y • t a := by
    have := sd_point H hq
    rw [hy, ← H.side_end]
    exact this
  have e' : q' = Q (a + 1) + y' • t (a + 1) := by
    have := sd_point H hq'
    rw [hy']
    exact this
  have y0 : 0 ≤ y := by
    have h1 := hq.2.2
    have h2 := (C.mem a (a := k + 1) (by omega)).2
    simp only at h1
    linarith
  have y0' : 0 ≤ y' := by
    have h1 := hq'.2.1
    have h2 := (C.mem (a + 1) (a := l) (by omega)).1
    simp only at h1
    linarith
  obtain ⟨t1, t2⟩ := H.transversal a y y'
  rw [← e, ← e', abs_of_nonneg y0] at t1
  rw [← e, ← e', abs_of_nonneg y0'] at t2
  have hd : ∀ x, d ≤ x → 1 / M ≤ g * x := fun x hx ↦ by
    rw [div_le_iff₀ (by positivity)] at hMd ⊢
    calc 1 ≤ M * (g * d) := hMd
      _ ≤ M * (g * x) := by gcongr
      _ = _ := by ring
  have hx : ∀ x, 0 ≤ x → g * x ≤ ‖q - q'‖ → x ≤ M * ‖q - q'‖ := fun x h0 hx ↦ by
    rw [div_le_iff₀ g0] at hM
    calc x = 1 * x := (one_mul x).symm
      _ ≤ M * g * x := by gcongr
      _ = M * (g * x) := by ring
      _ ≤ _ := by gcongr
  by_cases h1 : (k : ℕ) = m a
  · by_cases h2 : (l : ℕ) = 0
    · right
      refine ⟨?_, by rw [h2, C.zero], ?_, ?_⟩
      · rw [h1, C.last, H.step]
      · rw [e, sub_sub_cancel_left, norm_neg, norm_smul, H.nt, mul_one, Real.norm_of_nonneg y0, ← e]
        exact hx y y0 t1
      · rw [e', add_sub_cancel_left, norm_smul, H.nt, mul_one, Real.norm_of_nonneg y0', ← e']
        exact hx y' y0' t2
    · left
      refine (hd y' ?_).trans t2
      have h3 := hq'.2.1
      have h4 := C.lt (a + 1) (Nat.pos_of_ne_zero h2) (by omega)
      rw [C.zero] at h4
      simp only at h3
      linarith
  · left
    refine (hd y ?_).trans t1
    have h3 := hq.2.2
    have h4 := C.lt a (a := k + 1) (b := m a + 1) (by omega) le_rfl
    rw [C.last] at h4
    simp only at h3
    linarith

/-- **The separation of the pieces.** -/
theorem sep {M : ℝ} (hM : 1 / g ≤ M) (hMd : 1 / (g * d) ≤ M) (hM1 : 1 ≤ M) (hd : 1 / d ≤ M)
    (i j : Ix m) (hij : i ≠ j) {q q' : ℝ²} (hq : q ∈ sd Q t m σ i) (hq' : q' ∈ sd Q t m σ j) :
    1 / M ≤ ‖q - q'‖ ∨ ∃ a b : Bool, Q i.1 + σ i.1 (i.2 + bif a then 1 else 0) • t i.1 =
    Q j.1 + σ j.1 (j.2 + bif b then 1 else 0) • t j.1 ∧
    ‖q - (Q i.1 + σ i.1 (i.2 + bif a then 1 else 0) • t i.1)‖ ≤ M * ‖q - q'‖ := by
  have M0 : 0 < M := by linarith
  have d0 := C.d_pos
  obtain ⟨i, k⟩ := i
  obtain ⟨j, l⟩ := j
  by_cases h : i = j
  · subst h
    have hkl : (k : ℕ) ≠ l := fun h ↦ hij (by rw [Fin.ext h])
    have e := sd_point H hq
    have e' := sd_point H hq'
    simp only at e e'
    have en : ‖q - q'‖ = |al Q t i q - al Q t i q'| := by
      conv_lhs => rw [e, e']
      rw [norm_side H]
    have hd' : 1 / M ≤ d := by
      rw [div_le_iff₀ M0]
      rwa [div_le_iff₀ d0, mul_comm] at hd
    obtain ⟨-, a1, a2⟩ := hq
    obtain ⟨-, b1, b2⟩ := hq'
    simp only at a1 a2 b1 b2
    rcases lt_or_gt_of_ne hkl with h | h
    · by_cases h1 : (l : ℕ) = k + 1
      · refine .inr ⟨true, false, by simp [h1], ?_⟩
        simp only [Bool.cond_true]
        rw [h1] at b1
        rw [en]
        conv_lhs => rw [e]
        rw [norm_side H, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        nlinarith
      · left
        have := C.lt i (a := k + 1) (b := l) (by omega) (by omega)
        rw [en, abs_of_nonpos (by linarith)]
        linarith
    · by_cases h1 : (k : ℕ) = l + 1
      · refine .inr ⟨false, true, by simp [h1], ?_⟩
        simp only [Bool.cond_false, add_zero]
        rw [← h1] at b2
        rw [en]
        conv_lhs => rw [e]
        rw [norm_side H, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        nlinarith
      · left
        have := C.lt i (a := l + 1) (b := k) (by omega) (by omega)
        rw [en, abs_of_nonneg (by linarith)]
        linarith
  · rcases cyc_cases i j h with rfl | rfl
    · rcases sep_aux H C hM hMd i k l hq hq' with h1 | ⟨h1, h2, h3, -⟩
      · exact .inl h1
      · refine .inr ⟨true, false, ?_, ?_⟩
        · simp only [Bool.cond_true, Bool.cond_false, add_zero]
          rw [h1, h2, zero_smul, add_zero]
        · simp only [Bool.cond_true]
          rwa [h1]
    · rcases sep_aux H C hM hMd j l k hq' hq with h1 | ⟨h1, h2, -, h3⟩
      · exact .inl (by rwa [norm_sub_rev])
      · refine .inr ⟨false, true, ?_, ?_⟩
        · simp only [Bool.cond_true, Bool.cond_false, add_zero]
          rw [h1, h2, zero_smul, add_zero]
        · simp only [Bool.cond_false, add_zero]
          rw [h2, zero_smul, add_zero, norm_sub_rev q q']
          exact h3

/-- The vertices are different points. -/
lemma vtx_inj {i j : Fin 3} {k l : ℕ} (hk : k ≤ m i) (hl : l ≤ m j)
    (h : Q i + σ i k • t i = Q j + σ j l • t j) : (⟨i, k⟩ : (_ : Fin 3) × ℕ) = ⟨j, l⟩ := by
  have g0 := H.g_pos
  have d0 := C.d_pos
  have aux : ∀ (a : Fin 3) (k l : ℕ), k ≤ m a →
      Q a + σ a k • t a = Q (a + 1) + σ (a + 1) l • t (a + 1) → False := fun a k l hk h ↦ by
    have h1 := (H.transversal a (ℓ a - σ a k) (σ (a + 1) l)).1
    rw [← H.side_end, h, sub_self, norm_zero] at h1
    have h2 := C.lt a (Nat.lt_succ_of_le hk) le_rfl
    rw [Nat.succ_eq_add_one, C.last] at h2
    have h3 : 0 < |ℓ a - σ a k| := abs_pos.2 (by linarith)
    have := mul_pos g0 h3
    linarith
  by_cases hij : i = j
  · subst hij
    have h1 := norm_side H i (σ i k) (σ i l)
    rw [h, sub_self, norm_zero] at h1
    have h2 := sub_eq_zero.1 (abs_eq_zero.1 h1.symm)
    rcases lt_trichotomy k l with h3 | h3 | h3
    · linarith [C.lt i h3 (by omega)]
    · rw [h3]
    · linarith [C.lt i h3 (by omega)]
  · rcases cyc_cases i j hij with rfl | rfl
    · exact (aux _ _ _ hk h).elim
    · exact (aux _ _ _ hl h.symm).elim

end

/-- **The angles.** -/
theorem angle_eq (H : TriG g Q t ℓ) (C : Cuts d ℓ m σ) (v : Vx m) (z : ℝ²) :
    ((dat Q t nt m σ G W κ μ).fr ((dat Q t nt m σ G W κ μ).snd v)).loc z =
    refR ((dat Q t nt m σ G W κ μ).γ v)
    (((dat Q t nt m σ G W κ μ).fr ((dat Q t nt m σ G W κ μ).fst v)).loc z) := by
  obtain ⟨D, hD⟩ : ∃ D, D = dat Q t nt m σ G W κ μ := ⟨_, rfl⟩
  have key : ∀ (i : Ix m) (b : Bool), (D.fr (i, b)).loc z 1 = ht Q t i.1 z ∧ (D.fr (i, b)).loc z 0 =
      bif b then σ i.1 (i.2 + 1) - al Q t i.1 z else al Q t i.1 z - σ i.1 i.2 := fun i b ↦ by
    obtain ⟨h1, h2⟩ := PolyData.fr_loc (D := D) (i, b) z
    obtain ⟨h3, h4⟩ := loc_eq (nt := nt) (σ := σ) i z
    subst hD
    change _ = (Fr Q t nt m σ i).loc z 1 at h1
    change _ = bif b then (σ i.1 (i.2 + 1) - σ i.1 i.2) - (Fr Q t nt m σ i).loc z 0
      else (Fr Q t nt m σ i).loc z 0 at h2
    rw [h1, h2, h3, h4]
    refine ⟨rfl, ?_⟩
    cases b
    · rfl
    · simp only [Bool.cond_true]
      ring
  rw [← hD]
  rcases v with i | ⟨i, k⟩
  · have e1 : D.fst (.inl i) = (⟨i, 0⟩, false) := by rw [hD]; rfl
    have e2 : D.snd (.inl i) = (⟨i + 2, Fin.last _⟩, true) := by rw [hD]; rfl
    have e3 : D.γ (.inl i) = Real.arccos (-⟪t (i + 2), t i⟫) := by rw [hD]; rfl
    obtain ⟨a1, a2⟩ := key ⟨i, 0⟩ false
    obtain ⟨b1, b2⟩ := key ⟨i + 2, Fin.last _⟩ true
    simp only [Bool.cond_true, Bool.cond_false, Fin.val_last, Fin.val_zero, C.zero, C.last,
      sub_zero] at a1 a2 b1 b2
    have hw : 0 < wd (t (i + 2)) (t i) := H.g_pos.trans_le (H.turn' i)
    have u1 := unit_two (H.nt i)
    have u2 := unit_two (H.nt (i + 2))
    have hsq : wd (t (i + 2)) (t i) ^ 2 = 1 - (-⟪t (i + 2), t i⟫) ^ 2 := by
      rw [inner_two, wd]
      linear_combination (t (i + 2) 0 * t (i + 2) 0 + t (i + 2) 1 * t (i + 2) 1) * u1 + u2
    have hc : Real.cos (Real.arccos (-⟪t (i + 2), t i⟫)) = -⟪t (i + 2), t i⟫ := by
      have h1 : (-⟪t (i + 2), t i⟫) ^ 2 ≤ 1 := by linarith [sq_nonneg (wd (t (i + 2)) (t i))]
      have h2 : |-⟪t (i + 2), t i⟫| ≤ 1 := by rwa [abs_le_one_iff_mul_self_le_one, ← pow_two]
      exact Real.cos_arccos (abs_le.1 h2).1 (abs_le.1 h2).2
    have hs : Real.sin (Real.arccos (-⟪t (i + 2), t i⟫)) = wd (t (i + 2)) (t i) := by
      rw [Real.sin_arccos, ← hsq, Real.sqrt_sq hw.le]
    have st := H.step (i + 2)
    rw [(cyc i).1] at st
    have dz := H.decomp i z
    obtain ⟨a, ha⟩ : ∃ a, a = al Q t i z := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = ht Q t i z := ⟨_, rfl⟩
    rw [← ha, ← hb] at dz
    have hz : z - Q (i + 2) = ℓ (i + 2) • t (i + 2) + a • t i + b • J (t i) := by rw [dz, st]; abel
    have c1 : al Q t (i + 2) z = ℓ (i + 2) + a * ⟪t (i + 2), t i⟫ - b * wd (t (i + 2)) (t i) := by
      rw [al, hz]
      simp only [inner_two, wd, J, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ℓ (i + 2) * u2
    have c2 : ht Q t (i + 2) z = a * wd (t (i + 2)) (t i) + b * ⟪t (i + 2), t i⟫ := by
      rw [ht, hz]
      simp only [inner_two, wd, J, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e1, e2, e3]
    ext j
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [refR_zero, hc, hs, b2, a1, a2, c1, ← ha, ← hb]
      ring
    · rw [refR_one, hc, hs, b1, a1, a2, c2, ← ha, ← hb]
      ring
  · have e1 : D.fst (.inr ⟨i, k⟩) = (⟨i, k.succ⟩, false) := by rw [hD]; rfl
    have e2 : D.snd (.inr ⟨i, k⟩) = (⟨i, k.castSucc⟩, true) := by rw [hD]; rfl
    have e3 : D.γ (.inr ⟨i, k⟩) = Real.pi := by rw [hD]; rfl
    obtain ⟨a1, a2⟩ := key ⟨i, k.succ⟩ false
    obtain ⟨b1, b2⟩ := key ⟨i, k.castSucc⟩ true
    simp only [Bool.cond_true, Bool.cond_false, Fin.val_succ, Fin.val_castSucc] at a1 a2 b1 b2
    rw [e1, e2, e3]
    ext j
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [refR_zero, Real.cos_pi, Real.sin_pi, b2, a1, a2]
      ring
    · rw [refR_one, Real.cos_pi, Real.sin_pi, b1, a1, a2]
      ring

end Jt

end Confinement
