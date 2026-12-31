/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Profile
import Confinement.Junction.Tri
import Confinement.Filling.Chord

/-!
# The strict chord condition for the reference triangle

[CM], Lemma 7.1 (H4). On the side `i` the scalar is a chain of `2 n i + 1` teeth with half width
`a i`, and the vector is tangential.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Jp

variable (n : ℕ)

/-- The profile is symmetric. -/
lemma f_symm {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 2 * (2 * n + 1)) : f n (2 * (2 * n + 1) - x) = f n x := by
  obtain ⟨k, hk, hx⟩ := exists_piece n h0 h1
  have e : ((2 * (2 * n + 1) - k : ℕ) : ℝ) = 2 * (2 * n + 1) - k := by push_cast [hk]; ring
  have he : Even (2 * (2 * n + 1) - k) ↔ Even k := by
    rw [Nat.even_sub hk]
    simp
  have h2 := piece n (k := 2 * (2 * n + 1) - k) (by omega) (x := 2 * (2 * n + 1) - x) (by
    rw [e, show 2 * (2 * (n : ℝ) + 1) - x - (2 * (2 * n + 1) - k) = -(x - k) by ring, abs_neg]
    exact hx) (by linarith) (by linarith)
  rw [h2.2, (piece n hk hx h0 h1).2, e]
  simp only [hh, cc, he]
  ring

lemma R_symm {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2 * (2 * n + 1)) :
    R n (2 * (2 * n + 1)) - R n (2 * (2 * n + 1) - x) = R n x := by
  obtain ⟨k, hk, hx⟩ := exists_piece n h0 h1
  have e : ((2 * (2 * n + 1) - k : ℕ) : ℝ) = 2 * (2 * n + 1) - k := by push_cast [hk]; ring
  have h2 := R_piece n (k := 2 * (2 * n + 1) - k) (by omega) (x := 2 * (2 * n + 1) - x) (by
    rw [e, show 2 * (2 * (n : ℝ) + 1) - x - (2 * (2 * n + 1) - k) = -(x - k) by ring, abs_neg]
    exact hx) (by linarith) (by linarith)
  have h3 := R_center n (k := 2 * (2 * n + 1)) le_rfl
  push_cast at h3
  rw [h2, R_piece n hk hx h0 h1, h3, R_center n hk, R_center n (by omega), e]
  ring

end Jp

namespace Jt

lemma Gam_eq (G : ℝ² → ℝ) (V : ℝ² → ℝ²)
    (q q' : ℝ²) : Gam G (comps V) q q' = ⟪V q - V q', q - q'⟫ - (G q - G q') ^ 2 := by
  rw [Gam, GFrame.inner_two]
  simp [comps]

variable {n : Fin 3 → ℕ} {a : Fin 3 → ℝ} {A P τ : Fin 3 → ℝ²} {g : ℝ} {ℓ : Fin 3 → ℝ}

/-- The values on the side `i` at the distance `s` from the corner. -/
noncomputable def bG (n : Fin 3 → ℕ) (a : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  a i * Jp.f (n i) (s / a i)
noncomputable def bW (n : Fin 3 → ℕ) (a : Fin 3 → ℝ) (A τ : Fin 3 → ℝ²) (i : Fin 3) (s : ℝ) : ℝ² :=
  A i + (a i * Jp.R (n i) (s / a i)) • τ i

/-- The left-hand side of the chord condition. -/
noncomputable def gm (n : Fin 3 → ℕ) (a : Fin 3 → ℝ) (A P τ : Fin 3 → ℝ²) (i j : Fin 3)
    (s s' : ℝ) : ℝ := ⟪bW n a A τ i s - bW n a A τ j s', (P i + s • τ i) - (P j + s' • τ j)⟫ -
    (bG n a i s - bG n a j s') ^ 2

/-- The data of the reference triangle. -/
structure Refer (g : ℝ) (n : Fin 3 → ℕ) (a : Fin 3 → ℝ) (A P τ : Fin 3 → ℝ²) : Prop where
  tri : TriG g P τ fun i ↦ 2 * (2 * n i + 1) * a i
  a_pos : ∀ i, 0 < a i
  val : ∀ i, A (i + 1) = A i + (a i * (2 * (2 * n i + 1) / 12)) • τ i
  cos₁ : ∀ i, a i * max (-⟪τ i, τ (i + 1)⟫) 0 < a (i + 1)
  cos₂ : ∀ i, a (i + 1) * max (-⟪τ i, τ (i + 1)⟫) 0 < a i

lemma gm_cont (i j : Fin 3) : Continuous fun p : ℝ × ℝ ↦ gm n a A P τ i j p.1 p.2 := by
  have h1 : ∀ i, Continuous (Jp.f (n i)) := fun i ↦ Jp.f_cont _
  have h2 : ∀ i, Continuous (Jp.R (n i)) := fun i ↦ Jp.R_cont _
  have c1 : ∀ i, Continuous (bG n a i) :=
    fun i ↦ continuous_const.mul ((h1 i).comp (continuous_id.div_const _))
  have c2 : ∀ i, Continuous (bW n a A τ i) := fun i ↦
      continuous_const.add ((continuous_const.mul ((h2 i).comp (continuous_id.div_const _))).smul
      continuous_const)
  unfold gm
  exact (((c2 i).comp continuous_fst |>.sub ((c2 j).comp continuous_snd)).inner (by fun_prop)).sub
    ((((c1 i).comp continuous_fst).sub ((c1 j).comp continuous_snd)).pow 2)

lemma gm_swap (i j : Fin 3) (s s' : ℝ) : gm n a A P τ i j s s' = gm n a A P τ j i s' s := by
  rw [gm, gm, ← neg_sub (bW n a A τ j s'), ← neg_sub (P j + s' • τ j), inner_neg_neg]
  ring

lemma gm_corner (H : Refer g n a A P τ) (i : Fin 3) {s s' : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 2 * (2 * n i + 1) * a i) : gm n a A P τ i (i + 1) s s' = Jp.corner (n i) (n (i + 1))
    (a i) (a (i + 1)) (-⟪τ i, τ (i + 1)⟫) (2 * (2 * n i + 1) - s / a i) (s' / a (i + 1)) := by
  have p1 := H.a_pos i
  have p2 := H.a_pos (i + 1)
  obtain ⟨u, hu⟩ : ∃ u, u = 2 * (2 * n i + 1) - s / a i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s' / a (i + 1) := ⟨_, rfl⟩
  have k1 : s / a i ≤ 2 * (2 * n i + 1) := by rwa [div_le_iff₀ p1]
  have k0 : 0 ≤ s / a i := by positivity
  have es : s / a i = 2 * (2 * n i + 1) - u := by rw [hu]; ring
  have es1 : s = 2 * (2 * n i + 1) * a i - a i * u := by rw [hu]; field_simp; ring
  have es' : s' = a (i + 1) * v := by rw [hv]; field_simp
  have f1 : Jp.f (n i) (s / a i) = Jp.f (n i) u := by
    rw [es, Jp.f_symm _ (by rw [hu]; linarith) (by rw [hu]; linarith)]
  have f2 : Jp.R (n i) (s / a i) = 2 * (2 * n i + 1) / 12 - Jp.R (n i) u := by
    have h := Jp.R_symm (n i) (x := u) (by rw [hu]; linarith) (by rw [hu]; linarith)
    have h3 := Jp.R_center (n i) (k := 2 * (2 * n i + 1)) le_rfl
    push_cast at h3
    rw [es, ← h, h3]
    ring
  rw [← hu, ← hv, gm, bW, bW, bG, bG, f1, f2, ← hv, H.val i, H.tri.step i]
  have e1 : A i + (a i * (2 * (2 * n i + 1) / 12 - Jp.R (n i) u)) • τ i - (A i +
      (a i * (2 * (2 * n i + 1) / 12)) • τ i + (a (i + 1) * Jp.R (n (i + 1)) v) • τ (i + 1)) =
      -((a i * Jp.R (n i) u) • τ i + (a (i + 1) * Jp.R (n (i + 1)) v) • τ (i + 1)) := by module
  have e2 : P i + s • τ i - (P i + (2 * (2 * n i + 1) * a i) • τ i + s' • τ (i + 1)) =
      -((a i * u) • τ i + (a (i + 1) * v) • τ (i + 1)) := by
    rw [es1, es']
    module
  rw [e1, e2, inner_neg_neg, Jp.corner]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, H.tri.nt, real_inner_comm (τ i) (τ (i + 1))]
  ring

/-- **[CM], Lemma 7.1 (H4)**, for the reference triangle. -/
theorem gm_pos (H : Refer g n a A P τ) {i j : Fin 3} {s s' : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 2 * (2 * n i + 1) * a i) (h0' : 0 ≤ s') (h1' : s' ≤ 2 * (2 * n j + 1) * a j)
    (hne : P i + s • τ i ≠ P j + s' • τ j) : 0 < gm n a A P τ i j s s' := by
  have cross : ∀ (i : Fin 3) (s s' : ℝ), 0 ≤ s → s ≤ 2 * (2 * n i + 1) * a i → 0 ≤ s' →
      s' ≤ 2 * (2 * n (i + 1) + 1) * a (i + 1) → P i + s • τ i ≠ P (i + 1) + s' • τ (i + 1) →
      0 < gm n a A P τ i (i + 1) s s' := fun i s s' h0 h1 h0' h1' hne ↦ by
    have p1 := H.a_pos i
    have p2 := H.a_pos (i + 1)
    rw [gm_corner H i h0 h1]
    have k1 : s / a i ≤ 2 * (2 * n i + 1) := by rwa [div_le_iff₀ p1]
    have k2 : s' / a (i + 1) ≤ 2 * (2 * n (i + 1) + 1) := by rwa [div_le_iff₀ p2]
    have k0 : 0 ≤ s / a i := by positivity
    have hc : -⟪τ i, τ (i + 1)⟫ ≤ 1 := by
      have := abs_real_inner_le_norm (τ i) (τ (i + 1))
      rw [H.tri.nt, H.tri.nt, mul_one] at this
      linarith [neg_abs_le ⟪τ i, τ (i + 1)⟫]
    refine Jp.corner_pos p1 p2 (by linarith) (by positivity) (by linarith) k2 hc (H.cos₂ i)
      (H.cos₁ i) ?_
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    refine hne ?_
    have e1 : s / a i = 2 * (2 * n i + 1) := by linarith [hcon.1]
    have e2 : s' = 0 := by
      have : s' / a (i + 1) = 0 := le_antisymm hcon.2 (by positivity)
      rcases div_eq_zero_iff.1 this with h | h
      · exact h
      · linarith
    rw [e2, zero_smul, add_zero, H.tri.step i, ← e1, div_mul_cancel₀ _ p1.ne']
  by_cases hij : i = j
  · subst hij
    have p1 := H.a_pos i
    have key : ∀ s s', 0 ≤ s → s < s' → s' ≤ 2 * (2 * n i + 1) * a i → 0 < gm n a A P τ i i s' s :=
      fun s s' h0 h h1 ↦ by
      have h2 := Jp.defect_pos (n i) (x := s / a i) (y := s' / a i) (by positivity) (by gcongr)
          (by rwa [div_le_iff₀ p1])
      have e1 : bW n a A τ i s' - bW n a A τ i s =
          (a i * (Jp.R (n i) (s' / a i) - Jp.R (n i) (s / a i))) • τ i := by rw [bW, bW]; module
      have e2 : (P i + s' • τ i) - (P i + s • τ i) = (s' - s) • τ i := by module
      rw [gm, e1, e2, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        H.tri.nt, bG, bG]
      have e3 : a i * (Jp.R (n i) (s' / a i) - Jp.R (n i) (s / a i)) * ((s' - s) * 1 ^ 2) -
          (a i * Jp.f (n i) (s' / a i) - a i * Jp.f (n i) (s / a i)) ^ 2 =
          a i ^ 2 * ((s' / a i - s / a i) * (Jp.R (n i) (s' / a i) - Jp.R (n i) (s / a i)) -
          (Jp.f (n i) (s' / a i) - Jp.f (n i) (s / a i)) ^ 2) := by
        field_simp
      rw [e3]
      positivity
    rcases lt_trichotomy s s' with h | h | h
    · rw [gm_swap]
      exact key s s' h0 h h1'
    · exact absurd (by rw [h]) hne
    · exact key s' s h0' h h1
  · rcases cyc_cases i j hij with rfl | rfl
    · exact cross _ _ _ h0 h1 h0' h1' hne
    · rw [gm_swap]
      exact cross _ _ _ h0' h1' h0 h1 hne.symm

/-- The chord condition is uniform for points with a positive distance. -/
theorem gm_unif (H : Refer g n a A P τ) {r : ℝ} (hr : 0 < r) : ∃ m₀, 0 < m₀ ∧ ∀ i j : Fin 3,
    ∀ s s', 0 ≤ s → s ≤ 2 * (2 * n i + 1) * a i → 0 ≤ s' → s' ≤ 2 * (2 * n j + 1) * a j →
    r ≤ ‖(P i + s • τ i) - (P j + s' • τ j)‖ → m₀ < gm n a A P τ i j s s' := by
  have key : ∀ i j : Fin 3, ∃ m₀,
      0 < m₀ ∧ ∀ s s', 0 ≤ s → s ≤ 2 * (2 * n i + 1) * a i → 0 ≤ s' → s' ≤ 2 * (2 * n j + 1) * a j →
      r ≤ ‖(P i + s • τ i) - (P j + s' • τ j)‖ → m₀ < gm n a A P τ i j s s' := fun i j ↦ by
    obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ),
        K = (Icc 0 (2 * (2 * n i + 1) * a i) ×ˢ Icc 0 (2 * (2 * n j + 1) * a j)) ∩
        {p | r ≤ ‖(P i + p.1 • τ i) - (P j + p.2 • τ j)‖} := ⟨_, rfl⟩
    have cK : IsCompact K := by
      rw [hK]
      exact (isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_le continuous_const (by fun_prop))
    rcases K.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun s s' h0 h1 h0' h1' hs ↦ ?_⟩
      have : (s, s') ∈ K := by rw [hK]; exact ⟨⟨⟨h0, h1⟩, h0', h1'⟩, hs⟩
      rw [h] at this
      exact this.elim
    · obtain ⟨p, hp, hmin⟩ :=
        cK.exists_isMinOn h (gm_cont (n := n) (A := A) (P := P) (τ := τ) i j).continuousOn
      have h2 : 0 < gm n a A P τ i j p.1 p.2 := by
        rw [hK] at hp
        refine gm_pos H hp.1.1.1 hp.1.1.2 hp.1.2.1 hp.1.2.2 fun h ↦ ?_
        have := hp.2
        rw [mem_ofPred_eq, h, sub_self, norm_zero] at this
        linarith
      refine ⟨_, half_pos h2, fun s s' h0 h1 h0' h1' hs ↦ ?_⟩
      have h3 := hmin (show (s, s') ∈ K by rw [hK]; exact ⟨⟨⟨h0, h1⟩, h0', h1'⟩, hs⟩)
      have h4 : gm n a A P τ i j p.1 p.2 ≤ gm n a A P τ i j s s' := h3
      linarith
  choose m₀ h0 h using key
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun p : Fin 3 × Fin 3 ↦ m₀ p.1 p.2
  exact ⟨m₀ i₀.1 i₀.2,
    h0 _ _, fun i j s s' a b c d e ↦ (hi₀ (i, j)).trans_lt (h i j s s' a b c d e)⟩

end Jt

end Confinement
