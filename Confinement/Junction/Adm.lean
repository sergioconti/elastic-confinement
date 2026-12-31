/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Poly

/-!
# The assumptions of the filling lemma in a junction

[CM], Lemma 7.1: the conditions (H1)-(H3) for the triangle. The constant does not depend on the
number of the pieces.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

lemma Side.mono {M M' ℓ : ℝ} {g : ℝ² → ℝ} {V : ℝ² → ℝ²} {κ m : ℝ → ℝ} (S : Side M ℓ g V κ m)
    (h1 : 1 ≤ M) (h : M ≤ M') : Side M' ℓ g V κ m := by
  have h0 : 0 < M := by linarith
  have h2 : 1 / M' ≤ 1 / M := one_div_le_one_div_of_le h0 h
  have hs : sideN M' ℓ ⊆ sideN M ℓ :=
    fun q hq ↦ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2]⟩
  have hx : ∀ x ∈ Ioo (-(1 / M')) (ℓ + 1 / M'), x ∈ Ioo (-(1 / M)) (ℓ + 1 / M) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact
    { smooth_g := fun q hq ↦ S.smooth_g q (hs hq)
      smooth_V := fun q hq ↦ S.smooth_V q (hs hq)
      exact := fun q hq ↦ S.exact q (hs hq)
      grad_g := fun q hq ↦ (S.grad_g q (hs hq)).trans h
      grad_V := fun q hq ↦ (S.grad_V q (hs hq)).trans h
      hess_lip := fun q hq q' hq' ↦ (S.hess_lip q (hs hq) q' (hs hq')).trans (by gcongr)
      hess_side := fun x h' ↦ S.hess_side x (hx x h')
      smooth_κ := fun x h' ↦ S.smooth_κ x (hx x h')
      smooth_m := fun x h' ↦ S.smooth_m x (hx x h')
      bd_κ := fun x h' ↦ ⟨(S.bd_κ x (hx x h')).1.trans h, (S.bd_κ x (hx x h')).2.1.trans h,
          (S.bd_κ x (hx x h')).2.2.trans h⟩
      bd_m := fun x h' ↦ ⟨(S.bd_m x (hx x h')).1.trans h, (S.bd_m x (hx x h')).2.1.trans h,
          (S.bd_m x (hx x h')).2.2.trans h⟩
      κ_ge := fun x h' ↦ (S.κ_ge x (hx x h')).trans (by gcongr) }

namespace Jt

variable {Q t : Fin 3 → ℝ²} {nt : ∀ i, ‖t i‖ = 1} {m : Fin 3 → ℕ} {σ : Fin 3 → ℕ → ℝ}
  {G : Ix m → ℝ² → ℝ} {W : Ix m → ℝ² → ℝ²} {κ μ : Ix m → ℝ → ℝ} {g d : ℝ} {ℓ : Fin 3 → ℝ}

/-- The end points of a piece belong to it. -/
lemma end_mem (H : TriG g Q t ℓ) (C : Cuts d ℓ m σ) (i : Ix m) (b : Bool) :
    Q i.1 + σ i.1 (i.2 + bif b then 1 else 0) • t i.1 ∈ sd Q t m σ i := by
  obtain ⟨h1, h2, -⟩ := H.point i.1 (σ i.1 (i.2 + bif b then 1 else 0))
  have h3 := C.gap i.1 i.2 (by omega)
  have h4 := C.d_pos
  refine ⟨h1, ?_, ?_⟩ <;> rw [h2] <;> cases b <;>
    simp only [Bool.cond_true, Bool.cond_false, add_zero] <;> linarith

/-- Every end of a piece belongs to a vertex. -/
lemma ends (e : Ix m × Bool) :
    ∃ v, e = (dat Q t nt m σ G W κ μ).fst v ∨ e = (dat Q t nt m σ G W κ μ).snd v := by
  obtain ⟨⟨i, k⟩, b⟩ := e
  cases b
  · refine Fin.cases ⟨.inl i, .inl rfl⟩ (fun k ↦ ⟨.inr ⟨i, k⟩, .inl rfl⟩) k
  · refine Fin.lastCases ⟨.inl (i + 1), .inr ?_⟩ (fun k ↦ ⟨.inr ⟨i, k⟩, .inr rfl⟩) k
    change _ = ((⟨i + 1 + 2, Fin.last _⟩ : Ix m), true)
    rw [(cyc i).2.1]

/-- The two pieces at a vertex have a common end point. -/
lemma common (H : TriG g Q t ℓ) (C : Cuts d ℓ m σ) (v : Vx m) :
    ((dat Q t nt m σ G W κ μ).fr ((dat Q t nt m σ G W κ μ).snd v)).p =
    ((dat Q t nt m σ G W κ μ).fr ((dat Q t nt m σ G W κ μ).fst v)).p := by
  have h := angle_eq (nt := nt) (G := G) (W := W) (κ := κ) (μ := μ) H C v
      ((dat Q t nt m σ G W κ μ).fr ((dat Q t nt m σ G W κ μ).fst v)).p
  rw [Frame.loc_p, map_zero] at h
  have h1 := Frame.norm_loc ((dat Q t nt m σ G W κ μ).fr ((dat Q t nt m σ G W κ μ).snd v))
      ((dat Q t nt m σ G W κ μ).fr ((dat Q t nt m σ G W κ μ).fst v)).p
  rw [h, norm_zero] at h1
  exact (sub_eq_zero.1 (norm_eq_zero.1 h1.symm)).symm

/-- **The boundary values are well defined.** -/
theorem bdv_eq (H : TriG g Q t ℓ) (C : Cuts d ℓ m σ) {E : Type} [Zero E] {B : Ix m → ℝ² → E}
    (hB : ∀ v, B ((dat Q t nt m σ G W κ μ).fst v).1 ((dat Q t nt m σ G W κ μ).fr
    ((dat Q t nt m σ G W κ μ).fst v)).p = B ((dat Q t nt m σ G W κ μ).snd v).1
    ((dat Q t nt m σ G W κ μ).fr ((dat Q t nt m σ G W κ μ).fst v)).p)
    {i : Ix m} {z : ℝ²} (hz : z ∈ sd Q t m σ i) : bdv Q t m σ B z = B i z := by
  have h : ∃ i, z ∈ sd Q t m σ i := ⟨i, hz⟩
  rw [bdv, dite_eq_left h]
  obtain ⟨j, hj⟩ : ∃ j, j = h.choose := ⟨_, rfl⟩
  have hzj : z ∈ sd Q t m σ j := hj ▸ h.choose_spec
  rw [← hj]
  by_cases hij : j = i
  · rw [hij]
  have g0 := H.g_pos
  have d0 := C.d_pos
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + 1 / g + 1 / (g * d) + 1 / d := ⟨_, rfl⟩
  have k1 : 0 < 1 / g := by positivity
  have k2 : 0 < 1 / (g * d) := by positivity
  have k3 : 0 < 1 / d := by positivity
  have M0 : 0 < M := by linarith
  rcases sep H C (M := M) (by linarith) (by linarith) (by linarith) (by linarith) j i hij hzj hz
      with h1 | ⟨a, b, h1, h2⟩
  · rw [sub_self, norm_zero] at h1
    have : 0 < 1 / M := by positivity
    linarith
  · rw [sub_self, norm_zero, mul_zero] at h2
    have h3 := sub_eq_zero.1 (norm_le_zero_iff.1 h2)
    have e1 := end_eq (Q := Q) (nt := nt) (σ := σ) (G := G) (W := W) (κ := κ) (μ := μ) j a
    have e2 := end_eq (Q := Q) (nt := nt) (σ := σ) (G := G) (W := W) (κ := κ) (μ := μ) i b
    rw [← h3] at e1 h1
    rw [← h1] at e2
    obtain ⟨v, hv⟩ :=
      ends (Q := Q) (t := t) (nt := nt) (σ := σ) (G := G) (W := W) (κ := κ) (μ := μ) (j, a)
    obtain ⟨v', hv'⟩ :=
      ends (Q := Q) (t := t) (nt := nt) (σ := σ) (G := G) (W := W) (κ := κ) (μ := μ) (i, b)
    have c := common (Q := Q) (nt := nt) (σ := σ) (G := G) (W := W) (κ := κ) (μ := μ) H C v
    have c' := common (Q := Q) (nt := nt) (σ := σ) (G := G) (W := W) (κ := κ) (μ := μ) H C v'
    have p1 : ((dat Q t nt m σ G W κ μ).fr ((dat Q t nt m σ G W κ μ).fst v)).p = z := by
      rcases hv with hv | hv
      · rw [← hv, e1]
      · rw [← c, ← hv, e1]
    have p2 : ((dat Q t nt m σ G W κ μ).fr ((dat Q t nt m σ G W κ μ).fst v')).p = z := by
      rcases hv' with hv | hv
      · rw [← hv, e2]
      · rw [← c', ← hv, e2]
    have hvv : v = v' := by
      obtain ⟨u1, u2⟩ :=
        vk_spec (Q := Q) (t := t) (nt := nt) (σ := σ) (G := G) (W := W) (κ := κ) (μ := μ) v
      obtain ⟨u1', u2'⟩ :=
        vk_spec (Q := Q) (t := t) (nt := nt) (σ := σ) (G := G) (W := W) (κ := κ) (μ := μ) v'
      rw [p1] at u2
      rw [p2] at u2'
      exact vk_inj (vtx_inj H C u1 u1' (u2.symm.trans u2'))
    subst hvv
    have hb := hB v
    rw [p1] at hb
    rcases hv with hv | hv <;> rcases hv' with hv' | hv'
    · exact absurd (congrArg Prod.fst (hv.trans hv'.symm)) hij
    · rw [← hv, ← hv'] at hb
      exact hb
    · rw [← hv, ← hv'] at hb
      exact hb.symm
    · exact absurd (congrArg Prod.fst (hv.trans hv'.symm)) hij

/-- The boundary values on a side. -/
lemma lip_side (H : TriG g Q t ℓ) (C : Cuts d ℓ m σ) {E : Type} [NormedAddCommGroup E] {B : ℝ² → E}
    {M : ℝ} (hB : ∀ i, ∀ q ∈ sd Q t m σ i, ∀ q' ∈ sd Q t m σ i, ‖B q - B q'‖ ≤ M * ‖q - q'‖)
    (i : Fin 3) {s s' : ℝ} (h0 : 0 ≤ s) (hs : s ≤ s') (h1 : s' ≤ ℓ i) :
    ‖B (Q i + s • t i) - B (Q i + s' • t i)‖ ≤ M * (s' - s) := by
  have pc : ∀ k ≤ m i, ∀ s s', σ i k ≤ s → s ≤ s' →
      s' ≤ σ i (k + 1) → ‖B (Q i + s • t i) - B (Q i + s' • t i)‖ ≤ M * (s' - s) :=
    fun k hk s s' a b c ↦ by
    obtain ⟨h1, h2, -⟩ := H.point i s
    obtain ⟨h1', h2', -⟩ := H.point i s'
    have := hB ⟨i, k, Nat.lt_succ_of_le hk⟩ _ ⟨h1, by rw [h2]; exact a, by rw [h2]; exact b.trans c⟩
        _ ⟨h1', by rw [h2']; exact a.trans b, by rw [h2']; exact c⟩
    rwa [norm_side H, abs_of_nonpos (by linarith), neg_sub] at this
  have key : ∀ k ≤ m i + 1, ∀ s s', 0 ≤ s → s ≤ s' →
      s' ≤ σ i k → ‖B (Q i + s • t i) - B (Q i + s' • t i)‖ ≤ M * (s' - s) := fun k ↦ by
    induction k with
    | zero =>
      intro _ s s' a b c
      rw [C.zero] at c
      have h1 : s = s' := by linarith
      rw [h1]
      simp
    | succ k ih =>
      intro hk s s' a b c
      rcases le_total s' (σ i k) with h | h
      · exact ih (by omega) s s' a b h
      · rcases le_total (σ i k) s with h' | h'
        · exact pc k (by omega) s s' h' b c
        · have h1 := ih (by omega) s (σ i k) a h' le_rfl
          have h2 := pc k (by omega) (σ i k) s' le_rfl h c
          have h3 := norm_sub_le_norm_sub_add_norm_sub (B (Q i + s • t i)) (B (Q i + σ i k • t i))
              (B (Q i + s' • t i))
          linarith
  exact key _ le_rfl s s' h0 hs (by rw [C.last]; exact h1)

/-- **The boundary values are Lipschitz.** -/
theorem lip_bdry (H : TriG g Q t ℓ) (C : Cuts d ℓ m σ) {E : Type}
    [NormedAddCommGroup E] {B : ℝ² → E} {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ i, ∀ q ∈ sd Q t m σ i, ∀ q' ∈ sd Q t m σ i, ‖B q - B q'‖ ≤ M * ‖q - q'‖)
    {q q' : ℝ²} (hq : q ∈ frontier (Om Q t))
    (hq' : q' ∈ frontier (Om Q t)) : ‖B q - B q'‖ ≤ (M + 2 * M / g) * ‖q - q'‖ := by
  have g0 := H.g_pos
  rw [H.frontier_eq] at hq hq'
  obtain ⟨i, s, h0, h1, rfl⟩ := hq
  obtain ⟨j, s', h0', h1', rfl⟩ := hq'
  have k0 : 0 ≤ 2 * M / g := by positivity
  have cross : ∀ (i : Fin 3) (s s' : ℝ), 0 ≤ s → s ≤ ℓ i → 0 ≤ s' →
      s' ≤ ℓ (i + 1) → ‖B (Q i + s • t i) - B (Q (i + 1) + s' • t (i + 1))‖ ≤
      (M + 2 * M / g) * ‖(Q i + s • t i) - (Q (i + 1) + s' • t (i + 1))‖ :=
    fun i s s' h0 h1 h0' h1' ↦ by
    have a1 := lip_side H C hB i h0 h1 le_rfl
    have a2 := lip_side H C hB (i + 1) le_rfl h0' h1'
    rw [zero_smul, add_zero, sub_zero] at a2
    rw [← H.step] at a1
    obtain ⟨b1, b2⟩ := H.transversal i (ℓ i - s) s'
    rw [← H.side_end, abs_of_nonneg (by linarith)] at b1
    rw [← H.side_end, abs_of_nonneg h0'] at b2
    obtain ⟨D, hD⟩ : ∃ D, D = ‖(Q i + s • t i) - (Q (i + 1) + s' • t (i + 1))‖ := ⟨_, rfl⟩
    rw [← hD] at b1 b2 ⊢
    have h3 := norm_sub_le_norm_sub_add_norm_sub (B (Q i + s • t i)) (B (Q (i + 1)))
        (B (Q (i + 1) + s' • t (i + 1)))
    have c1 : ℓ i - s ≤ D / g := by rw [le_div_iff₀ g0]; linarith
    have c2 : s' ≤ D / g := by rw [le_div_iff₀ g0]; linarith
    have hD0 : 0 ≤ D := hD ▸ norm_nonneg _
    calc _ ≤ M * (ℓ i - s) + M * s' := by linarith
      _ ≤ M * (D / g) + M * (D / g) := by gcongr
      _ = 2 * M / g * D := by ring
      _ ≤ _ := by gcongr; linarith
  by_cases hij : i = j
  · subst hij
    rw [norm_side H]
    have : M * |s - s'| ≤ (M + 2 * M / g) * |s - s'| := by gcongr; linarith
    refine le_trans ?_ this
    rcases le_total s s' with h | h
    · rw [abs_of_nonpos (by linarith), neg_sub]
      exact lip_side H C hB i h0 h h1'
    · rw [abs_of_nonneg (by linarith), norm_sub_rev]
      exact lip_side H C hB i h0' h h1
  · rcases cyc_cases i j hij with rfl | rfl
    · exact cross _ _ _ h0 h1 h0' h1'
    · rw [norm_sub_rev, norm_sub_rev (Q (j + 1) + s • t (j + 1))]
      exact cross _ _ _ h0' h1' h0 h1

/-- The angle and the sign of a vertex. -/
lemma vtype (H : TriG g Q t ℓ) {M : ℝ} (hM : 1 / g ≤ M)
    (v : Vx m) : VType (1 / M) ((dat Q t nt m σ G W κ μ).γ v) ((dat Q t nt m σ G W κ μ).ς v) := by
  have g0 := H.g_pos
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  rcases v with i | i
  · left
    obtain ⟨c, hc⟩ : ∃ c, c = -⟪t (i + 2), t i⟫ := ⟨_, rfl⟩
    change 1 / M ≤ Real.arccos (-⟪t (i + 2), t i⟫) ∧
      Real.arccos (-⟪t (i + 2), t i⟫) ≤ Real.pi - 1 / M ∧ (1 : ℝ) = 1
    have hw : g ≤ wd (t (i + 2)) (t i) := H.turn' i
    have u1 := unit_two (H.nt i)
    have u2 := unit_two (H.nt (i + 2))
    have hsq : wd (t (i + 2)) (t i) ^ 2 = 1 - (-⟪t (i + 2), t i⟫) ^ 2 := by
      rw [GFrame.inner_two, wd]
      linear_combination (t (i + 2) 0 * t (i + 2) 0 + t (i + 2) 1 * t (i + 2) 1) * u1 + u2
    have hs : Real.sin (Real.arccos (-⟪t (i + 2), t i⟫)) = wd (t (i + 2)) (t i) := by
      rw [Real.sin_arccos, ← hsq, Real.sqrt_sq (g0.le.trans hw)]
    have h1 : 1 / M ≤ g := by
      rw [div_le_iff₀ M0]
      rwa [div_le_iff₀ g0, mul_comm] at hM
    have h2 := Real.sin_le (Real.arccos_nonneg (-⟪t (i + 2), t i⟫))
    have h3 := Real.sin_le (sub_nonneg.2 (Real.arccos_le_pi (-⟪t (i + 2), t i⟫)))
    rw [Real.sin_pi_sub] at h3
    exact ⟨by linarith, by linarith, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- A field on a piece is Lipschitz. -/
lemma piece_lip {M : ℝ} (hM : 1 ≤ M) (i : Ix m) (S : Side M ((dat Q t nt m σ G W κ μ).ℓ i)
    ((dat Q t nt m σ G W κ μ).g i) ((dat Q t nt m σ G W κ μ).V i) (κ i) (μ i)) {q q' : ℝ²}
    (hq : q ∈ sd Q t m σ i) (hq' : q' ∈ sd Q t m σ i) : ‖G i q - G i q'‖ ≤
    M * ‖q - q'‖ ∧ ‖W i q - W i q'‖ ≤ M * ‖q - q'‖ := by
  have hM0 : 0 < 1 / M := by positivity
  have mem : ∀ q ∈ sd Q t m σ i, (Fr Q t nt m σ i).loc q ∈ sideN M ((dat Q t nt m σ G W κ μ).ℓ i) :=
    fun q hq ↦ by
    obtain ⟨h1, h2⟩ := loc_eq (nt := nt) (σ := σ) i q
    change (-(1 / M) < (Fr Q t nt m σ i).loc q 0 ∧ (Fr Q t nt m σ i).loc q 0 <
      (σ i.1 (i.2 + 1) - σ i.1 i.2) + 1 / M) ∧ |(Fr Q t nt m σ i).loc q 1| < 1 / M
    rw [h1, h2, hq.1, abs_zero]
    exact ⟨⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, hM0⟩
  have hn := (Fr Q t nt m σ i).norm_loc_sub q q'
  have a1 :=
    (convex_sideN M ((dat Q t nt m σ G W κ μ).ℓ i)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y hy ↦ (S.smooth_g y hy).differentiableAt (by simp)) S.grad_g (mem q' hq') (mem q hq)
  have a2 :=
    (convex_sideN M ((dat Q t nt m σ G W κ μ).ℓ i)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y hy ↦ (S.smooth_V y hy).differentiableAt (by simp)) S.grad_V (mem q' hq') (mem q hq)
  rw [hn] at a1 a2
  change ‖G i ((Fr Q t nt m σ i).pt ((Fr Q t nt m σ i).loc q)) -
    G i ((Fr Q t nt m σ i).pt ((Fr Q t nt m σ i).loc q'))‖ ≤ _ at a1
  change ‖(Fr Q t nt m σ i).R (W i ((Fr Q t nt m σ i).pt ((Fr Q t nt m σ i).loc q))) -
    (Fr Q t nt m σ i).R (W i ((Fr Q t nt m σ i).pt ((Fr Q t nt m σ i).loc q')))‖ ≤ _ at a2
  rw [Frame.pt_loc, Frame.pt_loc] at a1
  rw [← map_sub, LinearIsometryEquiv.norm_map, Frame.pt_loc, Frame.pt_loc] at a2
  exact ⟨a1, a2⟩

/-- **[CM], Lemma 7.1, (H1)-(H3).** The constant `M` depends only on the angles, on the lengths of
the pieces and on the exact pairs, and not on their number. -/
theorem adm {g d M₀ : ℝ} (hg : 0 < g) (hd : 0 < d)
  (hM₀ : 1 ≤ M₀) : ∃ M, M₀ ≤ M ∧ ∀ (L ε r₁ m₀ : ℝ) (Q t : Fin 3 → ℝ²) (nt : ∀ i, ‖t i‖ = 1)
  (ℓ : Fin 3 → ℝ) (m : Fin 3 → ℕ) (σ : Fin 3 → ℕ → ℝ) (G : Ix m → ℝ² → ℝ) (W : Ix m → ℝ² → ℝ²)
  (κ μ : Ix m → ℝ → ℝ), TriG g Q t ℓ → Cuts d ℓ m σ → (∀ i, ℓ i ≤ L) →
    let D := dat Q t nt m σ G W κ μ
    (∀ i, Side M₀ (D.ℓ i) (D.g i) (D.V i) (κ i) (μ i)) →
    (∀ v, G (D.fst v).1 (D.fr (D.fst v)).p = G (D.snd v).1 (D.fr (D.fst v)).p ∧
    W (D.fst v).1 (D.fr (D.fst v)).p = W (D.snd v).1 (D.fr (D.fst v)).p ∧
    fderiv ℝ (G (D.fst v).1) (D.fr (D.fst v)).p = fderiv ℝ (G (D.snd v).1) (D.fr (D.fst v)).p ∧
    fderiv ℝ (W (D.fst v).1) (D.fr (D.fst v)).p = fderiv ℝ (W (D.snd v).1) (D.fr (D.fst v)).p) →
    (∀ v, |D.κe (D.fst v) 0 - D.ς v * D.κe (D.snd v) 0| ≤ ε) → (∀ v, |D.me (D.fst v) 0| ≤ ε ∧
    |D.me (D.snd v) 0| ≤ ε) → (∀ p ∈ frontier (Om Q t), ∀ p' ∈ frontier (Om Q t),
    r₁ ≤ ‖p - p'‖ → m₀ ≤ Gam D.Gb (comps D.Vb) p p') → D.Admissible M (4 * L / g) ε r₁ m₀ := by
  obtain ⟨M, hM⟩ : ∃ M, M = M₀ + 2 * M₀ / g + 1 / g + 1 / (g * d) + 1 / d := ⟨_, rfl⟩
  have k1 : 0 < 1 / g := by positivity
  have k2 : 0 < 1 / (g * d) := by positivity
  have k3 : 0 < 1 / d := by positivity
  have k4 : 0 < 2 * M₀ / g := by positivity
  have hM' : M₀ ≤ M := by linarith
  have M0 : 0 < M := by linarith
  refine ⟨M, hM', fun L ε r₁ m₀ Q t nt ℓ m σ G W κ μ H C hL ↦ ?_⟩
  intro D hS hv hκ hμ hch
  have hgw : ∀ i, D.gw i = G i := fun i ↦ gw_eq i
  have hVw : ∀ i, D.Vw i = W i := fun i ↦ Vw_eq i
  have hsd : ∀ i, D.side i = sd Q t m σ i := fun i ↦ side_eq i
  have hGb : ∀ i, ∀ z ∈ sd Q t m σ i, D.Gb z = G i z :=
    fun i z hz ↦ bdv_eq (nt := nt) (G := G) (W := W) (κ := κ) (μ := μ) H C (fun v ↦ (hv v).1) hz
  have hVb : ∀ i, ∀ z ∈ sd Q t m σ i, D.Vb z = W i z :=
    fun i z hz ↦ bdv_eq (nt := nt) (G := G) (W := W) (κ := κ) (μ := μ) H C (fun v ↦ (hv v).2.1) hz
  have hnear : ∀ r z, z ∉ D.nearΦ r := fun r z ⟨q, hq, _⟩ ↦ hq
  refine
    { isOpen := isOpen_Om
      conv := convex_Om
      diam := fun q hq q' hq' ↦ H.diam hL hq hq'
      nonempty := ⟨⟨0, 0⟩⟩
      inside := fun i z hz ↦ ?_
      length := fun i ↦ ?_
      bdry := ?_
      sep := fun i j hij q hq q' hq' ↦ ?_
      sepΦ := fun i q hq q' hq' ↦ hq'.elim
      ends := fun e ↦ .inr (ends e)
      vertex_free := fun v h ↦ h
      vertex_inj := fun v v' h ↦ ?_
      angle := angle_eq H C
      type := vtype H (by linarith)
      exact := fun i ↦ (hS i).mono hM₀ hM'
      grad := fun v ↦ by rw [hgw, hgw, hVw, hVw]; exact (hv v).2.2
      curv := hκ
      kernel := hμ
      free := fun z _ h ↦ (hnear _ _ h).elim
      free_side := fun i z _ h ↦ (hnear _ _ h).elim
      free_bdry := fun z _ h ↦ (hnear _ _ h).elim
      bd_exact := fun i q hq ↦ ?_
      bd_lip := fun p hp p' hp' ↦ ?_
      chord := hch }
  · change 0 < (Fr Q t nt m σ i).loc z 1
    rw [(loc_eq i z).2]
    exact hz i.1
  · change 1 / M ≤ σ i.1 (i.2 + 1) - σ i.1 i.2
    have h1 := C.gap i.1 i.2 (by omega)
    have h2 : 1 / M ≤ d := by
      have : 1 / d ≤ M := by linarith
      rw [div_le_iff₀ M0]
      rwa [div_le_iff₀ hd, mul_comm] at this
    linarith
  · change frontier (Om Q t) = (⋃ i, D.side i) ∪ ∅
    rw [union_empty, bdry_eq H C]
    exact iUnion_congr fun i ↦ (hsd i).symm
  · rw [hsd] at hq hq'
    rcases sep H C (M := M) (by linarith) (by linarith) (by linarith) (by linarith) i j hij hq hq'
        with h | ⟨a, b, h1, h2⟩
    · exact .inl h
    · refine .inr ⟨a, b, ?_, ?_⟩
      · exact (end_eq i a).trans (h1.trans (end_eq j b).symm)
      · have := end_eq (Q := Q) (nt := nt) (σ := σ) (G := G) (W := W) (κ := κ) (μ := μ) i a
        rw [this]
        exact h2
  · obtain ⟨u1, u2⟩ :=
      vk_spec (Q := Q) (t := t) (nt := nt) (σ := σ) (G := G) (W := W) (κ := κ) (μ := μ) v
    obtain ⟨u1', u2'⟩ :=
      vk_spec (Q := Q) (t := t) (nt := nt) (σ := σ) (G := G) (W := W) (κ := κ) (μ := μ) v'
    exact vk_inj (vtx_inj H C u1 u1' (u2.symm.trans (h.trans u2')))
  · rw [hsd] at hq
    rw [hgw, hVw]
    exact ⟨hGb i q hq, hVb i q hq⟩
  · have hc : M₀ + 2 * M₀ / g ≤ M := by linarith
    have a1 := lip_bdry H C (B := D.Gb) (by linarith : 0 ≤ M₀) (fun i q hq q'
        hq' ↦ by rw [hGb i q hq, hGb i q' hq']; exact (piece_lip hM₀ i (hS i) hq hq').1) hp hp'
    have a2 := lip_bdry H C (B := D.Vb) (by linarith : 0 ≤ M₀) (fun i q hq q'
        hq' ↦ by rw [hVb i q hq, hVb i q' hq']; exact (piece_lip hM₀ i (hS i) hq hq').2) hp hp'
    exact ⟨a1.trans (by gcongr), a2.trans (by gcongr)⟩

end Jt

end Confinement
