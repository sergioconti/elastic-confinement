/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Fill
import Confinement.Regions.Contact

/-!
# The junction up to its sides

[CM], Section 7.2, "Coverage and traces". The scalar in the junction has a Lipschitz gradient in an
open triangle, hence it has derivatives up to the boundary (`closure_deriv`). Between two knots of a
side they are the derivatives of the strip, by `Jt.Filled.near`; at the knots and at the corners
this follows by continuity (`Jt.Filled.side`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A closed condition on pairs of points extends to the closure. -/
lemma closure_pairs {Ω : Set ℝ²} {S : ℝ² → ℝ² → Prop} (hS : IsClosed {p : ℝ² × ℝ² | S p.1 p.2})
    (h : ∀ X ∈ Ω, ∀ Y ∈ Ω, S X Y) : ∀ X ∈ closure Ω, ∀ Y ∈ closure Ω, S X Y := by
  have h3 : Ω ×ˢ Ω ⊆ {p : ℝ² × ℝ² | S p.1 p.2} := fun p hp ↦ h p.1 hp.1 p.2 hp.2
  intro X hX Y hY
  have h4 : (X, Y) ∈ closure (Ω ×ˢ Ω) := by rw [closure_prod_eq]; exact ⟨hX, hY⟩
  exact hS.closure_subset_iff.2 h3 h4

/-- The Taylor formula on a convex set. -/
lemma taylor_convex {Ω : Set ℝ²} (hΩ : Convex ℝ Ω) {f : ℝ² → ℝ}
    (hd : ∀ X ∈ Ω, DifferentiableAt ℝ f X) {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ X ∈ Ω, ∀ Y ∈ Ω, ‖fderiv ℝ f X - fderiv ℝ f Y‖ ≤ K * ‖X - Y‖) :
    ∀ X ∈ Ω, ∀ Y ∈ Ω, ‖f Y - f X - fderiv ℝ f X (Y - X)‖ ≤ K * ‖Y - X‖ * ‖Y - X‖ := by
  intro X hX Y hY
  have h1 : ∀ Z ∈ Ω ∩ closedBall X ‖Y - X‖, HasFDerivWithinAt f (fderiv ℝ f Z)
      (Ω ∩ closedBall X ‖Y - X‖) Z := fun Z hZ ↦ (hd Z hZ.1).hasFDerivAt.hasFDerivWithinAt
  have h2 : ∀ Z ∈ Ω ∩ closedBall X ‖Y - X‖, ‖fderiv ℝ f Z - fderiv ℝ f X‖ ≤ K * ‖Y - X‖ :=
    fun Z hZ ↦ by
    refine (hL Z hZ.1 X hX).trans ?_
    have := hZ.2
    rw [mem_closedBall, dist_eq_norm] at this
    gcongr
  exact (hΩ.inter (convex_closedBall X ‖Y - X‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le' h1 h2
    ⟨hX, mem_closedBall_self (norm_nonneg _)⟩ ⟨hY, by rw [mem_closedBall, dist_eq_norm]⟩

/-- **Derivatives up to the boundary.** -/
theorem closure_deriv {Ω : Set ℝ²} (hΩ : Convex ℝ Ω) {f : ℝ² → ℝ}
    (hf : Continuous f) (hd : ∀ X ∈ Ω, DifferentiableAt ℝ f X) {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ X ∈ Ω, ∀ Y ∈ Ω, ‖fderiv ℝ f X - fderiv ℝ f Y‖ ≤ K * ‖X - Y‖) :
    ∃ D : ℝ² → ℝ² →L[ℝ] ℝ, Continuous D ∧ (∀ X ∈ Ω, D X = fderiv ℝ f X) ∧
    (∀ X ∈ closure Ω, HasFDerivWithinAt f (D X) (closure Ω) X) ∧
    ∀ X ∈ closure Ω, ∀ Y ∈ closure Ω, ‖D X - D Y‖ ≤ K * ‖X - Y‖ := by
  have h1 : LipschitzOnWith K.toNNReal (fderiv ℝ f) Ω :=
    LipschitzOnWith.of_dist_le_mul fun X hX Y hY ↦ by
    rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
    exact hL X hX Y hY
  obtain ⟨D, hD, eD⟩ := h1.extend_finite_dimension
  have cD := hD.continuous
  have key :
      ∀ X ∈ closure Ω, ∀ Y ∈ closure Ω, ‖f Y - f X - D X (Y - X)‖ ≤ K * ‖Y - X‖ * ‖Y - X‖ := by
    refine closure_pairs (S := fun X Y ↦ ‖f Y - f X - D X (Y - X)‖ ≤ K * ‖Y - X‖ * ‖Y - X‖)
        ?_ fun X hX Y hY ↦ ?_
    · have c1 : Continuous fun p : ℝ² × ℝ² ↦ D p.1 (p.2 - p.1) :=
        (cD.comp continuous_fst).clm_apply (continuous_snd.sub continuous_fst)
      have c2 : Continuous fun p : ℝ² × ℝ² ↦ f p.2 - f p.1 :=
        (hf.comp continuous_snd).sub (hf.comp continuous_fst)
      have c3 : Continuous fun p : ℝ² × ℝ² ↦ K * ‖p.2 - p.1‖ * ‖p.2 - p.1‖ := by fun_prop
      exact isClosed_le (c2.sub c1).norm c3
    · rw [← eD hX]
      exact taylor_convex hΩ hd hK hL X hX Y hY
  refine ⟨D, cD, fun X hX ↦ (eD hX).symm, fun X hX ↦ ?_, ?_⟩
  · rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have h4 : ∀ᶠ Y in 𝓝[closure Ω] X, K * ‖Y - X‖ < c := by
      have : ContinuousAt (fun Y : ℝ² ↦ K * ‖Y - X‖) X := by fun_prop
      exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (by simpa using hc)))
    filter_upwards [h4, self_mem_nhdsWithin] with Y h5 hY
    exact (key X hX Y hY).trans (by gcongr)
  · refine closure_pairs (S := fun X Y ↦ ‖D X - D Y‖ ≤ K * ‖X - Y‖) ?_ fun X hX Y hY ↦ ?_
    · have c1 : Continuous fun p : ℝ² × ℝ² ↦ D p.1 - D p.2 :=
        (cD.comp continuous_fst).sub (cD.comp continuous_snd)
      exact isClosed_le c1.norm (by fun_prop)
    · rw [← eD hX, ← eD hY]
      exact hL X hX Y hY

namespace Jt

variable {g s c C K : ℝ} {L : ℝ≥0} {M : Fin 3 → ℕ} {Q t : Fin 3 → ℝ²} {ℓ : Fin 3 → ℝ}
  {σ : Fin 3 → ℕ → ℝ} {G : Fin 3 → ℕ → ℝ² → ℝ} {W : Fin 3 → ℕ → ℝ² → ℝ²}
  {Gf : ℝ² → ℝ} {Vf : ℝ² → ℝ²}

/-- The piece of a point of a side. -/
lemma Cuts.between {d : ℝ} (hC : Cuts d ℓ M σ) {i : Fin 3}
    {l : ℕ → ℝ² × ℝ} (hl : ∀ k ≤ M i + 1, 0 < ⟪(l k).1, t i⟫)
    (hσ : ∀ k ≤ M i + 1, ⟪(l k).1, Q i⟫ + σ i k * ⟪(l k).1, t i⟫ = (l k).2) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ ℓ i) : ∃ k ≤ M i, σ i k ≤ x ∧ x ≤ σ i (k + 1) ∧ (l k).2 ≤ ⟪(l k).1, Q i + x • t i⟫ ∧
    ⟪(l (k + 1)).1, Q i + x • t i⟫ ≤ (l (k + 1)).2 := by
  have ex : ∃ k ≤ M i, σ i k ≤ x ∧ x ≤ σ i (k + 1) := by
    by_contra h2
    push Not at h2
    have h3 : ∀ k ≤ M i + 1, σ i k ≤ x := fun k ↦ by
      induction k with
      | zero => intro _; rw [hC.zero]; exact h0
      | succ k ih => intro hk; exact (h2 k (by omega) (ih (by omega))).le
    have := h2 (M i) le_rfl (h3 _ (by omega))
    rw [hC.last] at this
    linarith
  obtain ⟨k, hk, k1, k2⟩ := ex
  refine ⟨k, hk, k1, k2, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, ← hσ k (by omega)]
    have := mul_le_mul_of_nonneg_right k1 (hl k (by omega)).le
    linarith
  · rw [inner_add_right, real_inner_smul_right, ← hσ (k + 1) (by omega)]
    have := mul_le_mul_of_nonneg_right k2 (hl (k + 1) (by omega)).le
    linarith

/-- **The junction and the strip** along the side `i`. The strip `(S, Sv)` is equal to the piece `k`
between the rulings `k` and `k + 1`. The derivative `D` of the scalar up to the boundary is the one
of the strip. -/
theorem Filled.side (H : Filled s c C K L M Q t σ G W Gf Vf) (hT : TriG g Q t ℓ)
    {d : ℝ} (hC : Cuts d ℓ M σ) (hs : 0 < s) {D : ℝ² → ℝ² →L[ℝ] ℝ} (cD : Continuous D)
    (hD : ∀ X ∈ closure (Om Q t), HasFDerivWithinAt Gf (D X) (closure (Om Q t)) X)
    {i : Fin 3} {l : ℕ → ℝ² × ℝ} (hl : ∀ k ≤ M i + 1, 0 < ⟪(l k).1, t i⟫)
    (hσ : ∀ k ≤ M i + 1, ⟪(l k).1, Q i⟫ + σ i k * ⟪(l k).1, t i⟫ = (l k).2)
    {r : ℝ} {S : ℝ² → ℝ} {Sv : ℝ² → ℝ²} (hS :
    ∀ k ≤ M i, ∀ X : ℝ², ‖X‖ < r → (l k).2 ≤ ⟪(l k).1, X⟫ → ⟪(l (k + 1)).1, X⟫ ≤ (l (k + 1)).2 →
    (S X = G i k X ∧ Sv X = W i k X) ∧ DifferentiableAt ℝ S X ∧ ContinuousAt (fderiv ℝ S) X)
    (hr : ∀ x, 0 ≤ x → x ≤ ℓ i → ‖Q i + x • t i‖ < r)
    {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ ℓ i) : Gf (Q i + x • t i) = S (Q i + x • t i) ∧
    Vf (Q i + x • t i) = Sv (Q i + x • t i) ∧ D (Q i + x • t i) = fderiv ℝ S (Q i + x • t i) := by
  obtain ⟨k, hk, k1, k2, -, -⟩ := hC.between hl hσ h0 h1
  have dp := hC.d_pos
  have mono : ∀ k ≤ M i + 1, 0 ≤ σ i k ∧ σ i k ≤ ℓ i := fun k hk ↦ by
    constructor
    · rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, hC.zero]
      · have := hC.lt i h hk
        rw [hC.zero] at this
        linarith
    · rcases hk.lt_or_eq with h | h
      · have := hC.lt i h le_rfl
        rw [hC.last] at this
        linarith
      · rw [h, hC.last]
  have rul : ∀ j ≤ M i + 1,
      ∀ y : ℝ, ⟪(l j).1, Q i + y • t i⟫ - (l j).2 = ⟪(l j).1, t i⟫ * (y - σ i j) := fun j hj y ↦ by
    rw [inner_add_right, real_inner_smul_right, ← hσ j hj]
    ring
  have val : ∀ y, σ i k ≤ y → y ≤ σ i (k + 1) →
      (S (Q i + y • t i) = G i k (Q i + y • t i) ∧ Sv (Q i + y • t i) = W i k (Q i + y • t i)) ∧
      DifferentiableAt ℝ S (Q i + y • t i) ∧ ContinuousAt (fderiv ℝ S) (Q i + y • t i) :=
    fun y y1 y2 ↦ by
    refine hS k hk _ (hr y ((mono k (by omega)).1.trans y1) (y2.trans (mono (k + 1) (by omega)).2))
      ?_ ?_
    · have := rul k (by omega) y
      have : 0 ≤ ⟪(l k).1, t i⟫ * (y - σ i k) := mul_nonneg (hl k (by omega)).le (by linarith)
      linarith
    · have := rul (k + 1) (by omega) y
      have : 0 ≤ ⟪(l (k + 1)).1, t i⟫ * (σ i (k + 1) - y) :=
        mul_nonneg (hl (k + 1) (by omega)).le (by linarith)
      linarith
  obtain ⟨⟨v1, v2⟩, -, v3⟩ := val x k1 k2
  obtain ⟨w1, w2⟩ := H.val i k hk x k1 k2
  refine ⟨w1.trans v1.symm, w2.trans v2.symm, ?_⟩
  -- the derivatives between the knots
  have side0 : ∀ y : ℝ, ht Q t i (Q i + y • t i) = 0 ∧ al Q t i (Q i + y • t i) = y := fun y ↦ by
    constructor
    · rw [ht, add_sub_cancel_left]
      simp [wd]
      ring
    · rw [al, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hT.nt]
      ring
  have bdry : ∀ y, 0 ≤ y → y ≤ ℓ i → Q i + y • t i ∈ closure (Om Q t) := fun y y0 y1 ↦ by
    rw [hT.closure_eq]
    exact fun j ↦ hT.side_mem y0 y1 j
  have inner : ∀ y, σ i k < y → y < σ i (k + 1) → D (Q i + y • t i) = fderiv ℝ S (Q i + y • t i) :=
    fun y y1 y2 ↦ by
    have y0 : 0 ≤ y := (mono k (by omega)).1.trans y1.le
    have y3 : y ≤ ℓ i := y2.le.trans (mono (k + 1) (by omega)).2
    obtain ⟨X, hX⟩ : ∃ X, X = Q i + y • t i := ⟨_, rfl⟩
    have hXc := bdry y y0 y3
    obtain ⟨u1, u2⟩ := side0 y
    have u3 := rul k (by omega) y
    have u4 := rul (k + 1) (by omega) y
    obtain ⟨u5, u7, -⟩ := val y y1.le y2.le
    have u6 := H.val i k hk y y1.le y2.le
    have u8 := hr y y0 y3
    have p1 : 0 < ⟪(l k).1, t i⟫ * (y - σ i k) := mul_pos (hl k (by omega)) (by linarith)
    have p2 : 0 < ⟪(l (k + 1)).1, t i⟫ * (σ i (k + 1) - y) :=
      mul_pos (hl (k + 1) (by omega)) (by linarith)
    rw [← hX] at hXc u1 u2 u3 u4 u5 u6 u7 u8 ⊢
    have uD : UniqueDiffWithinAt ℝ (Om Q t) X :=
      uniqueDiffWithinAt_convex convex_Om (by rw [isOpen_Om.interior_eq]; exact hT.exists_mem) hXc
    refine uD.eq ((hD X hXc).mono subset_closure) ?_
    have c1 : Continuous fun Z ↦ s * (al Q t i Z - σ i k) - ht Q t i Z := by
      have := ht_cont (Q := Q) (t := t) i
      unfold al
      fun_prop
    have c2 : Continuous fun Z ↦ s * (σ i (k + 1) - al Q t i Z) - ht Q t i Z := by
      have := ht_cont (Q := Q) (t := t) i
      unfold al
      fun_prop
    have c3 := ht_cont (Q := Q) (t := t) i
    have c4 : ∀ v : ℝ², Continuous fun Z : ℝ² ↦ ⟪v, Z⟫ := fun v ↦ by fun_prop
    have q1 : 0 < s * (al Q t i X - σ i k) - ht Q t i X := by
      rw [u1, u2, sub_zero]
      exact mul_pos hs (by linarith)
    have q2 : 0 < s * (σ i (k + 1) - al Q t i X) - ht Q t i X := by
      rw [u1, u2, sub_zero]
      exact mul_pos hs (by linarith)
    have ev : ∀ᶠ Z in 𝓝 X, Z ∈ Om Q t → ‖(Gf Z - S Z) - (Gf X - S X)‖ ≤ K * ht Q t i Z ^ 2 := by
      filter_upwards [c1.continuousAt.eventually (lt_mem_nhds q1),
        c2.continuousAt.eventually (lt_mem_nhds q2),
        c3.continuousAt.eventually (gt_mem_nhds (by rw [u1]; exact hs)),
        (c4 (l k).1).continuousAt.eventually (lt_mem_nhds (by linarith : (l k).2 < ⟪(l k).1, X⟫)),
        (c4 (l (k + 1)).1).continuousAt.eventually
        (gt_mem_nhds (by linarith : ⟪(l (k + 1)).1, X⟫ < (l (k + 1)).2)),
        continuous_norm.continuousAt.eventually (gt_mem_nhds u8)] with Z z1 z2 z3 z4 z5 z6 hZ
      rw [(hS k hk Z z6 z4.le z5.le).1.1, u6.1, u5.1, sub_self, sub_zero]
      exact (H.near i k hk Z hZ (by linarith) (by linarith) z3).1
    have ho : HasFDerivWithinAt (fun Z ↦ Gf Z - S Z) (0 : ℝ² →L[ℝ] ℝ) (Om Q t) X := by
      rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro a ha
      have c5 : ContinuousAt (fun Z : ℝ² ↦ |K| * ‖Z - X‖) X := by fun_prop
      filter_upwards [nhdsWithin_le_nhds ev,
        nhdsWithin_le_nhds (c5.eventually (gt_mem_nhds (by simpa using ha))), self_mem_nhdsWithin]
        with Z z1 z2 hZ
      have h5 : |ht Q t i Z| ≤ ‖Z - X‖ := by
        have h6 : ht Q t i Z = wd (t i) (Z - X) := by
          rw [← sub_zero (ht Q t i Z), ← u1]
          simp only [ht, wd, PiLp.sub_apply]
          ring
        rw [h6]
        exact wd_le (hT.nt i)
      rw [zero_apply, sub_zero]
      refine (z1 hZ).trans ?_
      calc
        K * ht Q t i Z ^ 2 ≤ |K| * |ht Q t i Z| ^ 2 := by rw [sq_abs]; gcongr; exact le_abs_self K
        _ ≤ |K| * ‖Z - X‖ ^ 2 := by gcongr
        _ = |K| * ‖Z - X‖ * ‖Z - X‖ := by ring
        _ ≤ a * ‖Z - X‖ := by gcongr
    have := ho.add u7.hasFDerivAt.hasFDerivWithinAt
    rw [zero_add] at this
    exact this.congr (fun Z _ ↦ by simp) (by simp)
  -- the knots
  have gp := hC.gap i k hk
  have lt : σ i k < σ i (k + 1) := by linarith
  have cl : x ∈ closure (Ioo (σ i k) (σ i (k + 1))) := by rw [closure_Ioo lt.ne]; exact ⟨k1, k2⟩
  have : NeBot (𝓝[Ioo (σ i k) (σ i (k + 1))] x) := mem_closure_iff_nhdsWithin_neBot.1 cl
  have cy : ContinuousAt (fun y : ℝ ↦ Q i + y • t i) x := by fun_prop
  have t1 : Tendsto (fun y : ℝ ↦ D (Q i + y • t i)) (𝓝[Ioo (σ i k) (σ i (k + 1))] x)
      (𝓝 (D (Q i + x • t i))) := (cD.continuousAt.comp cy).tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun y : ℝ ↦ fderiv ℝ S (Q i + y • t i))
      (𝓝[Ioo (σ i k) (σ i (k + 1))] x) (𝓝 (fderiv ℝ S (Q i + x • t i))) :=
    (ContinuousAt.comp (f := fun y : ℝ ↦ Q i + y • t i) v3 cy).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique t1 (t2.congr' (eventually_nhdsWithin_of_forall fun y hy ↦
    (inner y hy.1 hy.2).symm))

end Jt

end Confinement
