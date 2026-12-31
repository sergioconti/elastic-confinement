/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.OuterMesh
import Confinement.Regions.Side

/-!
# The regions for the strips of the mesh

We choose one orientation of every edge, and define the two outermost rulings of all darts. By
`edge_ok` they satisfy `Rulings`, hence `Lines` (`mesh_lines`). So the results on covering and
disjointness hold for the strips of the mesh, with corners which are the intersections of the
outermost rulings of adjacent edges.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Dyadic.Dart

variable {δ Cδ a₀ κ K B : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region} {N : ℕ} {x : Key × ℕ → ℝ}
  {Y : Coord R.β R.A a₀} {G : ℝ² → ℝ} {Z : ℝ² → ℝ²} {g : Fc R.β R.A a₀ → ℝ²}
  {A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²}

/-- An orientation of the edges. It depends only on the direction of the edge, so it is invariant
under translations. -/
theorem exists_orientation (M : MeshOK κ K N x Y) : ∃ b : Dart N x Y → Bool,
    (∀ h, b (h.op M) = !b h) ∧ ∀ h h' : Dart N x Y, h.vec = h'.vec → b h = b h' := by
  classical
  refine ⟨fun h ↦ decide (0 < h.vec 0 ∨ (h.vec 0 = 0 ∧ 0 < h.vec 1)), fun h ↦ ?_,
    fun h h' e ↦ by simp only [e]⟩
  obtain ⟨o1, o2, -⟩ := h.op_spec M
  have e : (h.op M).vec = -h.vec := by rw [vec, vec, o1, o2, neg_sub]
  have hne : ¬(h.vec 0 = 0 ∧ h.vec 1 = 0) := fun ⟨h0, h1⟩ ↦ by
    have : h.vec = 0 := by
      ext i
      revert i
      exact Fin.forall_fin_two.2 ⟨h0, h1⟩
    exact (norm_pos_iff.1 (h.dir_spec M).1) this
  dsimp only
  rw [e, ← decide_not, decide_eq_decide]
  simp only [PiLp.neg_apply]
  rcases lt_trichotomy (h.vec 0) 0 with h0 | h0 | h0
  · simp [h0, h0.ne, h0.le]
  · rcases lt_trichotomy (h.vec 1) 0 with h1 | h1 | h1
    · simp [h0, h1, h1.le]
    · exact absurd ⟨h0, h1⟩ hne
    · simp [h0, h1, h1.le]
  · simp [h0, h0.ne', h0.le]

section

variable (M : MeshOK κ K N x Y) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²) (r : ℝ)
  (m s : Dart N x Y → ℝ) (K₀ : ℝ) (b : Dart N x Y → Bool)

/-- The normals of the two outermost rulings of the strip in the triangle of `h`, on the sides of
the first and of the second site. -/
noncomputable def ra (h : Dart N x Y) : ℝ² :=
  bif b h then nA M F V g r m s h 1 else -nB M F V g r m s (h.op M) (-1)
noncomputable def rb (h : Dart N x Y) : ℝ² :=
  bif b h then nB M F V g r m s h 1 else -nA M F V g r m s (h.op M) (-1)

/-- The two outermost rulings. The strip is the set `lb ≤ 0 ≤ la`. -/
noncomputable def ga (h : Dart N x Y) (z : ℝ²) : ℝ :=
  bif b h then fA M F V g r m s K₀ h 1 z else -fB M F V g r m s K₀ (h.op M) (-1) z
noncomputable def gb (h : Dart N x Y) (z : ℝ²) : ℝ :=
  bif b h then fB M F V g r m s K₀ h 1 z else -fA M F V g r m s K₀ (h.op M) (-1) z

variable {M F V g r m s K₀ b}

lemma fA_sub (e : Dart N x Y) (ν : ℝ) (z w : ℝ²) :
    fA M F V g r m s K₀ e ν z = ⟪nA M F V g r m s e ν, z - w⟫ + fA M F V g r m s K₀ e ν w := by
  rw [fA, fA, ← add_assoc, ← inner_add_right, sub_add_sub_cancel]

lemma fB_sub (e : Dart N x Y) (ν : ℝ) (z w : ℝ²) :
    fB M F V g r m s K₀ e ν z = ⟪nB M F V g r m s e ν, z - w⟫ + fB M F V g r m s K₀ e ν w := by
  simp only [fB]
  rw [← add_sub_assoc, ← inner_add_right, sub_add_sub_cancel]

lemma ga_sub (h : Dart N x Y) (z w : ℝ²) :
    ga M F V g r m s K₀ b h z = ⟪ra M F V g r m s b h, z - w⟫ + ga M F V g r m s K₀ b h w := by
  rw [ga, ga, ra]
  cases b h
  · simp only [Bool.cond_false]
    rw [fB_sub _ _ z w, inner_neg_left]
    ring
  · exact fA_sub _ _ z w

lemma gb_sub (h : Dart N x Y) (z w : ℝ²) :
    gb M F V g r m s K₀ b h z = ⟪rb M F V g r m s b h, z - w⟫ + gb M F V g r m s K₀ b h w := by
  rw [gb, gb, rb]
  cases b h
  · simp only [Bool.cond_false]
    rw [fA_sub _ _ z w, inner_neg_left]
    ring
  · exact fB_sub _ _ z w

/-- For artificial edges the rulings are the same on both sides. -/
lemma f_art {e : Dart N x Y} (he : (e.op M).q = e.q) (z : ℝ²) : fA M F V g r m s K₀ e (-1) z =
    fA M F V g r m s K₀ e 1 z ∧ fB M F V g r m s K₀ e (-1) z = fB M F V g r m s K₀ e 1 z := by
  have h0 : dd M g r e = 0 := by
    rw [dd, jmp, he, sub_self, inner_zero_right, zero_div, mul_zero, zero_div]
  constructor
  · simp only [fA, nA, mm, h0, mul_zero]
  · simp only [fB, nB, mB, Lift.mR, h0, mul_zero, zero_mul]

/-- **The outermost rulings of the mesh satisfy `Rulings`.** -/
theorem rulings_of_edge {T ε : ℝ} {P : Dart N x Y → ℝ²}
    (hb : ∀ h, b (h.op M) = !b h) (hT : 0 ≤ T) (hε : 0 ≤ ε) {σ : ℝ} (hσ : 0 < σ)
    (tri' : ∀ h, P h.nxt = P h) (small : ∀ h, ‖P h‖ ≤ T * ε * h.len)
    (H : ∀ e h ν, Side M e h ν → EdgeOK M F V g r m s K₀ T ε σ P e h ν) :
    Rulings M (K * T * ε + σ) σ (fun h ↦ h.z + P h) (ra M F V g r m s b)
    (rb M F V g r m s b) (fun h ↦ -ga M F V g r m s K₀ b h (h.z + P h))
    (fun h ↦ -gb M F V g r m s K₀ b h (h.z + P h)) := by
  have hK := M.one_le
  have hTε : 0 ≤ T * ε := by positivity
  have hη : T * ε ≤ K * T * ε + σ := by
    have : T * ε ≤ K * (T * ε) := le_mul_of_one_le_left hTε hK
    linarith
  have S₁ : ∀ h : Dart N x Y, Side M h h 1 := fun h ↦ .inl ⟨rfl, rfl⟩
  have S₂ : ∀ h : Dart N x Y, Side M (h.op M) h (-1) := fun h ↦ .inr ⟨rfl, (op_op M h).symm⟩
  have ov : ∀ h : Dart N x Y, (h.op M).vec = -h.vec := fun h ↦ by
    obtain ⟨o1, o2, -⟩ := h.op_spec M
    rw [vec, vec, o1, o2, neg_sub]
  have od : ∀ h : Dart N x Y, (h.op M).dir = -h.dir :=
    fun h ↦ by rw [dir, dir, ov, norm_neg, smul_neg]
  have size : ∀ h : Dart N x Y, T * ε * σ * ‖h.vec‖ ≤ (K * T * ε + σ) * σ * h.len := fun h ↦ by
    have hl := h.len_pos
    calc _ ≤ T * ε * σ * (K * h.len) := by gcongr; exact h.edge_le M
      _ = K * T * ε * σ * h.len := by ring
      _ ≤ _ := by gcongr; linarith
  have flip : ∀ p q : ℝ², ‖-p - q‖ = ‖p - -q‖ := fun p q ↦ by rw [← norm_neg]; congr 1; abel
  refine ⟨by positivity, hσ, by linarith [mul_nonneg (by linarith : 0 ≤ K) hTε], fun h ↦ ?_,
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h z hz h1 ↦ ?_, fun h hq z ↦ ?_⟩
  · rw [tri']
    rfl
  · have hl := h.len_pos
    rw [add_sub_cancel_left]
    exact (small h).trans (by gcongr)
  · refine le_trans ?_ hη
    rw [ra]
    cases b h
    · rw [Bool.cond_false, flip, ← od]
      exact (H _ _ _ (S₂ h)).nB
    · exact (H _ _ _ (S₁ h)).nA
  · refine le_trans ?_ hη
    rw [rb]
    cases b h
    · rw [Bool.cond_false, flip, ← od]
      exact (H _ _ _ (S₂ h)).nA
    · exact (H _ _ _ (S₁ h)).nB
  · refine le_trans ?_ (size h)
    rw [ga]
    cases b h
    · rw [Bool.cond_false, neg_neg]
      have := (H _ _ _ (S₂ h)).fB
      rwa [ov, norm_neg] at this
    · rw [Bool.cond_true, neg_add_eq_sub, abs_sub_comm]
      exact (H _ _ _ (S₁ h)).fA
  · refine le_trans ?_ (size h)
    rw [gb]
    cases b h
    · rw [Bool.cond_false, neg_neg]
      have := (H _ _ _ (S₂ h)).fA
      rwa [ov, norm_neg] at this
    · rw [Bool.cond_true, ← abs_neg]
      convert (H _ _ _ (S₁ h)).fB using 2
      ring
  · have e1 := ga_sub (M := M) (F := F) (V := V) (g := g) (r := r) (m := m) (s := s) (K₀ := K₀)
        (b := b) h z (h.z + P h)
    have e2 := gb_sub (M := M) (F := F) (V := V) (g := g) (r := r) (m := m) (s := s) (K₀ := K₀)
        (b := b) h z (h.z + P h)
    have h2 : 0 ≤ gb M F V g r m s K₀ b h z := by linarith
    suffices 0 < ga M F V g r m s K₀ b h z by linarith
    rw [ga]
    rw [gb] at h2
    revert h2
    cases b h
    · simp only [Bool.cond_false]
      intro h2
      by_contra! h3
      have := (H _ _ _ (S₂ h)).sep z hz (by linarith)
      linarith
    · exact (H _ _ _ (S₁ h)).sep z hz
  · have e1 := ga_sub (M := M) (F := F) (V := V) (g := g) (r := r) (m := m) (s := s) (K₀ := K₀)
        (b := b) (h.op M) z ((h.op M).z + P (h.op M))
    have e2 := gb_sub (M := M) (F := F) (V := V) (g := g) (r := r) (m := m) (s := s) (K₀ := K₀)
        (b := b) h z (h.z + P h)
    suffices ga M F V g r m s K₀ b (h.op M) z = -gb M F V g r m s K₀ b h z by linarith
    rw [ga, gb, hb]
    cases b h
    · simp only [Bool.not_false, Bool.cond_true, Bool.cond_false, neg_neg]
      exact (f_art (op_q M hq) z).1.symm
    · simp only [Bool.not_true, Bool.cond_true, Bool.cond_false]
      rw [op_op, (f_art hq z).2]

end

/-- **[CM], Section 7.2, for the strips of the mesh.** If `δ + a₀` and the width of the strips are
small, then the outermost rulings of the strips define corners `Q` which satisfy `Lines` and
`Small`. So the junctions, the corridors and the cells cover every affine triangle, and they meet
only along their sides. -/
theorem mesh_lines (κ K B C : ℝ) (hκ : 0 < κ) (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 0 < C) : ∃ T : ℝ,
    0 < T ∧ ∀ (δ Cδ a₀ K₀ r : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) (N : ℕ) (x : Key × ℕ → ℝ)
    (Y : Coord R.β R.A a₀) (G : ℝ² → ℝ) (Z : ℝ² → ℝ²) (g : Fc R.β R.A a₀ → ℝ²)
    (A : Fc R.β R.A a₀ → ℝ² →L[ℝ] ℝ²) (M : MeshOK κ K N x Y) (P : Dart N x Y → ℝ²)
    (m s : Dart N x Y → ℝ), Good δ Cδ a₀ F V R → ScalarOK B a₀ F R Y G g → (∀ q,
    ∀ z ∈ tri (Y.S q), Z z = V (Y.S q 0) + A q (z - Y.S q 0)) → (∀ q d, ⟪A q d, d⟫ = ⟪g q, d⟫ ^ 2) →
    0 ≤ r → r < 1 → Junctions M F V G g r (C * (δ + a₀)) P m s → 1 ≤ K₀ → 6 * K₀ * (1 - r ^ 2) ≤ 1 →
    T * (δ + a₀ + Unit.W K₀ (1 - r ^ 2)) ≤ 1 → ∀ b : Dart N x Y → Bool, (∀ h, b (h.op M) = !b h) →
    ∃ (ε : ℝ) (Q t : Dart N x Y → ℝ²) (L : Dart N x Y → ℝ), Lines M ε Q t (ra M F V g r m s b)
    (rb M F V g r m s b) L ∧ Small κ K ε ∧ (∀ h, la Q (ra M F V g r m s b) h = ga M F V g r m s K₀
    b h) ∧ (∀ h, lb Q (rb M F V g r m s b) h = gb M F V g r m s K₀ b h) ∧ Q = rQ (fun h ↦ h.z + P h)
    (ra M F V g r m s b) (rb M F V g r m s b) (fun h ↦ -ga M F V g r m s K₀ b h (h.z + P h))
    (fun h ↦ -gb M F V g r m s K₀ b h (h.z + P h)) ∧ t = rt Q := by
  obtain ⟨T₁, T0, T1, HT⟩ := edge_ok κ K B C hκ hK hB hC
  obtain ⟨ε₀, hε₀, HS⟩ := exists_small hκ hK
  have g0 : 0 < gA κ K := by rw [gA]; positivity
  have c0 : 0 < rC₁ κ K := by rw [rC₁]; positivity
  have c1 : 0 < rC κ K := by rw [rC]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 6 / gA κ K + 2 * rC κ K + rC κ K / ε₀ := ⟨_, rfl⟩
  have d1 : 0 < 6 / gA κ K := by positivity
  have d2 : 0 < rC κ K / ε₀ := by positivity
  have D0 : 0 < D := by rw [hD]; positivity
  refine ⟨T₁ + D * (K * T₁ + 1), by positivity, ?_⟩
  intro δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hr0 hr1 Ju hK₁ hK₂ hT b hb
  obtain ⟨ε0, -⟩ := sum_pos hG S M
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  obtain ⟨-, -, -, -, -, -, hσ, -⟩ := Unit.spec (by linarith : 0 < K₀) hτ 0
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ + a₀ := ⟨_, rfl⟩
  obtain ⟨σ, hσ'⟩ : ∃ σ, σ = Unit.W K₀ (1 - r ^ 2) := ⟨_, rfl⟩
  rw [← hσ'] at hσ hT
  rw [← hε] at ε0 hT
  have p1 : 0 < K * T₁ := by positivity
  have h1 : T₁ * ε ≤ 1 := by
    refine le_trans ?_ hT
    have : 0 < D * (K * T₁ + 1) := by positivity
    gcongr <;> linarith
  obtain ⟨η, hη⟩ : ∃ η, η = K * T₁ * ε + σ := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have h2 : D * η ≤ 1 := by
    refine le_trans ?_ hT
    calc D * η ≤ D * ((K * T₁ + 1) * (ε + σ)) := by
          gcongr
          rw [hη]
          linarith [mul_pos p1 hσ]
      _ = D * (K * T₁ + 1) * (ε + σ) := by ring
      _ ≤ _ := by gcongr; linarith
  have key : ∀ q, q ≤ D → q * η ≤ 1 := fun q hq ↦ (mul_le_mul_of_nonneg_right hq η0.le).trans h2
  have e1 : 6 * η ≤ gA κ K := by
    have := key (6 / gA κ K) (by linarith)
    rwa [div_mul_eq_mul_div, div_le_one g0] at this
  have e2 : rC κ K * η ≤ 1 / 2 := by linarith [key (2 * rC κ K) (by linarith)]
  have e3 : rC κ K * η ≤ ε₀ := by
    have := key (rC κ K / ε₀) (by linarith)
    rwa [div_mul_eq_mul_div, div_le_one hε₀] at this
  have E := HT δ Cδ a₀ K₀ r F V R N x Y G Z g A M P m s hG S hZ hA hr0 hr1 Ju (hε ▸ h1) hK₁ hK₂
  rw [← hε, ← hσ'] at E
  have H := rulings_of_edge (b := b) hb T0.le ε0.le hσ Ju.tri (fun h ↦ ((Ju.small h).1).trans (by
    have := h.len_pos
    rw [← hε]
    gcongr)) E
  rw [← hη] at H
  obtain ⟨Q, t, L, h3, h4, h5, h6, h7⟩ := H.lines e1 e2
  refine ⟨_, Q, t, L, h3, HS _ e3, fun h ↦ ?_, fun h ↦ ?_, h6, h7⟩
  · ext z
    rw [h4, ga_sub h z (h.z + P h)]
    ring
  · ext z
    rw [h5, gb_sub h z (h.z + P h)]
    ring

end Dyadic.Dart

end Confinement
