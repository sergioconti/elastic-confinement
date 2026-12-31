/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Poly

/-!
# The triangle between the outermost rulings

[CM], Section 7.1: the corners of the junction are the intersections of the outermost rulings of two
strips, and the knots are the intersections of the sides with the other rulings. All these points
depend continuously on the rulings.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open GFrame (J inner_two)

namespace Jt

/-- The intersection of two lines `⟪p.1, X⟫ = p.2`. -/
noncomputable def cr (p p' : ℝ² × ℝ) : ℝ² :=
  (wd p.1 p'.1)⁻¹ • !₂[p.2 * p'.1 1 - p'.2 * p.1 1, p.1 0 * p'.2 - p'.1 0 * p.2]

lemma cr_spec {p p' : ℝ² × ℝ} (h : wd p.1 p'.1 ≠ 0) :
    ⟪p.1, cr p p'⟫ = p.2 ∧ ⟪p'.1, cr p p'⟫ = p'.2 := by
  simp only [cr, inner_two, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> field_simp <;> rw [wd] <;> ring

lemma cr_unique {p p' : ℝ² × ℝ} (h : wd p.1 p'.1 ≠ 0) {X : ℝ²} (h1 : ⟪p.1, X⟫ = p.2)
    (h2 : ⟪p'.1, X⟫ = p'.2) : cr p p' = X := by
  rw [inner_two] at h1 h2
  rw [cr, inv_smul_eq_iff₀ h, ← h1, ← h2]
  ext i
  fin_cases i <;> simp [wd] <;> ring

variable {Z : Type*} [TopologicalSpace Z] {z₀ : Z}

lemma wd_contAt {f f' : Z → ℝ²} (h : ContinuousAt f z₀)
    (h' : ContinuousAt f' z₀) : ContinuousAt (fun z ↦ wd (f z) (f' z)) z₀ := by
  have c : ∀ {f : Z → ℝ²}, ContinuousAt f z₀ → ∀ j : Fin 2, ContinuousAt (fun z ↦ f z j) z₀ :=
    fun h j ↦ (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).continuous.continuousAt.comp h
  exact ((c h 0).mul (c h' 1)).sub ((c h 1).mul (c h' 0))

lemma cr_cont {f f' : Z → ℝ² × ℝ} (h : ContinuousAt f z₀) (h' : ContinuousAt f' z₀)
    (h0 : wd (f z₀).1 (f' z₀).1 ≠ 0) : ContinuousAt (fun z ↦ cr (f z) (f' z)) z₀ := by
  have c : ∀ {f : Z → ℝ² × ℝ},
      ContinuousAt f z₀ → ∀ j : Fin 2, ContinuousAt (fun z ↦ (f z).1 j) z₀ := fun h j ↦
      (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).continuous.continuousAt.comp (continuousAt_fst.comp h)
  have c2 : ∀ {f : Z → ℝ² × ℝ}, ContinuousAt f z₀ → ContinuousAt (fun z ↦ (f z).2) z₀ :=
    fun h ↦ continuousAt_snd.comp h
  have hv : ∀ {f f' : Z → ℝ}, ContinuousAt f z₀ → ContinuousAt f' z₀ →
      ContinuousAt (fun z ↦ (!₂[f z, f' z] : ℝ²)) z₀ := fun hf hf' ↦ by
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.2 (Fin.forall_fin_two.2 ⟨hf, hf'⟩))
  exact ((wd_contAt (continuousAt_fst.comp h) (continuousAt_fst.comp h')).inv₀ h0).smul
    (hv (((c2 h).mul (c h' 1)).sub ((c2 h').mul (c h 1)))
    (((c h 0).mul (c2 h')).sub ((c h' 0).mul (c2 h))))

/-- The knots of a chain with the pieces `0, …, M`. -/
noncomputable def kn (M k : ℕ) : ℝ := if k = 0 then 0 else if k ≤ M then k - 1 / 2 else M

lemma kn_zero (M : ℕ) : kn M 0 = 0 := by simp [kn]
lemma kn_last (M : ℕ) : kn M (M + 1) = M := by simp [kn]

lemma kn_spec {M k : ℕ} (hM : 1 ≤ M) (hk : k ≤ M) : |kn M k - k| ≤ 1 / 2 ∧
    |kn M (k + 1) - k| ≤ 1 / 2 ∧ kn M k + 1 / 2 ≤ kn M (k + 1) ∧ 0 ≤ kn M k ∧ kn M (k + 1) ≤ M := by
  have h0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have e1 : kn M k = 0 ∧ k = 0 ∨ kn M k = k - 1 / 2 ∧ 1 ≤ (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact .inl ⟨by rw [h, kn_zero], h⟩
    · exact .inr ⟨by rw [kn, ite_eq_right (by omega), ite_eq_left hk], by exact_mod_cast h⟩
  have e2 : kn M (k + 1) = k + 1 / 2 ∧ (k : ℝ) + 1 ≤ M ∨ kn M (k + 1) = k ∧ k = M := by
    rcases hk.lt_or_eq with h | h
    · refine .inl ⟨?_, by exact_mod_cast h⟩
      rw [kn, ite_eq_right (by omega), ite_eq_left (by omega)]
      push_cast
      ring
    · exact .inr ⟨by rw [h, kn_last], h⟩
  rcases e1 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases e2 with ⟨e2, h2⟩ | ⟨e2, h2⟩
  · rw [e1, e2, h1]
    push_cast
    refine ⟨by norm_num, by norm_num [abs_le], by norm_num, le_rfl, by linarith⟩
  · omega
  · rw [e1, e2]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · rw [e1, e2]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, by rw [h2]⟩

section

variable (M : Fin 3 → ℕ) (l : Fin 3 → ℕ → Z → ℝ² × ℝ)

/-- The corners of the junction, the tangents to the sides, their lengths, and the positions of the
knots. -/
noncomputable def cQ (z : Z) (i : Fin 3) : ℝ² := cr (l i 0 z) (l (i + 2) (M (i + 2) + 1) z)
noncomputable def cl (z : Z) (i : Fin 3) : ℝ := ‖cQ M l z (i + 1) - cQ M l z i‖
noncomputable def ct (z : Z) (i : Fin 3) : ℝ² := (cl M l z i)⁻¹ • (cQ M l z (i + 1) - cQ M l z i)
noncomputable def cσ (z : Z) (i : Fin 3) (k : ℕ) : ℝ :=
  ((l i k z).2 - ⟪(l i k z).1, cQ M l z i⟫) / ⟪(l i k z).1, ct M l z i⟫

end

variable {M : Fin 3 → ℕ} {l : Fin 3 → ℕ → Z → ℝ² × ℝ} {g : ℝ} {a : Fin 3 → ℝ} {P τ : Fin 3 → ℝ²}

/-- The rulings are continuous at the reference configuration, where they are orthogonal to the
sides. -/
structure LinesOK (g : ℝ) (M : Fin 3 → ℕ) (a : Fin 3 → ℝ) (P τ : Fin 3 → ℝ²)
    (l : Fin 3 → ℕ → Z → ℝ² × ℝ) (z₀ : Z) : Prop where
  tri : TriG g P τ fun i ↦ M i * a i
  one_le : ∀ i, 1 ≤ M i
  a_ge : ∀ i, 1 / 2 ≤ a i
  mid : ∀ i, ⟪τ i, P i⟫ = -(M i * a i / 2)
  cont : ∀ i, ∀ k ≤ M i + 1, ContinuousAt (l i k) z₀
  val : ∀ i, ∀ k ≤ M i + 1, l i k z₀ = (τ i, a i * (kn (M i) k - M i / 2))

variable (H : LinesOK g M a P τ l z₀)

include H

lemma cQ_at (i : Fin 3) : ContinuousAt (fun z ↦ cQ M l z i) z₀ ∧ cQ M l z₀ i = P i ∧
    ContinuousAt (fun z ↦ wd (l i 0 z).1 (l (i + 2) (M (i + 2) + 1) z).1) z₀ ∧
    wd (l i 0 z₀).1 (l (i + 2) (M (i + 2) + 1) z₀).1 ≠ 0 := by
  have h0 := H.val i 0 (by omega)
  have h1 := H.val (i + 2) (M (i + 2) + 1) le_rfl
  have g0 := H.tri.g_pos
  have hw : wd (l i 0 z₀).1 (l (i + 2) (M (i + 2) + 1) z₀).1 ≠ 0 := by
    rw [h0, h1]
    have : wd (τ i) (τ (i + 2)) = -wd (τ (i + 2)) (τ i) := by simp [wd]; ring
    simp only
    rw [this]
    have h := H.tri.turn' i
    exact ne_of_lt (by linarith)
  have c0 := H.cont i 0 (by omega)
  have c1 := H.cont (i + 2) (M (i + 2) + 1) le_rfl
  refine ⟨cr_cont c0 c1 hw, cr_unique hw ?_ ?_,
    wd_contAt (continuousAt_fst.comp c0) (continuousAt_fst.comp c1), hw⟩
  · rw [h0, kn_zero]
    simp only
    rw [H.mid]
    ring
  · rw [h1, kn_last]
    simp only
    have := H.tri.step (i + 2)
    rw [(cyc i).1] at this
    rw [this, inner_add_right, H.mid, real_inner_smul_right, real_inner_self_eq_norm_sq, H.tri.nt]
    ring

lemma cl_at (i : Fin 3) : ContinuousAt (fun z ↦ cl M l z i) z₀ ∧ cl M l z₀ i = M i * a i := by
  refine ⟨((cQ_at H (i + 1)).1.sub (cQ_at H i).1).norm, ?_⟩
  rw [cl, (cQ_at H (i + 1)).2.1, (cQ_at H i).2.1, H.tri.step, add_sub_cancel_left, norm_smul,
    H.tri.nt, mul_one, Real.norm_of_nonneg (H.tri.pos i).le]

lemma ct_at (i : Fin 3) : ContinuousAt (fun z ↦ ct M l z i) z₀ ∧ ct M l z₀ i = τ i := by
  have p := H.tri.pos i
  refine ⟨((cl_at H i).1.inv₀ (by rw [(cl_at H i).2]; exact p.ne')).smul
    ((cQ_at H (i + 1)).1.sub (cQ_at H i).1), ?_⟩
  rw [ct, (cl_at H i).2, (cQ_at H (i + 1)).2.1, (cQ_at H i).2.1, H.tri.step, add_sub_cancel_left,
    inv_smul_smul₀ p.ne']

lemma cσ_at (i : Fin 3) {k : ℕ} (hk : k ≤ M i + 1) :
    ContinuousAt (fun z ↦ cσ M l z i k) z₀ ∧ cσ M l z₀ i k = a i * kn (M i) k ∧
    ContinuousAt (fun z ↦ ⟪(l i k z).1, ct M l z i⟫) z₀ ∧ ⟪(l i k z₀).1, ct M l z₀ i⟫ = 1 := by
  have c0 := H.cont i k hk
  have h0 := H.val i k hk
  have c1 : ContinuousAt (fun z ↦ (l i k z).1) z₀ := continuousAt_fst.comp c0
  have c2 := c1.inner (𝕜 := ℝ) (ct_at H i).1
  have e2 : ⟪(l i k z₀).1, ct M l z₀ i⟫ = 1 := by
    rw [h0, (ct_at H i).2, real_inner_self_eq_norm_sq, H.tri.nt, one_pow]
  refine ⟨((continuousAt_snd.comp c0).sub (c1.inner (𝕜 := ℝ) (cQ_at H i).1)).div
      c2 (by rw [e2]; exact one_ne_zero), ?_, c2, e2⟩
  rw [cσ, e2, div_one, (cQ_at H i).2.1, h0]
  simp only
  rw [H.mid]
  ring

/-- **The junction is a triangle, and the knots are ordered.** -/
theorem lines_tri : ∀ᶠ z in 𝓝 z₀, TriG (g / 2) (cQ M l z) (ct M l z) (cl M l z) ∧
    Cuts (1 / 8) (cl M l z) M (cσ M l z) ∧ (∀ i, ∀ k ≤ M i + 1, 0 < ⟪(l i k z).1, ct M l z i⟫) ∧
    ∀ i, ⟪(l i 0 z).1, cQ M l z i⟫ = (l i 0 z).2 ∧
    ⟪(l (i + 2) (M (i + 2) + 1) z).1, cQ M l z i⟫ = (l (i + 2) (M (i + 2) + 1) z).2 := by
  have g0 := H.tri.g_pos
  have e1 : ∀ᶠ z in 𝓝 z₀, ∀ i, 0 < cl M l z i := eventually_all.2 fun i ↦
    (cl_at H i).1.eventually (lt_mem_nhds (by simp only; rw [(cl_at H i).2]; exact H.tri.pos i))
  have e2 : ∀ᶠ z in 𝓝 z₀, ∀ i, g / 2 < wd (ct M l z i) (ct M l z (i + 1)) := eventually_all.2
      fun i ↦ (wd_contAt (ct_at H i).1 (ct_at H (i + 1)).1).eventually (lt_mem_nhds (by
      simp only
      rw [(ct_at H i).2, (ct_at H (i + 1)).2]
      linarith [H.tri.turn i]))
  have e3 : ∀ᶠ z in 𝓝 z₀, ∀ i, wd (l i 0 z).1 (l (i + 2) (M (i + 2) + 1) z).1 ≠ 0 :=
    eventually_all.2 fun i ↦ (cQ_at H i).2.2.1.eventually_ne (cQ_at H i).2.2.2
  have e4 : ∀ᶠ z in 𝓝 z₀, ∀ i, ∀ k ∈ Finset.range (M i + 2), 0 < ⟪(l i k z).1, ct M l z i⟫ :=
    eventually_all.2 fun i ↦ (Finset.eventually_all _).2 fun k hk ↦ by
      have h := cσ_at H i (k := k) (by have := Finset.mem_range.1 hk; omega)
      exact h.2.2.1.eventually (lt_mem_nhds (by simp only; rw [h.2.2.2]; exact one_pos))
  have e5 :
      ∀ᶠ z in 𝓝 z₀, ∀ i, ∀ k ∈ Finset.range (M i + 1), cσ M l z i k + 1 / 8 < cσ M l z i (k + 1) :=
    eventually_all.2 fun i ↦ (Finset.eventually_all _).2 fun k hk ↦ by
      have hk' := Finset.mem_range.1 hk
      have h := cσ_at H i (k := k) (by omega)
      have h' := cσ_at H i (k := k + 1) (by omega)
      have h2 := (kn_spec (H.one_le i) (k := k) (by omega)).2.2.1
      have h3 := H.a_ge i
      refine (h.1.add_const (1 / 8)).eventually_lt h'.1 ?_
      rw [h.2.1, h'.2.1]
      have : a i * (kn (M i) k + 1 / 2) ≤ a i * kn (M i) (k + 1) := by gcongr
      linarith
  filter_upwards [e1, e2, e3, e4, e5] with z e1 e2 e3 e4 e5
  have hQ := fun i ↦ cr_spec (e3 i)
  have st : ∀ i, cQ M l z (i + 1) = cQ M l z i + cl M l z i • ct M l z i := fun i ↦ by
    rw [ct, smul_inv_smul₀ (e1 i).ne', add_sub_cancel]
  refine ⟨⟨by positivity, fun i ↦ ?_, e1, st, fun i ↦ (e2 i).le⟩,
    ⟨by norm_num, fun i ↦ ?_, fun i ↦ ?_, fun i k hk ↦ ?_⟩, fun i k hk ↦ ?_, hQ⟩
  · rw [ct, norm_smul, norm_inv, Real.norm_of_nonneg (e1 i).le]
    exact inv_mul_cancel₀ (e1 i).ne'
  · have h1 : ⟪(l i 0 z).1, cQ M l z i⟫ = (l i 0 z).2 := (hQ i).1
    rw [cσ, h1, sub_self, zero_div]
  · have h1 : ⟪(l i (M i + 1) z).1, cQ M l z (i + 1)⟫ = (l i (M i + 1) z).2 := by
      have h2 : ⟪(l (i + 1 + 2) (M (i + 1 + 2) + 1) z).1, cQ M l z (i + 1)⟫ =
          (l (i + 1 + 2) (M (i + 1 + 2) + 1) z).2 := (hQ (i + 1)).2
      have h3 : ∀ j, j = i → ⟪(l j (M j + 1) z).1, cQ M l z (i + 1)⟫ = (l j (M j + 1) z).2 →
          ⟪(l i (M i + 1) z).1, cQ M l z (i + 1)⟫ = (l i (M i + 1) z).2 :=
        fun j hj h ↦ by rwa [hj] at h
      exact h3 _ (cyc i).2.1 h2
    rw [cσ, ← h1, ← inner_sub_right, st, add_sub_cancel_left, real_inner_smul_right]
    exact mul_div_cancel_right₀ _ (e4 i _ (Finset.mem_range.2 (by omega))).ne'
  · exact (e5 i k (Finset.mem_range.2 (by omega))).le
  · exact e4 i k (Finset.mem_range.2 (by omega))

end Jt

end Confinement
