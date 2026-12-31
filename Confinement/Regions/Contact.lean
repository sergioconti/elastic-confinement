/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Ends
import Confinement.Strips.SidedLines

/-!
# First-order contact along lines

[CM], Section 7.2, "Coverage and traces". Two pairs which agree on one side of a line, close to a
point of the line, agree to first order at this point (`first_half`). The parts of a strip before
and after the outermost rulings are half planes, also in the original coordinates (`Sided.left_iff`,
`Sided.right_iff`).
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Jt

/-- A half plane contains a wedge at the points of its boundary, in any neighborhood. -/
lemma wedge_line {n X : ℝ²} (hn : n ≠ 0) {f : ℝ² → ℝ} (hf : ∀ z w, f z = ⟪n, z - w⟫ + f w)
    (hX : f X ≤ 0) {O : Set ℝ²} (hO : O ∈ 𝓝 X) : ∃ S, Wedge X S ∧ S ⊆ O ∧ ∀ z ∈ S, f z < 0 := by
  obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhds_iff.1 hO
  have fc : Continuous f := by
    have : f = fun z ↦ ⟪n, z - X⟫ + f X := funext fun z ↦ hf z X
    rw [this]
    fun_prop
  have ho : IsOpen ({z | f z < 0} ∩ ball X ρ) := (isOpen_lt fc continuous_const).inter isOpen_ball
  have n0 : 0 < ‖n‖ := norm_pos_iff.2 hn
  have hcl : X ∈ closure ({z | f z < 0} ∩ ball X ρ) := by
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨t, ht⟩ : ∃ t, t = min ε ρ / (2 * ‖n‖) := ⟨_, rfl⟩
    have t0 : 0 < t := by
      rw [ht]
      have := lt_min hε hρ
      positivity
    have t1 : ‖t • n‖ = min ε ρ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg t0.le, ht]
      field_simp
    have t2 : dist X (X - t • n) = min ε ρ / 2 := by rw [dist_eq_norm, sub_sub_cancel, t1]
    have t3 := lt_min hε hρ
    refine ⟨X - t • n, ⟨?_, ?_⟩, ?_⟩
    · change f (X - t • n) < 0
      rw [hf _ X, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have : 0 < t * ‖n‖ ^ 2 := by positivity
      linarith
    · rw [mem_ball, dist_comm, t2]
      linarith [min_le_right ε ρ]
    · rw [t2]
      linarith [min_le_left ε ρ]
  refine ⟨_, ⟨?_, ?_, hcl⟩, inter_subset_right.trans h1, fun z hz ↦ hz.1⟩
  · refine Convex.inter (fun z hz w hw a b ha hb hab ↦ ?_) (convex_ball X ρ)
    change f (a • z + b • w) < 0
    have h2 : f (a • z + b • w) = a * f z + b * f w := by
      rw [hf _ X, hf z X, hf w X, show a • z + b • w - X = a • (z - X) + b • (w - X) by
        have : X = a • X + b • X := by rw [← add_smul, hab, one_smul]
        rw [smul_sub, smul_sub]
        nth_rw 1 [this]
        abel, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linear_combination -(f X) * hab
    rw [h2]
    have hz' : f z < 0 := hz
    have hw' : f w < 0 := hw
    rcases ha.lt_or_eq with h | h
    · nlinarith [mul_pos h (neg_pos.2 hz'), mul_nonneg hb (neg_pos.2 hw').le]
    · have : b = 1 := by linarith
      rw [← h, this]
      linarith
  · rw [ho.interior_eq]
    exact closure_nonempty_iff.1 ⟨X, hcl⟩

/-- **Contact of two pairs**: the scalars agree to first order, and the vectors have the same value.
-/
def Agr (g : ℝ² → ℝ) (w : ℝ² → ℝ²) (p : ℝ² → ℝ) (u : ℝ² → ℝ²) (X : ℝ²) : Prop :=
  g X = p X ∧ w X = u X ∧ fderiv ℝ g X = fderiv ℝ p X

lemma Agr.trans {g p f : ℝ² → ℝ} {w u v : ℝ² → ℝ²} {X : ℝ²} (h : Agr g w p u X)
    (h' : Agr p u f v X) : Agr g w f v X := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

lemma Agr.symm {g p : ℝ² → ℝ} {w u : ℝ² → ℝ²} {X : ℝ²} (h : Agr g w p u X) : Agr p u g w X :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- The scalar is differentiable and the vector is continuous. -/
def Dif (g : ℝ² → ℝ) (w : ℝ² → ℝ²) (X : ℝ²) : Prop := DifferentiableAt ℝ g X ∧ ContinuousAt w X

variable {g p : ℝ² → ℝ} {w u : ℝ² → ℝ²} {X : ℝ²}

/-- Pairs which agree in a neighborhood. -/
lemma first_near (h : ∀ᶠ z in 𝓝 X, g z = p z ∧ w z = u z) : Agr g w p u X := by
  have h1 : g =ᶠ[𝓝 X] p := h.mono fun _ hz ↦ hz.1
  exact ⟨h.self_of_nhds.1, h.self_of_nhds.2, h1.fderiv_eq⟩

lemma first_wedge {S : Set ℝ²} (hS : Wedge X S) (h : ∀ z ∈ S, g z = p z ∧ w z = u z)
    (h1 : Dif g w X) (h2 : Dif p u X) : Agr g w p u X := by
  obtain ⟨a1, a2⟩ := agree hS.1 hS.2.1 hS.2.2 (fun z hz ↦ (h z hz).1) h1.1 h2.1
  refine ⟨a1, ?_, a2⟩
  have : NeBot (𝓝[S] X) := mem_closure_iff_nhdsWithin_neBot.1 hS.2.2
  refine tendsto_nhds_unique (l := 𝓝[S] X) (h1.2.tendsto.mono_left nhdsWithin_le_nhds) ?_
  exact (h2.2.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun y hy ↦ (h y hy).2.symm)

/-- **Contact along a line.** -/
theorem first_half {n : ℝ²} (hn : n ≠ 0) {f : ℝ² → ℝ} (hf : ∀ z w, f z = ⟪n, z - w⟫ + f w)
    (hX : f X ≤ 0) (h : ∀ᶠ z in 𝓝 X, f z ≤ 0 → g z = p z ∧ w z = u z)
    (h1 : Dif g w X) (h2 : Dif p u X) : Agr g w p u X := by
  obtain ⟨S, a1, a2, a3⟩ := wedge_line hn hf hX h
  exact first_wedge a1 (fun z hz ↦ a2 hz (a3 z hz).le) h1 h2

/-- The same for two half planes, if `X` belongs to the boundary of at most one of them. -/
theorem first_half₂ {n n' : ℝ²} (hn : n ≠ 0) (hn' : n' ≠ 0) {f f' : ℝ² → ℝ}
    (hf : ∀ z w, f z = ⟪n, z - w⟫ + f w) (hf' : ∀ z w, f' z = ⟪n', z - w⟫ + f' w)
    (hX : f X ≤ 0) (hX' : f' X ≤ 0) (hne : f X < 0 ∨ f' X < 0)
    (h : ∀ᶠ z in 𝓝 X, f z ≤ 0 → f' z ≤ 0 → g z = p z ∧ w z = u z)
    (h1 : Dif g w X) (h2 : Dif p u X) : Agr g w p u X := by
  have cont : ∀ {m : ℝ²} {q : ℝ² → ℝ}, (∀ z w, q z = ⟪m, z - w⟫ + q w) → Continuous q :=
    fun {m q} hq ↦ by
    have : q = fun z ↦ ⟪m, z - X⟫ + q X := funext fun z ↦ hq z X
    rw [this]
    fun_prop
  rcases hne with h0 | h0
  · refine first_half hn' hf' hX' ?_ h1 h2
    filter_upwards [h, (cont hf).continuousAt.eventually (gt_mem_nhds h0)] with z hz h3
      using hz h3.le
  · refine first_half hn hf hX ?_ h1 h2
    filter_upwards [h, (cont hf').continuousAt.eventually (gt_mem_nhds h0)] with z hz h3 h4
      using hz h4 h3.le

end Jt

section

variable {n : ℕ} {Y d ν w l p₁ p₂ ω u u₂ h ζ C : ℝ} {P : Six.Par} {F : ℝ² → ℝ}
  {V : ℝ² → ℝ²} {Φ' : ℝ² ≃ₜ ℝ²} {g' : ℝ² → ℝ} {v' : ℝ² → ℝ²}
  (S : Sided n Y d ν w l p₁ p₂ ω u u₂ h ζ C P F V Φ' g' v')

include S

lemma Sided.snd (q : ℝ²) : Φ' q 1 = q 1 := by rw [S.side.map q]; simp [Chg.map, Confinement.e]

/-- The change of coordinates is monotone on the lines parallel to the edge. -/
lemma Sided.mono {y : ℝ} (hy : |y| < Y) : StrictMono fun t : ℝ ↦ Φ' !₂[t, y] 0 := by
  have h1 : Continuous fun t : ℝ ↦ Φ' !₂[t, y] 0 := by
    have : Continuous fun t : ℝ ↦ (!₂[t, y] : ℝ²) := by fun_prop
    exact (co 0).continuous.comp (Φ'.continuous.comp this)
  have h2 : Function.Injective fun t : ℝ ↦ Φ' !₂[t, y] 0 := fun t t' e ↦ by
    have : Φ' !₂[t, y] = Φ' !₂[t', y] := by
      ext i
      revert i
      exact Fin.forall_fin_two.2 ⟨e, by rw [S.snd, S.snd]; rfl⟩
    simpa using congrArg (fun z : ℝ² ↦ z 0) (Φ'.injective this)
  refine (h1.strictMono_of_inj h2).resolve_right fun h3 ↦ ?_
  have a := S.left_line (q := !₂[-((2 * n + 1) * w), y]) (by simpa using hy) (by simp)
  have b := S.left_line (q := !₂[-((2 * n + 1) * w) - 1, y]) (by simpa using hy) (by simp)
  have c := h3 (show -((2 * n + 1) * w) - 1 < -((2 * n + 1) * w) by linarith)
  simp only [S.snd] at a b c
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at a b
  linarith

/-- **The part of the strip before the first ruling** is a half plane. -/
theorem Sided.left_iff {q : ℝ²} (hq : |q 1| < Y) : Φ' q 0 +
    (u₂ / u - ν * Lift.cc u h * d) * Φ' q 1 ≤ -((2 * n + 1) * w) ↔ q 0 ≤ -((2 * n + 1) * w) := by
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ (S.left_line hq h1).le.trans h1⟩
  by_contra h2
  have a := S.left_line (q := !₂[-((2 * n + 1) * w), q 1]) (by simpa using hq) (by simp)
  have c := S.mono hq (not_le.1 h2)
  have e : (!₂[q 0, q 1] : ℝ²) = q := by ext i; fin_cases i <;> rfl
  dsimp only at c
  rw [e] at c
  rw [S.snd] at a h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at a
  linarith

/-- **The part of the strip after the last ruling** is a half plane. -/
theorem Sided.right_iff (hu : u ≠ 0) (hT : Lift.T₀ p₁ u h ≠ 0) {q : ℝ²} (hq : |q 1| < Y) :
    (2 * n + 1) * w ≤ Lift.T₀ p₁ u h ^ 2 * Φ' q 0 + Lift.mR d p₁ p₂ ω u u₂ h ν * Φ' q 1 -
    Lift.D₀ u h ↔ (2 * n + 1) * w ≤ q 0 := by
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.trans (S.right_line hu hT hq h1).ge⟩
  by_contra h2
  have a := S.right_line hu hT (q := !₂[(2 * n + 1) * w, q 1]) (by simpa using hq) (by simp)
  have c := S.mono hq (not_le.1 h2)
  have e : (!₂[q 0, q 1] : ℝ²) = q := by ext i; fin_cases i <;> rfl
  dsimp only at c
  rw [e] at c
  rw [S.snd] at a h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at a
  have : 0 < Lift.T₀ p₁ u h ^ 2 := by positivity
  nlinarith

/-- The strip is differentiable. -/
lemma Sided.diff {y : ℝ²} (hy : |y 1| < Y) : Jt.Dif g' v' y := by
  obtain ⟨q, rfl⟩ := Φ'.surjective y
  rw [S.snd] at hy
  exact ⟨(S.side.hess q hy).1.self_of_nhds, S.side.lip_v.continuous.continuousAt⟩

end

end Confinement
