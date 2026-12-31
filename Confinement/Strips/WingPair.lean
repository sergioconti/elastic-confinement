/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Wing

/-!
# The pair of the crease outside of the teeth

In the reduced coordinates of [CM], Section 6.2, the pair is the rounded crease on the left of the
teeth, and the rounded crease plus a change of gauge on the right. Here both are defined up to the
sites and beyond them (`Th.wG`, `Th.wV`). The slope `d` can have both signs. The pair is Lipschitz
with a uniform constant (`Th.wing_pair_lp`), and it is the pair of the cap close to the cut
(`Th.wing_cap`).
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Lift

lemma lin_lp (a b c : ℝ) (q : ℝ²) : Lp (|a| + |b|) (fun z : ℝ² ↦ a * z 0 + b * z 1 + c) q :=
  .of_forall fun z ↦ by
  have n0 : |z 0 - q 0| ≤ ‖z - q‖ := by simpa using PiLp.norm_apply_le (z - q) 0
  have n1 : |z 1 - q 1| ≤ ‖z - q‖ := by simpa using PiLp.norm_apply_le (z - q) 1
  rw [Real.norm_eq_abs, show a * z 0 + b * z 1 + c - (a * q 0 + b * q 1 + c) =
    a * (z 0 - q 0) + b * (z 1 - q 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  gcongr

namespace Th

variable {k : Cst} (T : Th k) (d p₁ p₂ ω u u₂ h : ℝ)

/-- The scalar of the crease outside of the teeth. -/
noncomputable def wG (q : ℝ²) : ℝ := if q 0 ≤ 0 then d * T.k₀ q
    else d * T.k₀ q + (ga p₁ p₂ ω u u₂ h 0 * q 0 + ga p₁ p₂ ω u u₂ h 1 * q 1 + Ap p₁ u h)

/-- The vector of the crease outside of the teeth. -/
noncomputable def wZ (j : Fin 2) (q : ℝ²) : ℝ := if q 0 ≤ 0 then T.kZ d j q else T.kZ d j q +
    (if j = 0 then u else 0) + 2 * ga p₁ p₂ ω u u₂ h j * (d * T.k₀ q) + gm d p₁ p₂ ω u u₂ h j q
noncomputable def wV (q : ℝ²) : ℝ² := !₂[T.wZ d p₁ p₂ ω u u₂ h 0 q, T.wZ d p₁ p₂ ω u u₂ h 1 q]

variable {T d p₁ p₂ ω u u₂ h}

/-- The constant. -/
noncomputable def wC (k : Cst) : ℝ :=
  2 * k.D * wK k + k.D ^ 2 * (k.Λ * wK k + 1 + wK k) + 10 * (1 + k.D)

lemma wC_pos (k : Cst) : 0 < wC k := by
  have := k.hD
  have := k.hΛ
  have : 0 < wK k := by rw [wK]; positivity
  rw [wC]
  positivity

/-- **The pair outside of the teeth is Lipschitz**, uniformly in the width, also at the sites. -/
theorem wing_pair_lp (hε : T.ε ≤ 1) {ζ : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 4) (h1 : |p₁| ≤ ζ * u) (h2 : |p₂| ≤ ζ * u)
    (h3 : |ω| ≤ ζ * u) (h4 : |u₂| ≤ ζ * u) (h5 : |h| ≤ ζ * u) {q : ℝ²} (hq : T.w₀ / 4 < |q 0|) :
    Lp (wC k) (T.wG T.d p₁ p₂ ω u u₂ h) q ∧ ∀ j, Lp (wC k) (T.wZ T.d p₁ p₂ ω u u₂ h j) q := by
  have hw := T.w₀_pos
  have hD := k.hD
  have hΛ := k.hΛ
  have hd := T.d_pos
  have hd1 := T.hd1
  have hW : 0 < wK k := by rw [wK]; positivity
  obtain ⟨l0, l1, l2⟩ := wing_lp hε hq
  have hC : k.D * wK k + k.D * wK k + k.D ^ 2 * (k.Λ * wK k) + k.D ^ 2 * (1 + wK k) +
      (10 + 10 * k.D) = wC k := by rw [wC]; ring
  have p1 : 0 < k.D * wK k := by positivity
  have p2 : 0 < k.D ^ 2 * (k.Λ * wK k) := by positivity
  have p3 : 0 < k.D ^ 2 * (1 + wK k) := by positivity
  have l0' : Lp (k.D * wK k) (fun z ↦ T.d * T.k₀ z) q :=
    (l0.cmul T.d).mono (by rw [abs_of_pos hd]; gcongr)
  have c0 : ContinuousAt (fun z : ℝ² ↦ z 0) q := (co 0).continuous.continuousAt
  rcases lt_abs.1 hq with hq0 | hq0
  swap
  · -- the left wing
    have hev : ∀ᶠ z : ℝ² in 𝓝 q, z 0 ≤ 0 :=
      (c0.eventually (gt_mem_nhds (by linarith : q 0 < 0))).mono fun z hz ↦ le_of_lt hz
    refine ⟨(l0'.mono (by linarith)).congr (hev.mono fun z hz ↦ by rw [wG, ite_eq_left hz]),
      Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (l1.mono (by linarith)).congr (hev.mono fun z hz ↦ by rw [wZ, ite_eq_left hz])
    · exact (l2.mono (by linarith)).congr (hev.mono fun z hz ↦ by rw [wZ, ite_eq_left hz])
  · -- the right wing
    have hev : ∀ᶠ z : ℝ² in 𝓝 q, ¬z 0 ≤ 0 :=
      (c0.eventually (lt_mem_nhds (by linarith : 0 < q 0))).mono fun z hz ↦ not_le.2 hz
    obtain ⟨-, -, s1, s2, s3, -⟩ := sizes (ν := 1) hu hu1 hζ hζ1
        (by rw [abs_of_pos hd]; exact hd1 : |T.d| ≤ k.D) abs_one h1 h2 h3 h4 h5
    have hzu : ζ * u ≤ 1 / 4 := by
      calc ζ * u ≤ 1 / 4 * 1 := by gcongr
        _ = _ := by norm_num
    have s1 : |P₁ p₁ u h| ≤ 1 / 2 := by linarith
    have s2 : |P₂ p₁ p₂ ω u u₂ h| ≤ 1 := by linarith
    have s3 : |ω' p₁ p₂ ω u u₂ h| ≤ 1 + 2 * k.D := by
      have e : ω' p₁ p₂ ω u u₂ h = ωp T.d 1 p₁ p₂ ω u u₂ h + 2 * T.d * P₁ p₁ u h := by rw [ωp]; ring
      have a1 : |2 * T.d * P₁ p₁ u h| ≤ 2 * k.D * (1 / 2) := by
        rw [abs_mul, abs_mul, abs_two, abs_of_pos hd]
        gcongr
      have a2 : (4 + 4 * k.D) * (ζ * u) ≤ (4 + 4 * k.D) * (1 / 4) := by gcongr
      rw [e]
      refine (abs_add_le _ _).trans ?_
      linarith
    have q1 : |P₁ p₁ u h ^ 2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (by linarith)
    have q2 : |P₂ p₁ p₂ ω u u₂ h ^ 2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) s2
    have q3 : |P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) s2).trans (by linarith)
    have pz : ∀ {a : ℝ},
        |a| ≤ 1 → Lp (k.D * wK k + k.D * wK k) (fun z ↦ 2 * a * (T.d * T.k₀ z)) q := fun {a} ha ↦ by
      refine (l0'.cmul (2 * a)).mono ?_
      rw [abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_right ha p1.le
      linarith
    refine ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · refine ((l0'.add (lin_lp (P₁ p₁ u h) (P₂ p₁ p₂ ω u u₂ h) (Ap p₁ u h) q)).mono
        (by linarith)).congr (hev.mono fun z hz ↦ ?_)
      rw [wG, ite_eq_right hz]
      simp [ga]
    · refine ((l1.add ((pz (by linarith : |P₁ p₁ u h| ≤ 1)).add (lin_lp (P₁ p₁ u h ^ 2)
        (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h - ω' p₁ p₂ ω u u₂ h) (Cp₁ p₁ u h + u) q))).mono ?_).congr
        (hev.mono fun z hz ↦ ?_)
      · have :=
          (abs_sub (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h) (ω' p₁ p₂ ω u u₂ h)).trans (add_le_add q3 s3)
        linarith
      · rw [wZ, ite_eq_right hz]
        simp only [ga, gm, ite_true]
        ring
    · refine ((l2.add ((pz s2).add (lin_lp (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h + ω' p₁ p₂ ω u u₂ h)
        (P₂ p₁ p₂ ω u u₂ h ^ 2) (Cp₂ T.d 1 p₁ p₂ ω u u₂ h + 2 * T.d * Ap p₁ u h) q))).mono ?_).congr
        (hev.mono fun z hz ↦ ?_)
      · have :=
          (abs_add_le (P₁ p₁ u h * P₂ p₁ p₂ ω u u₂ h) (ω' p₁ p₂ ω u u₂ h)).trans (add_le_add q3 s3)
        linarith
      · rw [wZ, ite_eq_right hz]
        simp only [ga, gm, one_ne_zero, ite_false]
        ring

/-- **Close to the cut** the wings are the pair of the cap. -/
theorem wing_cap {n : ℕ} {P : ℝ → Six.Par} {c C A K : ℝ} {G : ℝ² → ℝ}
    {V : Fin 2 → ℝ² → ℝ} (hz : T.z = 0) (hu : u = (2 * n + 1) / 6 * (T.w₀ * T.l ^ 2))
    (R : TRow T n P (ga p₁ p₂ ω u u₂ h) (Ap p₁ u h) (gm T.d p₁ p₂ ω u u₂ h) c C A K G V) {q : ℝ²}
    (h1 : |q 1| < 4 * T.ε) (h2 : |q 0| ≤ 1 / (4 * k.Λ)) (h3 : (2 * n + 1) * T.w₀ ≤ |q 0|) :
    G q = T.wG T.d p₁ p₂ ω u u₂ h q ∧ ∀ j, V j q = T.wZ T.d p₁ p₂ ω u u₂ h j q := by
  have hw := T.w₀_pos
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hnw : 0 ≤ n * T.w₀ := by positivity
  obtain ⟨s, -, a2, -, a4⟩ := T.width hz h2 (by linarith)
  have h0 : 0 < T.ξ (q 0) := by
    rw [a4]
    exact mul_pos T.hε (by linarith [(abs_le.1 a2).1])
  obtain ⟨k1, k2⟩ := k_in h0
  rcases le_abs.1 h3 with h4 | h4
  · have hq : ¬q 0 ≤ 0 := by linarith
    obtain ⟨r1, r2⟩ := R.right q h1 h4
    rw [wG, ite_eq_right hq, k1, r1]
    refine ⟨rfl, fun j ↦ ?_⟩
    rw [wZ, ite_eq_right hq, k1, k2, r2, stp]
    congr 3
    split_ifs
    · rw [hu]; ring
    · rfl
  · have hq : q 0 ≤ 0 := by linarith
    obtain ⟨r1, r2⟩ := R.left q h1 (by linarith)
    rw [wG, ite_eq_left hq, k1, r1]
    exact ⟨rfl, fun j ↦ by rw [wZ, ite_eq_left hq, k2, r2]⟩

end Th

end Confinement
