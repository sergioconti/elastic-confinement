/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Mathlib

/-!
# A Korn inequality in the supremum norm, by three points

[CM], proof of Lemma 5.2. If a planar vector field `V` satisfies
`|(V q - V q') · (q - q')| ≤ m |q - q'|²` on a disk of radius `R`, then it differs from an
infinitesimal rigid motion at most by `C m R`. The hypothesis holds if `|sym DV| ≤ m`.

The proof only uses the center `c` of the disk and the two points `c + R e₀`, `c + R e₁`.
-/

open Metric

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma abs_le_of_mul {w R M k : ℝ} (hR : 0 < R) (h : |w * R| ≤ k * (M * R ^ 2)) :
    |w| ≤ k * M * R := by
  rw [abs_mul, abs_of_pos hR] at h
  refine le_of_mul_le_mul_right (h.trans_eq ?_) hR
  ring

/-- The values at the two further points: `p` is the increment of the field from the center to
`(R, 0)`, `r` the one to `(0, R)`. -/
private lemma two_points {p0 p1 r0 r1 m R : ℝ} (hR : 0 < R)
    (h1 : |p0 * R| ≤ m * R ^ 2) (h2 : |r1 * R| ≤ m * R ^ 2)
    (h3 : |(r0 - p0) * (-R) + (r1 - p1) * R| ≤ m * (2 * R ^ 2)) :
    |p0| ≤ m * R ∧ |r1| ≤ m * R ∧ |r0 + p1| ≤ 4 * m * R := by
  refine ⟨by simpa using abs_le_of_mul (k := 1) hR (by simpa using h1),
    by simpa using abs_le_of_mul (k := 1) hR (by simpa using h2), abs_le_of_mul hR ?_⟩
  rw [abs_le] at *
  constructor <;> linarith

/-- The bound at a point `(x, y)` of the disk, where `v` is the increment of the field. -/
private lemma third_point {p0 p1 r0 r1 v0 v1 x y ω m R : ℝ} (hm : 0 ≤ m) (hR : 0 < R)
    (hω : p1 = ω * R) (a1 : |p0| ≤ m * R) (a2 : |r1| ≤ m * R) (a3 : |r0 + p1| ≤ 4 * m * R)
    (hxy : x ^ 2 + y ^ 2 ≤ R ^ 2)
    (k0 : |v0 * x + v1 * y| ≤ m * (x ^ 2 + y ^ 2))
    (k1 : |(v0 - p0) * (x - R) + (v1 - p1) * y| ≤ m * ((x - R) ^ 2 + y ^ 2))
    (k2 : |(v0 - r0) * x + (v1 - r1) * (y - R)| ≤ m * (x ^ 2 + (y - R) ^ 2)) :
    |v0 + ω * y| ≤ 7 * m * R ∧ |v1 - ω * x| ≤ 15 * m * R := by
  have hxR : |x| ≤ R := abs_le_of_sq_le_sq (by linarith [sq_nonneg y]) hR.le
  have hyR : |y| ≤ R := abs_le_of_sq_le_sq (by linarith [sq_nonneg x]) hR.le
  have hx2 : |x - R| ≤ 2 * R := by
    rw [abs_le] at *
    constructor <;> linarith
  have hy2 : |y - R| ≤ 2 * R := by
    rw [abs_le] at *
    constructor <;> linarith
  have hmR : 0 ≤ m * R := by positivity
  have hRR : 0 ≤ m * R ^ 2 := by positivity
  have hRx : -(R * R) ≤ x * R := by
    have := mul_le_mul_of_nonneg_right (abs_le.1 hxR).1 hR.le
    linarith
  have hRy : -(R * R) ≤ y * R := by
    have := mul_le_mul_of_nonneg_right (abs_le.1 hyR).1 hR.le
    linarith
  -- products of the values at the two points with bounded factors
  have b1 : |p0 * (x - R)| ≤ m * R * (2 * R) := by
    rw [abs_mul]
    exact mul_le_mul a1 hx2 (abs_nonneg _) hmR
  have b2 : |r1 * (y - R)| ≤ m * R * (2 * R) := by
    rw [abs_mul]
    exact mul_le_mul a2 hy2 (abs_nonneg _) hmR
  have b3 : |(r0 + p1) * x| ≤ 4 * m * R * R := by
    rw [abs_mul]
    exact mul_le_mul a3 hxR (abs_nonneg _) (by positivity)
  -- the right-hand sides
  have k0' := abs_le.1 (k0.trans (mul_le_mul_of_nonneg_left hxy hm))
  have k1' := abs_le.1 (k1.trans (mul_le_mul_of_nonneg_left
    (show (x - R) ^ 2 + y ^ 2 ≤ 4 * R ^ 2 by linarith) hm))
  have k2' := abs_le.1 (k2.trans (mul_le_mul_of_nonneg_left
    (show x ^ 2 + (y - R) ^ 2 ≤ 4 * R ^ 2 by linarith) hm))
  rw [abs_le] at b1 b2 b3
  -- in the differences of the products the other component cancels
  constructor
  · refine abs_le_of_mul hR ?_
    rw [show (v0 + ω * y) * R = (v0 * x + v1 * y) - ((v0 - p0) * (x - R) + (v1 - p1) * y) -
      p0 * (x - R) by rw [hω]; ring, abs_le]
    constructor <;> linarith
  · refine abs_le_of_mul hR ?_
    rw [show (v1 - ω * x) * R = (v0 * x + v1 * y) - ((v0 - r0) * x + (v1 - r1) * (y - R)) -
      (r0 + p1) * x - r1 * (y - R) by rw [hω]; ring, abs_le]
    constructor <;> linarith

/-- [CM], proof of Lemma 5.2, with the infinitesimal rigid motion given explicitly by the values at
`c` and at the point `p = c + (R, 0)`. -/
theorem rigid_of_chord {V : ℝ² → ℝ²} {c : ℝ²} {m R : ℝ} (hm : 0 ≤ m) (hR : 0 < R)
    (hV : ∀ q ∈ closedBall c R, ∀ q' ∈ closedBall c R,
      |(V q 0 - V q' 0) * (q 0 - q' 0) + (V q 1 - V q' 1) * (q 1 - q' 1)| ≤
        m * ((q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2)) {p : ℝ²} (hp0 : p 0 = c 0 + R) (hp1 : p 1 = c 1)
    {q : ℝ²} (hq : q ∈ closedBall c R) :
    |V q 0 - (V c 0 - (V p 1 - V c 1) / R * (q 1 - c 1))| ≤ 7 * m * R ∧
      |V q 1 - (V c 1 + (V p 1 - V c 1) / R * (q 0 - c 0))| ≤ 15 * m * R := by
  have mem : ∀ q : ℝ², q ∈ closedBall c R ↔ (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 ≤ R ^ 2 := by
    intro q
    rw [mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_left hR.le, Fin.sum_univ_two,
      Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  -- the third point
  obtain ⟨r, hr0, hr1⟩ : ∃ r : ℝ², r 0 = c 0 ∧ r 1 = c 1 + R := ⟨!₂[c 0, c 1 + R], by simp, by simp⟩
  have hc : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hp : p ∈ closedBall c R := by rw [mem, hp0, hp1]; simp
  have hr : r ∈ closedBall c R := by rw [mem, hr0, hr1]; simp
  have h1 := hV p hp c hc
  have h2 := hV r hr c hc
  have h3 := hV r hr p hp
  rw [hp0, hp1] at h1
  rw [hr0, hr1] at h2
  rw [hp0, hp1, hr0, hr1] at h3
  obtain ⟨a1, a2, a3⟩ := two_points (p0 := V p 0 - V c 0) (p1 := V p 1 - V c 1)
    (r0 := V r 0 - V c 0) (r1 := V r 1 - V c 1) (m := m) hR
    (by convert h1 using 2 <;> ring) (by convert h2 using 2 <;> ring)
    (by convert h3 using 2 <;> ring)
  have k1 := hV q hq p hp
  have k2 := hV q hq r hr
  rw [hp0, hp1] at k1
  rw [hr0, hr1] at k2
  obtain ⟨g0, g1⟩ := third_point (v0 := V q 0 - V c 0) (v1 := V q 1 - V c 1) (x := q 0 - c 0)
    (y := q 1 - c 1) (ω := (V p 1 - V c 1) / R) hm hR (by field_simp) a1 a2 a3 ((mem q).1 hq)
    (hV q hq c hc) (by convert k1 using 2 <;> ring) (by convert k2 using 2 <;> ring)
  exact ⟨by convert g0 using 2; ring, by convert g1 using 2; ring⟩

/-- [CM], proof of Lemma 5.2, in coordinates: `E q = b + ω (q - c)^⊥`, with `(x, y)^⊥ = (-y, x)`. -/
theorem exists_rigid_of_chord {V : ℝ² → ℝ²} {c : ℝ²} {m R : ℝ} (hm : 0 ≤ m) (hR : 0 < R)
    (hV : ∀ q ∈ closedBall c R, ∀ q' ∈ closedBall c R,
      |(V q 0 - V q' 0) * (q 0 - q' 0) + (V q 1 - V q' 1) * (q 1 - q' 1)| ≤
        m * ((q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2)) :
    ∃ (ω : ℝ) (b : ℝ²), ∀ q ∈ closedBall c R,
      |V q 0 - (b 0 - ω * (q 1 - c 1))| ≤ 7 * m * R ∧
      |V q 1 - (b 1 + ω * (q 0 - c 0))| ≤ 15 * m * R := by
  exact ⟨_, _, fun q hq ↦ rigid_of_chord hm hR hV (p := !₂[c 0 + R, c 1]) (by simp) (by simp) hq⟩

/-- The hypothesis of `exists_rigid_of_chord` follows from a bound on the symmetric part of the
derivative, `|DV(x) d · d| ≤ m |d|²`, by the mean value theorem on segments. -/
theorem chord_of_fderiv {V : ℝ² → ℝ²} {K : Set ℝ²} {m : ℝ} (hK : Convex ℝ K)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ V x)
    (hV : ∀ x ∈ K, ∀ d : ℝ², |fderiv ℝ V x d 0 * d 0 + fderiv ℝ V x d 1 * d 1| ≤
      m * (d 0 ^ 2 + d 1 ^ 2)) {q q' : ℝ²} (hq : q ∈ K) (hq' : q' ∈ K) :
    |(V q 0 - V q' 0) * (q 0 - q' 0) + (V q 1 - V q' 1) * (q 1 - q' 1)| ≤
      m * ((q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2) := by
  set d := q - q' with hd'
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, q' + t • d ∈ K := fun t ht ↦
    hK.add_smul_sub_mem hq' hq ht
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ V (q' + t • d) 0 * d 0 + V (q' + t • d) 1 * d 1)
      (fderiv ℝ V (q' + t • d) d 0 * d 0 + fderiv ℝ V (q' + t • d) d 1 * d 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ q' + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add q'
    have h2 := (hd _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := fun i : Fin 2 ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h2
    exact ((h3 0).mul_const _).add ((h3 1).mul_const _)
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hder t (Set.Ioo_subset_Icc_self ht))
  have hb := hV _ (hmem t (Set.Ioo_subset_Icc_self ht)) d
  rw [h] at hb
  have e1 : q' + (1 : ℝ) • d = q := by simp [hd']
  have e0 : q' + (0 : ℝ) • d = q' := by simp
  rw [e1, e0] at hb
  have hd0 : d 0 = q 0 - q' 0 := by simp [hd']
  have hd1 : d 1 = q 1 - q' 1 := by simp [hd']
  rw [hd0, hd1] at hb
  convert hb using 2
  ring

end Confinement
