/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Filling.Germ
import Confinement.Strips.Seams
import Confinement.Isotropy.Main

/-!
# Vector fields with a Lipschitz symmetrized gradient

[CM], proof of Lemma 6.3. If `sym ∇W` is Lipschitz with constant `L`, then `∇W` is Lipschitz with
constant `C L`. This also follows from (2.4) in the sense of distributions. Here we use the
three-point lemma in the disks of radius `2⁻ⁿ r`: the skew-symmetric parts are a Cauchy sequence,
and this gives a Taylor expansion with a quadratic remainder.
-/

open Set MeasureTheory Filter Topology Metric
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The rotation by `w`: the linear part of the rigid motions in `exists_rigid_of_chord`. -/
noncomputable def rot (w : ℝ) (j : Fin 2) : ℝ² →L[ℝ] ℝ := if j = 0 then -(w • co 1) else w • co 0

lemma rot_apply (w : ℝ) (j : Fin 2) (d : ℝ²) :
    rot w j d = if j = 0 then -(w * d 1) else w * d 0 := by
  rw [rot]
  split_ifs <;> rfl

lemma rot_abs (w : ℝ) (j : Fin 2) (d : ℝ²) : |rot w j d| ≤ |w| * ‖d‖ := by
  rw [rot_apply]
  split_ifs
  · rw [abs_neg, abs_mul]
    gcongr
    exact abs_coord_le d 1
  · rw [abs_mul]
    gcongr
    exact abs_coord_le d 0

/-- **Taylor expansion.** Here `N y` is the quadratic form of `sym ∇W`, and `B` represents it at
`x`. -/
theorem exists_taylor {W : Fin 2 → ℝ² → ℝ} {K : ℝ≥0}
    (hW : ∀ j, LipschitzWith K (W j)) {x : ℝ²} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {N : ℝ² → ℝ² → ℝ} {B : Fin 2 → ℝ² →L[ℝ] ℝ} (hB : ∀ d, N x d = B 0 d * d 0 + B 1 d * d 1)
    (hN : ∀ y ∈ closedBall x (2 * r), ∀ d, |N y d - N x d| ≤ L * ‖y - x‖ * ‖d‖ ^ 2) (h : ∀ᵐ y,
    y ∈ closedBall x (2 * r) → ∀ d, fderiv ℝ (W 0) y d * d 0 + fderiv ℝ (W 1) y d * d 1 = N y d) :
    ∃ D : Fin 2 → ℝ² →L[ℝ] ℝ,
    ∀ j, ∀ y ∈ closedBall x r, |W j y - W j x - D j (y - x)| ≤ 2000 * L * ‖y - x‖ ^ 2 := by
  -- without the symmetric part at `x`
  obtain ⟨U, hU⟩ : ∃ U : Fin 2 → ℝ² → ℝ, U = fun j y ↦ W j y - B j y := ⟨_, rfl⟩
  have hUl : ∃ K', ∀ j, LipschitzWith K' (U j) := by
    have h1 : ∀ j, ∃ K', LipschitzWith K' (U j) :=
      fun j ↦ ⟨_, by rw [hU]; exact (hW j).sub (B j).lipschitzWith⟩
    choose K' hK' using h1
    exact ⟨max (K' 0) (K' 1),
      Fin.forall_fin_two.2 ⟨(hK' 0).weaken (le_max_left _ _), (hK' 1).weaken (le_max_right _ _)⟩⟩
  obtain ⟨K', hK'⟩ := hUl
  have hball : ∀ s, 0 < s → s ≤ r → ∃ (w : ℝ) (b : Fin 2 → ℝ),
      ∀ y ∈ closedBall x s, ∀ j, |U j y - (rot w j y + b j)| ≤ 30 * L * s ^ 2 := by
    intro s hs hsr
    have hae : ∀ d : ℝ², ∀ᵐ y, y ∈ closedBall x (2 * s) → |fderiv ℝ (U 0) y d * d 0 +
        fderiv ℝ (U 1) y d * d 1| ≤ 2 * L * s * (d 0 ^ 2 + d 1 ^ 2) := by
      intro d
      filter_upwards [h, (hW 0).ae_differentiableAt, (hW 1).ae_differentiableAt] with y h1 d0 d1 hy
      have hy2 : y ∈ closedBall x (2 * r) := closedBall_subset_closedBall (by linarith) hy
      have e : ∀ j, DifferentiableAt ℝ (W j) y → fderiv ℝ (U j) y d = fderiv ℝ (W j) y d - B j d :=
        fun j hj ↦ by
        have := (hj.hasFDerivAt.sub (B j).hasFDerivAt).fderiv
        rw [hU]
        exact congrArg (fun T : ℝ² →L[ℝ] ℝ ↦ T d) this
      rw [e 0 d0, e 1 d1, show (fderiv ℝ (W 0) y d - B 0 d) * d 0 +
          (fderiv ℝ (W 1) y d - B 1 d) * d 1 = N y d - N x d by
        rw [← h1 hy2 d, hB]; ring, ← normSq]
      refine (hN y hy2 d).trans ?_
      rw [mem_closedBall, dist_eq_norm] at hy
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc L * ‖y - x‖ ≤ L * (2 * s) := by gcongr
        _ = _ := by ring
    obtain ⟨w, b, hb⟩ := exists_rigid_of_chord (V := fun y ↦ !₂[U 0 y, U 1 y])
        (c := x) (m := 2 * L * s) (R := s) (by positivity) hs
        fun q hq q' hq' ↦ by simpa using chord_of_ae hK' (r := 2 * s) (by linarith) hae hq hq'
    refine ⟨w, ![b 0 + w * x 1, b 1 - w * x 0], fun y hy ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hb y hy
    have h0 : 0 ≤ L * s ^ 2 := by positivity
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine le_trans (le_of_eq ?_) (h1.trans (by nlinarith))
      rw [rot_apply]
      simp
      ring_nf
    · refine le_trans (le_of_eq ?_) (h2.trans (by nlinarith))
      rw [rot_apply]
      simp
      ring_nf
  -- the sequence of radii
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun i ↦ r / 2 ^ i := ⟨_, rfl⟩
  have s0 : ∀ i, 0 < s i := fun i ↦ by rw [hs]; positivity
  have s1 : ∀ i, s (i + 1) = s i / 2 := fun i ↦ by rw [hs]; field_simp; ring
  have s2 : ∀ i, s i ≤ r := fun i ↦ by rw [hs]; exact div_le_self hr.le (one_le_pow₀ one_le_two)
  choose w b hwb using fun i ↦ hball (s i) (s0 i) (s2 i)
  -- comparison of two radii
  have hcomp : ∀ i, dist (w i) (w (i + 1)) ≤ 300 * L * r / 2 / 2 ^ i := fun i ↦ by
    have hi := s0 i
    have m1 : ∀ y ∈ closedBall x (s (i + 1)), y ∈ closedBall x (s i) :=
      fun y hy ↦ closedBall_subset_closedBall (by rw [s1]; linarith) hy
    obtain ⟨p, hp⟩ : ∃ p : ℝ², p = x + s (i + 1) • e 0 := ⟨_, rfl⟩
    have he : ‖(e 0 : ℝ²)‖ = 1 := by simp [e]
    have p1 : p ∈ closedBall x (s (i + 1)) := by
      rw [hp, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_eq_abs, abs_of_pos (s0 _)]
    have x1 : x ∈ closedBall x (s (i + 1)) := mem_closedBall_self (s0 _).le
    have a1 := abs_le.1 (hwb i p (m1 p p1) 1)
    have a2 := abs_le.1 (hwb i x (m1 x x1) 1)
    have a3 := abs_le.1 (hwb (i + 1) p p1 1)
    have a4 := abs_le.1 (hwb (i + 1) x x1 1)
    have ep : p 0 = x 0 + s (i + 1) := by
      rw [hp]
      change x 0 + s (i + 1) * e 0 0 = _
      simp [e]
    rw [rot_apply, ite_eq_right one_ne_zero] at a1 a2 a3 a4
    rw [ep] at a1 a3
    have hs' : s i = r / 2 ^ i := by rw [hs]
    have key : |(w i - w (i + 1)) * s (i + 1)| ≤ 75 * L * s i ^ 2 := by
      rw [s1] at a3 a4 ⊢
      rw [s1] at a1
      rw [abs_le]
      constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
    rw [abs_mul, abs_of_pos (s0 _), s1] at key
    rw [Real.dist_eq]
    have : 300 * L * r / 2 / 2 ^ i = 150 * L * s i := by rw [hs']; ring
    rw [this]
    refine le_of_mul_le_mul_right (a := s i / 2) ?_ (by positivity)
    linarith
  obtain ⟨w', hw'⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hcomp)
  have hlim := dist_le_of_le_geometric_two_of_tendsto hcomp hw'
  refine ⟨fun j ↦ B j + rot w' j, fun j y hy ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hy
  by_cases hyx : y = x
  · subst hyx
    simp
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  -- the radius of `y`
  obtain ⟨i, i1, i2⟩ : ∃ i, ‖y - x‖ ≤ s i ∧ s i < 2 * ‖y - x‖ := by
    have hex : ∃ i, s i < ‖y - x‖ := by
      obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (div_pos hpos hr) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨i, ?_⟩
      rw [lt_div_iff₀ hr] at hi
      rw [hs]
      calc r / 2 ^ i = (1 / 2) ^ i * r := by rw [one_div, inv_pow]; ring
        _ < _ := hi
    classical
    have h1 := Nat.find_spec hex
    have h2 : Nat.find hex ≠ 0 := fun h0 ↦ by
      rw [h0, hs] at h1
      simp only [pow_zero, div_one] at h1
      linarith
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h2
    refine ⟨i, not_lt.1 (Nat.find_min hex (m := i) (by omega)), ?_⟩
    rw [hi, Nat.succ_eq_add_one, s1] at h1
    linarith
  have hi := s0 i
  have a1 := hwb i y (by rwa [mem_closedBall, dist_eq_norm]) j
  have a2 := hwb i x (mem_closedBall_self hi.le) j
  have a3 := hlim i
  rw [Real.dist_eq, show 300 * L * r / 2 ^ i = 300 * L * s i by rw [hs]; ring] at a3
  have a4 := rot_abs (w i - w') j (y - x)
  have e1 : rot (w i - w') j (y - x) = rot (w i) j y - rot (w i) j x - rot w' j (y - x) := by
    simp only [rot_apply]
    split_ifs
    · change -((w i - w') * (y 1 - x 1)) = -(w i * y 1) - -(w i * x 1) - -(w' * (y 1 - x 1))
      ring
    · change (w i - w') * (y 0 - x 0) = w i * y 0 - w i * x 0 - w' * (y 0 - x 0)
      ring
  have e2 : W j y - W j x - (B j + rot w' j) (y - x) = (U j y - (rot (w i) j y + b i j)) -
      (U j x - (rot (w i) j x + b i j)) + rot (w i - w') j (y - x) := by
    rw [e1, hU, add_apply, map_sub (B j)]
    ring
  rw [e2]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) a4).trans ?_)
  have h3 : |w i - w'| * ‖y - x‖ ≤ 300 * L * s i * ‖y - x‖ := by gcongr
  have h4 : s i ^ 2 ≤ (2 * ‖y - x‖) ^ 2 := pow_le_pow_left₀ hi.le i2.le 2
  have h5 : L * s i ^ 2 ≤ L * (2 * ‖y - x‖) ^ 2 := by gcongr
  have h6 : L * (s i * ‖y - x‖) ≤ L * (2 * ‖y - x‖ * ‖y - x‖) := by gcongr
  nlinarith [mul_nonneg hL (sq_nonneg ‖y - x‖)]

/-- **The gradient is Lipschitz** near `x`, if the symmetrized gradient is Lipschitz with constant
`L`. -/
theorem lp_of_sym {W : Fin 2 → ℝ² → ℝ} {K : ℝ≥0} (hW : ∀ j, LipschitzWith K (W j))
    {L ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 < ρ) {x : ℝ²} {N : ℝ² → ℝ² → ℝ}
    (hB : ∀ z ∈ closedBall x ρ, ∃ B : Fin 2 → ℝ² →L[ℝ] ℝ, ∀ d, N z d = B 0 d * d 0 + B 1 d * d 1)
    (hN : ∀ y ∈ closedBall x ρ, ∀ z ∈ closedBall x ρ, ∀ d, |N y d - N z d| ≤ L * ‖y - z‖ * ‖d‖ ^ 2)
    (h : ∀ᵐ y, y ∈ closedBall x ρ →
    ∀ d, fderiv ℝ (W 0) y d * d 0 + fderiv ℝ (W 1) y d * d 1 = N y d) (j : Fin 2) :
    (∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (W j) z) ∧ Lp (12000 * L) (fderiv ℝ (W j)) x := by
  have hT : ∀ z ∈ closedBall x (ρ / 2), ∃ D : Fin 2 → ℝ² →L[ℝ] ℝ, ∀ j, ∀ y ∈ closedBall z (ρ / 4),
      |W j y - W j z - D j (y - z)| ≤ 2000 * L * ‖y - z‖ ^ 2 := fun z hz ↦ by
    have hz' : z ∈ closedBall x ρ := closedBall_subset_closedBall (by linarith) hz
    have hsub : closedBall z (2 * (ρ / 4)) ⊆ closedBall x ρ := closedBall_subset_closedBall' (by
      rw [mem_closedBall] at hz
      linarith)
    obtain ⟨B, hB'⟩ := hB z hz'
    exact exists_taylor hW (by positivity) hL hB' (fun y hy ↦ hN y (hsub hy) z hz')
      (h.mono fun y h1 hy ↦ h1 (hsub hy))
  choose! D hD using hT
  have hder : ∀ z ∈ closedBall x (ρ / 2), HasFDerivAt (W j) (D z j) z := fun z hz ↦ by
    have h1 : HasFDerivAt (fun y ↦ W j y - W j z - D z j (y - z)) (0 : ℝ² →L[ℝ] ℝ) z := by
      refine Asymptotics.IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two
      refine Asymptotics.IsBigO.of_bound (2000 * L) ?_
      filter_upwards [closedBall_mem_nhds z (by positivity : 0 < ρ / 4)] with y hy
      rw [norm_pow, norm_norm]
      exact hD z hz j y hy
    have h2 : HasFDerivAt (fun y ↦ D z j (y - z) + W j z) (D z j) z := by
      have := ((D z j).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).add_const (W j z)
      exact this
    refine ((h1.add h2).congr_fderiv (zero_add _)).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply]
    ring
  refine ⟨?_, ?_⟩
  · filter_upwards [closedBall_mem_nhds x (by positivity : 0 < ρ / 2)] with z hz
      using (hder z hz).differentiableAt
  · have hx : x ∈ closedBall x (ρ / 2) := mem_closedBall_self (by positivity)
    filter_upwards [closedBall_mem_nhds x (by positivity : 0 < ρ / 16)] with z hz
    have hz2 : z ∈ closedBall x (ρ / 2) := closedBall_subset_closedBall (by linarith) hz
    rw [(hder z hz2).fderiv, (hder x hx).fderiv]
    by_cases hzx : z = x
    · subst hzx
      simp
    rw [mem_closedBall, dist_eq_norm] at hz
    obtain ⟨s, hs⟩ : ∃ s, s = ‖z - x‖ := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; exact norm_pos_iff.2 (sub_ne_zero.2 hzx)
    rw [← hs] at hz ⊢
    have key : ∀ d : ℝ², ‖d‖ = s → |(D z j - D x j) d| ≤ 12000 * L * s ^ 2 := fun d hd ↦ by
      have n1 : ‖z + d - x‖ ≤ 2 * s := by
        rw [add_sub_right_comm]
        exact (norm_add_le _ _).trans (by rw [← hs, hd]; linarith)
      have a1 := abs_le.1 (hD x hx j (z + d) (by rw [mem_closedBall, dist_eq_norm]; linarith))
      have a2 := abs_le.1 (hD z hz2 j (z + d)
          (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hd]; linarith))
      have a3 := abs_le.1 (hD x hx j z (by rw [mem_closedBall, dist_eq_norm, ← hs]; linarith))
      rw [add_sub_cancel_left, hd] at a2
      rw [← hs] at a3
      rw [add_sub_right_comm, map_add] at a1
      rw [add_sub_right_comm] at n1
      have n2 : L * ‖z - x + d‖ ^ 2 ≤ L * (2 * s) ^ 2 := by gcongr
      rw [sub_apply, abs_le]
      constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
    by_cases hd : d = 0
    · subst hd
      simp
    have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hd
    have h1 := key ((s / ‖d‖) • d) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp)
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < s / ‖d‖),
      div_mul_eq_mul_div, div_le_iff₀ hd0] at h1
    rw [Real.norm_eq_abs]
    refine le_of_mul_le_mul_left (a := s) ?_ hs0
    linarith

end Confinement
