/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.StepSummary
import Confinement.Iteration.Scale

/-!
# One step

[CM], Proposition 3.1, in the form which is used in the iteration (`one_step`). It follows from
`exists_step`, with `δ` and `a₀` fixed, and `1 - r² = ρ² / (6 T)`, so that `l = ρ^{1/3}`
(`one_step_raw`). In the first part `Ω` is a bounded set. In the second part `Ω = ℝ²` and the data
are periodic; by scaling the period is `1`, so that the lattice is contained in the dyadic grid.
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic

/-- The length of a tooth, in terms of the parameter `ρ`. -/
lemma l_rho {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) : Unit.l T (ρ ^ 2 / (6 * T)) = ρ ^ (1 / 3 : ℝ) ∧
    Unit.l T (ρ ^ 2 / (6 * T)) ^ 7 = ρ ^ (7 / 3 : ℝ) := by
  have h1 : Unit.l T (ρ ^ 2 / (6 * T)) = ρ ^ (1 / 3 : ℝ) := by
    rw [Unit.l, mul_div_cancel₀ _ (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    norm_num
  refine ⟨h1, ?_⟩
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
  norm_num

/-- **[CM], Proposition 3.1, with fixed constants.** This is `exists_step`, with `δ' = δ` and
`a₀ = δ` fixed. The parameter is `ρ`. -/
theorem one_step_raw : ∃ δ Cδ C Cb ρ₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < Cδ ∧ 0 < C ∧ 0 < Cb ∧ 0 < ρ₀ ∧
    ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region)
    (M B : ℝ), 0 ≤ M → LipschitzWith M.toNNReal F → Admissible δ Cδ F V R → (∀ q, R.β q ≤ B) →
    ∃ (F₂ : ℝ² → ℝ) (V₂ : ℝ² → ℝ²), (LipschitzWith (C * B).toNNReal (fun z ↦ F₂ z - F z) ∧
    LipschitzWith (C * B * (M + B)).toNNReal fun z ↦ V₂ z - V z) ∧
    (∀ z ∉ R.Ω, F₂ z = F z ∧ V₂ z = V z) ∧ (∀ i j, LocallyIntegrable (Dart.hD F F₂ R.Ω i j) ∧
    HasWeakPartialDeriv j (Dart.hD F F₂ R.Ω i j) (fun q ↦ fderiv ℝ (fun x ↦ F₂ x - F x) q (e i))
    univ) ∧ (∀ D D' : Set ℝ², (∀ z ∈ D, ∀ w ∈ R.Ω, ‖w - z‖ ≤ B / R.A → w ∈ D') → ∀ t : ℝ,
    0 < t → ENNReal.ofReal (t ^ 2) * volume {z | (z ∈ D ∧ z ∈ R.Ω) ∧ t < frob (hess F₂ z)} ≤
    ENNReal.ofReal Cρ * (ENNReal.ofReal (R.A ^ 2) * volume D')) ∧ (∀ bV, PerData δ F V R bV → ∀ k z,
    F₂ (z + lat 1 k) = F₂ z ∧ V₂ (z + lat 1 k) = V₂ z + bV k) ∧ ∀ D : Set ℝ², ∃ R' : ℕ → Region,
    (∀ n, Admissible δ Cδ F₂ V₂ (R' n) ∧ (R' n).Ω ⊆ R.Ω ∧ Bornology.IsBounded (R' n).Ω) ∧ (∀ n n',
    n ≠ n' → Disjoint (R' n).Ω (R' n').Ω) ∧ (∀ n q, (R' n).β q ≤ Cb * ρ ^ (1 / 3 : ℝ) * B) ∧
    ∑' n, volume (R' n).Ω ≤ ENNReal.ofReal (Cb * ρ ^ (7 / 3 : ℝ)) * volume D ∧
    ∑' n, ENNReal.ofReal ((R' n).A ^ 2) * volume (R' n).Ω ≤ ENNReal.ofReal (Cb * ρ ^ (1 / 3 : ℝ)) *
    (ENNReal.ofReal (R.A ^ 2) * volume D) ∧ (R.Ω ⊆ D → ∀ᵐ q, q ∈ R.Ω → (∀ n, q ∉ (R' n).Ω) →
    ∀ i j, defect F₂ V₂ q i j = 0) ∧ (∀ bV, PerData δ F V R bV → D = Dart.cell₀ → (∀ n k n' k',
    (n, k) ≠ (n', k') → Disjoint {q | q - lat 1 k ∈ (R' n).Ω} {q | q - lat 1 k' ∈ (R' n').Ω}) ∧
    ∀ᵐ q, (∀ n k, q - lat 1 k ∉ (R' n).Ω) → ∀ i j, defect F₂ V₂ q i j = 0) := by
  obtain ⟨T, Cb, Cv, C₂, hT, hCb, hCv, hC₂, H⟩ := exists_step
  have hT0 : 0 < T := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / (2 * T) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : T * (δ + δ) ≤ 1 := by rw [hδ]; refine le_of_eq ?_; field_simp; ring
  have δ2 : δ ≤ 1 := by nlinarith
  have δ3 : T * δ ≤ 1 := by linarith [δ1]
  obtain ⟨Cδ, Cp, Cρ, hCδ, hCp, hCρ, H⟩ := H δ δ0
  refine ⟨δ, Cδ, C₂ Cδ, Cb + Cv + Cp / δ ^ 2, 1 / T, δ0, δ2, hCδ,
    hC₂ Cδ, by positivity, by positivity, fun ρ hρ hρ1 ↦ ?_⟩
  -- the parameter `r`
  have p1 : T * ρ ≤ 1 := by rwa [le_div_iff₀ hT0, mul_comm] at hρ1
  have p2 : ρ ≤ 1 := by nlinarith
  have p3 : T * ρ ^ 2 ≤ 1 := by
    calc _ = T * ρ * ρ := by ring
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ρ ^ 2 / (6 * T) := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have τ1 : 6 * T * τ = ρ ^ 2 := by rw [hτ]; field_simp
  have τ2 : τ ≤ 1 / 6 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - τ) := ⟨_, rfl⟩
  have r1 : 1 - r ^ 2 = τ := by rw [hr, Real.sq_sqrt (by linarith)]; ring
  have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  obtain ⟨l1, l2⟩ := l_rho hT0 hρ
  rw [← hτ, ← r1] at l1 l2
  have q1 : 0 < ρ ^ (1 / 3 : ℝ) := by positivity
  have q2 : 0 < ρ ^ (7 / 3 : ℝ) := by positivity
  have hd : 0 < Cp / δ ^ 2 := by positivity
  refine ⟨Cρ r / δ ^ 2, div_nonneg (hCρ r) (by positivity), fun F V R M B hM hF hadm hB ↦ ?_⟩
  obtain ⟨F₂, V₂, e1, e2, e3, ep, e4⟩ :=
    H δ Cδ δ F V R hadm δ0.le δ0 δ1 r (by nlinarith) (by nlinarith) (by rw [r1, τ1]; exact p3)
  have hg : ∀ x ∈ R.Ω, ‖dvec F x‖ ≤ M := fun x _ ↦ by
    have h2 : ‖fderiv ℝ F x‖ ≤ M := by
      have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hF
      rwa [Real.coe_toNNReal _ hM] at this
    have h3 : ‖dvec F x‖ ^ 2 ≤ M * ‖dvec F x‖ := by
      rw [← real_inner_self_eq_norm_sq, inner_grad]
      exact (le_abs_self _).trans ((fderiv ℝ F x).le_of_opNorm_le h2 _)
    rcases (norm_nonneg (dvec F x)).eq_or_lt with h | h
    · rw [← h]
      exact hM
    · refine le_of_mul_le_mul_right ?_ h
      rwa [← pow_two]
  have hB0 : 0 ≤ B := by
    refine le_trans ?_ (hB 0)
    by_cases hz : (0 : ℝ²) ∈ R.Ω
    · exact (hadm.β_pos _ hz).le
    · rw [hadm.β_zero _ hz]
  obtain ⟨b1, b2⟩ := e2 M B hM hg hB
  obtain ⟨c1, c2⟩ := e3 M B hM hg hB
  have hP :
      ENNReal.ofReal (R.A ^ 2 / δ ^ 2) = ENNReal.ofReal (1 / δ ^ 2) * ENNReal.ofReal (R.A ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine ⟨F₂, V₂, ⟨b1, b2⟩, e1, c1, fun D D' hD t ht ↦ ?_, ep, fun D ↦ ?_⟩
  · have h1 := c2 D D' (fun z hz w hw h ↦ hD z hz w hw (h.trans ?_)) t ht
    · rw [hP] at h1
      refine h1.trans (le_of_eq ?_)
      calc
        _ = ENNReal.ofReal (Cρ r) * ENNReal.ofReal (1 / δ ^ 2) *
            (ENNReal.ofReal (R.A ^ 2) * volume D') := by ring
        _ = _ := by rw [← ENNReal.ofReal_mul (hCρ r), mul_one_div]
    · exact mul_le_of_le_one_left (div_nonneg hB0 hadm.A_pos.le) δ3
  obtain ⟨R', a1, a2, a3, a4, a5, a6, a7⟩ := e4 D
  rw [l1] at a3 a5
  rw [l2] at a4
  refine ⟨R', a1, a2, fun n q ↦ (a3 B hB hB0 n q).trans ?_, a4.trans ?_, a5.trans ?_,
    a6 M B hM hg hB, fun bV h1 h2 ↦ ?_⟩
  · gcongr
    linarith
  · gcongr
    linarith
  · rw [hP]
    calc
      _ = ENNReal.ofReal (Cp * ρ ^ (1 / 3 : ℝ)) * ENNReal.ofReal (1 / δ ^ 2) *
          (ENNReal.ofReal (R.A ^ 2) * volume D) := by ring
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        calc _ = Cp / δ ^ 2 * ρ ^ (1 / 3 : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) q1.le
  · obtain ⟨h3, h4⟩ := a7 bV h1 h2
    exact ⟨h3, h4 M B hM hg hB⟩

/-- The half-open unit square, and a larger one. -/
lemma volume_cell₀ : volume Dart.cell₀ = volume (square 1) ∧ volume (square 1) = 1 ∧
    volume {z : ℝ² | ∀ i, z i ∈ Ioo (-1 : ℝ) 2} = 9 := by
  have hv : ∀ I : Set ℝ, MeasurableSet I → volume {z : ℝ² | ∀ i, z i ∈ I} = volume I ^ 2 :=
    fun I hI ↦ by
    have e : {z : ℝ² | ∀ i, z i ∈ I} = (WithLp.ofLp : ℝ² → Fin 2 → ℝ) ⁻¹' (univ.pi fun _ ↦ I) := by
      ext z
      simp
    rw [e, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ hI).nullMeasurableSet, volume_pi_pi]
    simp [pow_two]
  have h1 : volume (square 1) = 1 := by
    rw [square, hv _ measurableSet_Ioo]
    simp
  refine ⟨?_, h1, ?_⟩
  · rw [h1, Dart.cell₀, hv _ measurableSet_Ico]
    simp
  · rw [hv _ measurableSet_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_pow (by norm_num)]
    norm_num

/-- **[CM], Proposition 3.1.** -/
theorem one_step : OneStep := by
  obtain ⟨δ, Cδ, C, Cb, ρ₀, δ0, δ1, hCδ, hC, hCb, hρ₀, H⟩ := one_step_raw
  refine ⟨δ, Cδ, C, Cb, ρ₀, 1, δ0, hCδ, hC, hCb, hρ₀, fun ρ hρ hρ1 ↦ ?_⟩
  obtain ⟨Cρ, hCρ, H⟩ := H ρ hρ hρ1
  have hh : ∀ (F F₂ : ℝ² → ℝ) (Ω : Set ℝ²), ∀ q ∈ Ω,
      ∀ i j, hess F q i j + Dart.hD F F₂ Ω i j q = hess F₂ q i j := fun F F₂ Ω q hq i j ↦ by
    rw [Dart.hD, indicator_of_mem hq]
    ring
  refine ⟨9 * Cρ, fun F V R M B hM hF _ hb hadm hB ↦ ?_,
    fun F V L ℓ b A M hℓ hb hc hM hF hper hadm ↦ ?_⟩
  · -- bounded sets
    obtain ⟨F₂, V₂, ⟨b1, b2⟩, e1, c1, c2, -, H⟩ := H F V R M B hM hF hadm hB
    obtain ⟨R', a1, a2, a3, a4, a5, a6, -⟩ := H R.Ω
    refine ⟨F₂, V₂, fun i j ↦ Dart.hD F F₂ R.Ω i j, R',
      { lip_F := b1
        lip_V := b2
        eq_off := e1
        per := fun _ q ↦ by simp
        admissible := fun n ↦ (a1 n).1
        bounded := fun n ↦ (a1 n).2.2
        subset := fun n ↦ (a1 n).2.1
        β_le := a3
        disjoint := fun n k n' k' h ↦ ?_
        exact := ?_
        sum_P := a5
        sum_volume := a4
        h_int := fun i j ↦ (c1 i j).1
        h_off := fun q hq i j ↦ indicator_of_notMem hq _
        h_weak := fun i j ↦ (c1 i j).2
        h_eq := fun n q hq ↦ hh F F₂ _ q ((a1 n).2.1 hq)
        weak := fun s hs ↦ ?_ }⟩
    · simp only [sub_zero]
      exact a2 n n' fun e ↦ h (Prod.ext e (Subsingleton.elim _ _))
    · filter_upwards [a6 Subset.rfl] with q h1 hq h2
      exact h1 hq fun n ↦ by simpa using h2 n ()
    · calc
        _ ≤ ENNReal.ofReal (s ^ 2) * volume {z | (z ∈ R.Ω ∧ z ∈ R.Ω) ∧ s < frob (hess F₂ z)} := by
            refine mul_le_mul_right (measure_mono ?_) _
            rintro q ⟨hq, -, h2⟩
            have : (fun i j ↦ hess F q i j + Dart.hD F F₂ R.Ω i j q) = hess F₂ q :=
              funext fun i ↦ funext fun j ↦ hh F F₂ _ q hq i j
            rw [this] at h2
            exact ⟨⟨hq, hq⟩, h2⟩
        _ ≤ _ := c2 R.Ω R.Ω (fun _ _ w hw _ ↦ hw) s hs
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  · -- the period cell
    obtain ⟨f, hf⟩ : ∃ f, f = resc ℓ F := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = resc ℓ V := ⟨_, rfl⟩
    have hA : 0 < A := hadm.A_pos
    have hℓA : 0 < ℓ * A := mul_pos hℓ hA
    have hadm' : Admissible δ Cδ f v ⟨univ, fun _ ↦ b, ℓ * A⟩ := by
      have := hadm.sc hℓ
      rw [← hf, ← hv] at this
      exact this
    have hf1 : LipschitzWith M.toNNReal f := hf ▸ lip_resc hℓ.ne' hF
    -- the periodicity
    have one : ∀ q i, f (q + e i) = f q ∧ v (q + e i) = v q + L (e i) := fun q i ↦ by
      obtain ⟨h1, h2⟩ := hper (ℓ • q) i
      rw [hf, hv, resc, resc, resc, resc, smul_add, h1, h2, smul_add, inv_smul_smul₀ hℓ.ne']
      exact ⟨rfl, rfl⟩
    have ints : ∀ (n : ℤ) q i, f (q + (n : ℝ) • e i) = f q ∧
        v (q + (n : ℝ) • e i) = v q + (n : ℝ) • L (e i) := fun n q i ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨h1, h2⟩ := one (q + ((n : ℤ) : ℝ) • e i) i
        have e1 : q + (((n : ℤ) + 1 : ℤ) : ℝ) • e i = q + ((n : ℤ) : ℝ) • e i + e i := by
          push_cast; module
        rw [e1, h1, h2, ih.1, ih.2]
        refine ⟨rfl, ?_⟩
        push_cast
        module
      | pred n ih =>
        obtain ⟨h1, h2⟩ := one (q + ((-(n : ℤ) - 1 : ℤ) : ℝ) • e i) i
        have e1 : q + ((-(n : ℤ) - 1 : ℤ) : ℝ) • e i + e i = q + ((-(n : ℤ) : ℤ) : ℝ) • e i := by
          push_cast; module
        rw [e1] at h1 h2
        rw [ih.1] at h1
        rw [ih.2] at h2
        refine ⟨h1.symm, ?_⟩
        rw [← sub_eq_iff_eq_add] at h2
        rw [← h2]
        push_cast
        module
    have hlat : ∀ k : ℤ × ℤ, lat 1 k = (k.1 : ℝ) • e 0 + (k.2 : ℝ) • e 1 := fun k ↦ by
      ext i
      revert i
      exact Fin.forall_fin_two.2 ⟨by simp [lat], by simp [lat]⟩
    have HP : PerData δ f v ⟨univ, fun _ ↦ b, ℓ * A⟩ fun k ↦ L (lat 1 k) :=
      { Ω := rfl
        small := fun _ ↦ by
          change δ * b ≤ ℓ * A
          nlinarith
        F := fun k z ↦ by rw [hlat, ← add_assoc, (ints _ _ _).1, (ints _ _ _).1]
        V := fun k z ↦ by
            rw [hlat, ← add_assoc, (ints _ _ _).2, (ints _ _ _).2, map_add, map_smul, map_smul,
              add_assoc]
        β := fun _ _ ↦ rfl }
    obtain ⟨F₂, V₂, ⟨b1, b2⟩, -, c1, c2, hp, H⟩ := H f v _ M b hM hf1 hadm' fun _ ↦ le_rfl
    obtain ⟨R', a1, -, a3, a4, a5, -, a7⟩ := H Dart.cell₀
    obtain ⟨a7, a8⟩ := a7 _ HP rfl
    replace hp := hp _ HP
    obtain ⟨v1, v2, v3⟩ := volume_cell₀
    rw [v1] at a4 a5
    have key : StepResult δ Cδ C (Cb * ρ ^ (1 / 3 : ℝ)) (Cb * ρ ^ (7 / 3 : ℝ)) (9 * Cρ) M b (lat 1)
        (square 1) f v ⟨univ, fun _ ↦ b, ℓ * A⟩ F₂ V₂ (fun i j ↦ Dart.hD f F₂ univ i j) R' :=
      { lip_F := b1
        lip_V := b2
        eq_off := fun q hq ↦ (hq (mem_univ q)).elim
        per := fun k q ↦ by
          have hs : ∀ (φ : ℝ² → ℝ), (∀ z, φ (z + lat 1 k) = φ z) →
              ∀ i j, hess φ (q + lat 1 k) i j = hess φ q i j := fun φ h i j ↦ by
            have h1 : ∀ x, fderiv ℝ φ (x + lat 1 k) = fderiv ℝ φ x := fun x ↦ by
              rw [← fderiv_comp_add_right]
              simp only [h]
            rw [hess, hess, ← fderiv_comp_add_right (f := fun x ↦ fderiv ℝ φ x (e i))]
            simp only [h1]
          refine ⟨by rw [(hp k q).1, HP.F], by rw [(hp k q).2, HP.V, add_sub_add_right_eq_sub],
            fun i j ↦ ?_⟩
          have h1 := hh f F₂ univ q (mem_univ _) i j
          have h2 := hh f F₂ univ (q + lat 1 k) (mem_univ _) i j
          rw [hs f (HP.F k), hs F₂ fun z ↦ (hp k z).1, ← h1] at h2
          exact add_left_cancel h2
        admissible := fun n ↦ (a1 n).1
        bounded := fun n ↦ (a1 n).2.2
        subset := fun n ↦ (a1 n).2.1
        β_le := a3
        disjoint := a7
        exact := by
          filter_upwards [a8] with q h1 _ h2
          exact h1 h2
        sum_P := a5
        sum_volume := a4
        h_int := fun i j ↦ (c1 i j).1
        h_off := fun q hq i j ↦ indicator_of_notMem hq _
        h_weak := fun i j ↦ (c1 i j).2
        h_eq := fun n q _ ↦ hh f F₂ _ q (mem_univ q)
        weak := fun s hs ↦ by
          have h1 := c2 (square 1) {z | ∀ i, z i ∈ Ioo (-1 : ℝ) 2} (fun z hz w _ hw i ↦ by
            have h2 : |w i - z i| ≤ 1 := by
              have h3 : b / (ℓ * A) ≤ 1 := (div_le_one hℓA).2 (by linarith)
              have h4 := EuclideanSpace.norm_eq (w - z)
              have h5 : ‖(w - z) i‖ ≤ ‖w - z‖ := PiLp.norm_apply_le _ i
              exact h5.trans (hw.trans h3)
            obtain ⟨h3, h4⟩ := abs_le.1 h2
            obtain ⟨h5, h6⟩ := hz i
            constructor <;> linarith) s hs
          calc
            _ ≤ ENNReal.ofReal (s ^ 2) *
                volume {z | (z ∈ square 1 ∧ z ∈ (univ : Set ℝ²)) ∧ s < frob (hess F₂ z)} := by
                refine mul_le_mul_right (measure_mono ?_) _
                rintro q ⟨hq, -, h2⟩
                have : (fun i j ↦ hess f q i j + Dart.hD f F₂ univ i j q) = hess F₂ q :=
                  funext fun i ↦ funext fun j ↦ hh f F₂ _ q (mem_univ q) i j
                rw [this] at h2
                exact ⟨⟨hq, mem_univ q⟩, h2⟩
            _ ≤ _ := h1
            _ = _ := by
              rw [v3, v2, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
              ring }
    rw [hf, hv] at key
    exact ⟨_, _, _, _, key.unscale (β := fun _ ↦ b) hℓ⟩

end Dyadic

end Confinement
