/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Iteration.Basic

/-!
# The iteration on a bounded set: from step `n` to step `n + 1`

[CM], Section 3.1. We start from an admissible pair `(F₀,V₀)` on a bounded open set. After `n`
steps the pair is admissible on countably many disjoint open sets, and exact outside. In the next
step we apply `LocalStep` to each of them and glue.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The data after some steps: the pair `(F,V)`, the distributional Hessian `h` of `F - F₀`, and
the sets on which the pair need not be exact. -/
structure St where
  /-- the function -/
  F : ℝ² → ℝ
  /-- the vector field -/
  V : ℝ² → ℝ²
  /-- the Hessian of `F - F₀` -/
  h : Fin 2 → Fin 2 → ℝ² → ℝ
  /-- the sets where the pair need not be exact -/
  R : ℕ → Region

/-- The factor `2⁻ⁿ`. -/
noncomputable def hp (n : ℕ) : ℝ := (1 / 2) ^ n

lemma hp_pos (n : ℕ) : 0 < hp n := by unfold hp; positivity

lemma hp_le (n : ℕ) : hp n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma hp_succ (n : ℕ) : hp (n + 1) = hp n / 2 := by unfold hp; ring

/-- The properties of the data after `n` steps. -/
structure Inv (δ Cδ C M B : ℝ) (F₀ : ℝ² → ℝ) (V₀ : ℝ² → ℝ²) (R₀ : Region) (n : ℕ) (s : St) :
    Prop where
  lip_F : LipschitzWith (M + 4 * C * B * (1 - hp n)).toNNReal s.F
  lip_V : ∃ K, LipschitzWith K s.V
  off : ∀ q ∉ R₀.Ω, s.F q = F₀ q ∧ s.V q = V₀ q
  admissible : ∀ m, Admissible δ Cδ s.F s.V (s.R m)
  bounded : ∀ m, Bornology.IsBounded (s.R m).Ω
  subset : ∀ m, (s.R m).Ω ⊆ R₀.Ω
  β_le : ∀ m q, (s.R m).β q ≤ B * hp n
  disjoint : Pairwise fun m m' ↦ Disjoint (s.R m).Ω (s.R m').Ω
  exact : ∀ᵐ q, q ∈ R₀.Ω → (∀ m, q ∉ (s.R m).Ω) → ∀ i j, defect s.F s.V q i j = 0
  sum_P : ∑' m, (s.R m).P ≤ ENNReal.ofReal (hp n) * R₀.P
  sum_volume : ∑' m, volume (s.R m).Ω ≤ ENNReal.ofReal (hp n) * volume R₀.Ω
  h_eq : ∀ m, ∀ q ∈ (s.R m).Ω, ∀ i j, hess F₀ q i j + s.h i j q = hess s.F q i j

/-- The relation between the data after `n` steps and after `n + 1` steps. -/
structure Rel (C Cρ M B : ℝ) (K₁ : ℝ≥0∞) (F₀ : ℝ² → ℝ) (R₀ : Region) (n : ℕ) (s s' : St) :
    Prop where
  lip_F : LipschitzWith (2 * C * B * hp n).toNNReal fun q ↦ s'.F q - s.F q
  lip_V : LipschitzWith (2 * C * B * (M + 4 * C * B + B) * hp n).toNNReal fun q ↦ s'.V q - s.V q
  subset : ∀ m, ∃ m', (s'.R m).Ω ⊆ (s.R m').Ω
  meas : ∀ i j, AEStronglyMeasurable fun q ↦ s'.h i j q - s.h i j q
  h_eq : ∀ q, (∀ m, q ∉ (s.R m).Ω) → ∀ i j, s'.h i j q - s.h i j q = 0
  h_int : ∀ i j, ∫⁻ q, ‖s'.h i j q - s.h i j q‖ₑ ≤
    K₁ * (ENNReal.ofReal (hp n) * (R₀.P + volume R₀.Ω))
  h_weak : ∀ i j, HasWeakPartialDeriv j (fun q ↦ s'.h i j q - s.h i j q)
    (fun q ↦ fderiv ℝ (fun x ↦ s'.F x - s.F x) q (e i)) univ
  weak : ∀ σ : ℝ, 0 < σ → ENNReal.ofReal (σ ^ 2) * volume {q | (∃ m, q ∈ (s.R m).Ω) ∧
      (∀ m, q ∉ (s'.R m).Ω) ∧ σ < frob fun i j ↦ hess F₀ q i j + s'.h i j q} ≤
    ENNReal.ofReal Cρ * (ENNReal.ofReal (hp n) * R₀.P)

/-- The step. -/
theorem exists_next {δ Cδ C α α' Cρ M B : ℝ} (hC : 0 < C) (hα : α ≤ 1 / 2)
    (hα' : α' ≤ 1 / 2) (hM : 0 ≤ M) (hB : 0 ≤ B) (hstep : LocalStep δ Cδ C α α' Cρ)
    {F₀ : ℝ² → ℝ} {V₀ : ℝ² → ℝ²} {R₀ : Region} (hfin : R₀.P ≠ ⊤) (hvol : volume R₀.Ω ≠ ⊤)
    {n : ℕ} {s : St} (hs : Inv δ Cδ C M B F₀ V₀ R₀ n s) :
    ∃ s', Inv δ Cδ C M B F₀ V₀ R₀ (n + 1) s' ∧
      Rel C Cρ M B (ENNReal.ofReal Cρ + ENNReal.ofReal α + 2) F₀ R₀ n s s' := by
  have hn := hp_pos n
  have hn1 := hp_le n
  set Mn := M + 4 * C * B * (1 - hp n) with hMn
  have hCB : 0 ≤ C * B := by positivity
  have hMn0 : 0 ≤ Mn := by
    have : 0 ≤ C * B * (1 - hp n) := mul_nonneg hCB (by linarith)
    linarith
  have hMn1 : Mn ≤ M + 4 * C * B := by nlinarith
  choose Fn Vn hn' R' H using fun m ↦ hstep s.F s.V (s.R m) Mn (B * hp n) hMn0 hs.lip_F
    hs.lip_V (hs.bounded m) (hs.admissible m) (hs.β_le m)
  have hopen : ∀ m, IsOpen (s.R m).Ω := fun m ↦ (hs.admissible m).isOpen
  have hl1 : ∀ i j, ∑' m, ∫⁻ q, ‖hn' m i j q‖ₑ ≤ (ENNReal.ofReal Cρ + ENNReal.ofReal α + 2) *
      (ENNReal.ofReal (hp n) * (R₀.P + volume R₀.Ω)) := by
    intro i j
    refine (tsum_le_tsum fun m ↦ (H m).lintegral_le (hs.admissible m) i j).trans ?_
    rw [ENNReal.tsum_mul_left, tsum_add, mul_add (ENNReal.ofReal (hp n))]
    gcongr
    · exact hs.sum_P
    · exact hs.sum_volume
  obtain ⟨F', V', h', g1, g2, g3, g4, g5, g6⟩ := exists_glue hopen hs.disjoint (F := s.F)
    (V := s.V) (Fn := Fn) (Vn := Vn) (hn := hn') (fun m ↦ (H m).lip_F) (fun m ↦ (H m).lip_V)
    (fun m q hq ↦ ⟨((H m).eq_off q hq).1, ((H m).eq_off q hq).2, (H m).h_off q hq⟩)
    (fun m i j ↦ ((H m).h_int i j).aestronglyMeasurable)
    (fun i j r ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hvol⟩)))
      ((tsum_le_tsum fun m ↦ setLIntegral_le_lintegral _ _).trans (hl1 i j)))
    (fun m ↦ (H m).h_weak)
  have hKF : 2 * (C * (B * hp n)).toNNReal = (2 * C * B * hp n).toNNReal := by
    rw [← Real.toNNReal_ofNat, ← Real.toNNReal_mul (by norm_num)]
    congr 1
    ring
  have hKV : 2 * (C * (B * hp n) * (Mn + B * hp n)).toNNReal ≤
      (2 * C * B * (M + 4 * C * B + B) * hp n).toNNReal := by
    rw [← Real.toNNReal_ofNat, ← Real.toNNReal_mul (by norm_num)]
    refine Real.toNNReal_le_toNNReal ?_
    have h1 : Mn + B * hp n ≤ M + 4 * C * B + B := by nlinarith
    calc _ = 2 * C * B * hp n * (Mn + B * hp n) := by ring
      _ ≤ 2 * C * B * hp n * (M + 4 * C * B + B) := by gcongr
      _ = _ := by ring
  rw [hKF] at g1
  let s' : St := ⟨F', V', fun i j q ↦ s.h i j q + h' i j q,
    fun k ↦ R' (Nat.unpair k).1 (Nat.unpair k).2⟩
  have hR's : ∀ m k, (R' m k).Ω ⊆ (s.R m).Ω := fun m ↦ (H m).subset
  have hsum : ∀ (g : Region → ℝ≥0∞), ∑' k, g (s'.R k) = ∑' m, ∑' l, g (R' m l) := by
    intro g
    rw [← tsum_prod, ← Nat.pairEquiv.symm.tsum_eq]
    rfl
  have hhalf : ∀ a : ℝ, a ≤ 1 / 2 → ∀ x : ℝ≥0∞,
      ENNReal.ofReal a * (ENNReal.ofReal (hp n) * x) ≤ ENNReal.ofReal (hp (n + 1)) * x := by
    intro a ha x
    rw [← mul_assoc, hp_succ, div_eq_inv_mul, ENNReal.ofReal_mul (p := 2⁻¹) (by norm_num)]
    gcongr
    linarith
  refine ⟨s', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨g1, g2.weaken hKV, ?_, ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · -- the Lipschitz constant of `F`
    have h1 := hs.lip_F.add g1
    have h2 : Mn.toNNReal + (2 * C * B * hp n).toNNReal =
        (M + 4 * C * B * (1 - hp (n + 1))).toNNReal := by
      rw [← Real.toNNReal_add hMn0 (by positivity), hp_succ]
      congr 1
      rw [hMn]
      ring
    rw [← h2]
    simpa using h1
  · obtain ⟨K, hK⟩ := hs.lip_V
    exact ⟨_, by simpa using hK.add g2⟩
  · intro q hq
    have h1 := g4 q fun m hm ↦ hq (hs.subset m hm)
    have h2 := hs.off q hq
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2⟩
  · exact fun k ↦ ((H _).admissible _).congr fun q hq ↦
      ⟨(g3 _ q (hR's _ _ hq)).1, (g3 _ q (hR's _ _ hq)).2.1⟩
  · exact fun k ↦ (H _).bounded _
  · exact fun k ↦ (hR's _ _).trans (hs.subset _)
  · intro k q
    refine ((H _).β_le _ q).trans ?_
    rw [hp_succ]
    have : 0 ≤ B * hp n := by positivity
    nlinarith
  · intro k k' hk
    by_cases h1 : (Nat.unpair k).1 = (Nat.unpair k').1
    · have h2 : (Nat.unpair k).2 ≠ (Nat.unpair k').2 := fun h2 ↦ hk (by
        rw [← Nat.pair_unpair k, ← Nat.pair_unpair k', h1, h2])
      have h3 := (H (Nat.unpair k).1).disjoint (Nat.unpair k).2 () (Nat.unpair k').2 ()
        (by simpa using h2)
      simp only [sub_zero, ofPred_mem_eq] at h3
      change Disjoint (R' _ _).Ω (R' _ _).Ω
      rw [← h1]
      exact h3
    · exact (hs.disjoint h1).mono (hR's _ _) (hR's _ _)
  · -- exactness
    obtain ⟨K, hK⟩ := hs.lip_V
    have h1 := ae_defect_congr hs.lip_F g1 hK g2 (s := (⋃ m, (s.R m).Ω)ᶜ)
      (MeasurableSet.iUnion fun m ↦ (hopen m).measurableSet).compl
      fun q hq ↦ ⟨(g4 q (by simpa using hq)).1, (g4 q (by simpa using hq)).2.1⟩
    filter_upwards [hs.exact, h1, ae_all_iff.2 fun m ↦ (H m).exact] with q e1 e2 e3 hq hq' i j
    by_cases hc : ∃ m, q ∈ (s.R m).Ω
    · obtain ⟨m, hm⟩ := hc
      change defect F' V' q i j = 0
      rw [defect_congr (hopen m) (fun q hq ↦ ⟨(g3 m q hq).1, (g3 m q hq).2.1⟩) q hm]
      refine e3 m hm (fun l _ ↦ ?_) i j
      have := hq' (Nat.pair m l)
      simpa [s'] using this
    · push Not at hc
      exact (e2 (by simpa using hc) i j).trans (e1 hq hc i j)
  · rw [hsum Region.P]
    refine (tsum_le_tsum fun m ↦ (H m).sum_P).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine le_trans ?_ (hhalf α hα _)
    gcongr
    exact hs.sum_P
  · rw [hsum fun R ↦ volume R.Ω]
    refine (tsum_le_tsum fun m ↦ (H m).sum_volume).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine le_trans ?_ (hhalf α' hα' _)
    gcongr
    exact hs.sum_volume
  · intro k q hq i j
    have hq' := hR's _ _ hq
    have h1 := hs.h_eq _ q hq' i j
    have h2 := (H _).h_eq _ q hq i j
    have h3 := (g3 _ q hq').2.2 i j
    have h4 := hess_congr (hopen _) (fun q hq ↦ (g3 _ q hq).1) q hq'
    change hess F₀ q i j + (s.h i j q + h' i j q) = hess F' q i j
    rw [h4, ← h2, h3, ← h1]
    ring
  · exact fun k ↦ ⟨_, hR's _ _⟩
  · intro i j
    simp only [s', add_sub_cancel_left]
    rw [g6 i j]
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (I : Finset ℕ) q ↦ ∑ m ∈ I, hn' m i j q)
      (fun I ↦ by
        have := I.aestronglyMeasurable_sum (f := fun m ↦ hn' m i j)
          fun m _ ↦ ((H m).h_int i j).aestronglyMeasurable
        convert this using 1
        ext q
        simp) (.of_forall fun q ↦ ?_)
    have hsub : {m | hn' m i j q ≠ 0}.Subsingleton := by
      intro m hm m' hm'
      by_contra hmm
      exact (hs.disjoint hmm).le_bot ⟨by_contra fun h ↦ hm ((H m).h_off q h i j),
        by_contra fun h ↦ hm' ((H m').h_off q h i j)⟩
    have hsm : Summable fun m ↦ hn' m i j q := summable_of_hasFiniteSupport hsub.finite
    exact hsm.hasSum
  · intro q hq i j
    simp only [s', add_sub_cancel_left]
    exact (g4 q hq).2.2 i j
  · intro i j
    simp only [s', add_sub_cancel_left]
    refine le_trans ?_ (hl1 i j)
    rw [← lintegral_tsum fun m ↦ ((H m).h_int i j).aestronglyMeasurable.eNorm, g6 i j]
    exact lintegral_mono fun q ↦ eNorm_tsum_le_tsum_eNorm
  · intro i j
    simp only [s', add_sub_cancel_left]
    exact g5 i j
  · -- the weak estimate
    intro σ hσ
    have h1 : {q | (∃ m, q ∈ (s.R m).Ω) ∧ (∀ k, q ∉ (s'.R k).Ω) ∧
        σ < frob fun i j ↦ hess F₀ q i j + s'.h i j q} ⊆
        ⋃ m, {q | q ∈ (s.R m).Ω ∧ (∀ l, ∀ _ : Unit, q - 0 ∉ (R' m l).Ω) ∧
          σ < frob fun i j ↦ hess s.F q i j + hn' m i j q} := by
      rintro q ⟨⟨m, hm⟩, h2, h3⟩
      refine mem_iUnion.2 ⟨m, hm, fun l _ ↦ ?_, h3.trans_le (le_of_eq ?_)⟩
      · have := h2 (Nat.pair m l)
        simpa [s'] using this
      · congr 1
        ext i j
        rw [← hs.h_eq m q hm i j, ← (g3 m q hm).2.2 i j]
        exact (add_assoc _ _ _).symm
    calc _ ≤ ENNReal.ofReal (σ ^ 2) * ∑' m, volume {q | q ∈ (s.R m).Ω ∧
          (∀ l, ∀ _ : Unit, q - 0 ∉ (R' m l).Ω) ∧
          σ < frob fun i j ↦ hess s.F q i j + hn' m i j q} := by
          gcongr
          exact (measure_mono h1).trans (measure_iUnion_le _)
      _ ≤ ∑' m, ENNReal.ofReal Cρ * (s.R m).P := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_le_tsum fun m ↦ (H m).weak σ hσ
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left]
          gcongr
          exact hs.sum_P

end Confinement
