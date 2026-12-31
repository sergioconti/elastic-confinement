/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Regions.Periodic
import Confinement.Regions.Exact
import Confinement.Mesh.MeshSummary

/-!
# One step: exactness, (3.3), (3.4) and (3.5)

[CM], Proposition 3.1. The mesh of Section 4 and the construction of Sections 6 and 7 are combined:
`exists_step` has only the given admissible pair as a hypothesis. The parameter is `r`, close to
`1`, and `l = (6 T (1 - r²))^{1/6}` is comparable to `ρ^{1/3}`. The new sets are enumerated by the
natural numbers, as in `StepResult`; some of them can be empty.
-/

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Dyadic

/-- **The periodic case**: `Ω = ℝ²`, the data are invariant under the translations by `ℤ²`, up to a
constant for `V`, and the mesh is smaller than the period. -/
structure PerData (a₀ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region) (bV : ℤ × ℤ → ℝ²) : Prop where
  Ω : R.Ω = univ
  small : ∀ z, a₀ * R.β z ≤ R.A
  F : ∀ k z, F (z + lat 1 k) = F z
  V : ∀ k z, V (z + lat 1 k) = V z + bV k
  β : ∀ k z, R.β (z + lat 1 k) = R.β z

/-- The vectors of the lattice are translations of the triangulation. -/
lemma PerData.shift {a₀ : ℝ} {F : ℝ² → ℝ} {V : ℝ² → ℝ²} {R : Region}
    {bV : ℤ × ℤ → ℝ²} (H : PerData a₀ F V R bV) (hA : 0 < R.A) (k : ℤ × ℤ)
    (t : Idx R.β R.A a₀) : ∃ t', Shift (lat 1 k) t t' := by
  obtain ⟨t', h, -⟩ :=
    translate_idx hA (Dart.lat_apply k) (H.β k) (fun z ↦ by simpa using H.small z) t
  exact ⟨t', fun l ↦ congrFun h l⟩

/-- **[CM], Proposition 3.1, except for the periodic case.** For each admissible pair `(F, V)` with
small `δ` and each small `a₀` there is a new pair `(F₂, V₂)`, equal to the given one outside of `Ω`,
which satisfies (3.4) with a constant which depends only on `Cδ`. For each set `D` the new sets in
the squares of the mesh in `D` are bounded, pairwise disjoint and contained in `Ω`, the new pair is
admissible there with the constants `δ'` and `Cδ₁`, and (3.3) holds with constants independent of
`r`. If `D` contains `Ω`, and `∇F` and `β` are bounded, then the new pair is exact almost everywhere
in `Ω` outside of the new sets. In the periodic case the new pair has the same periodicity as the
given one. If `D` is the half-open unit square, then the translates of the new sets are pairwise
disjoint, and the new pair is exact almost everywhere outside of them. -/
theorem exists_step : ∃ (T Cb Cv : ℝ) (C₂ : ℝ → ℝ), 1 ≤ T ∧ 0 < Cb ∧ 0 < Cv ∧ (∀ t, 0 < C₂ t) ∧
    ∀ δ' : ℝ, 0 < δ' → ∃ (Cδ₁ Cp : ℝ) (Cρ : ℝ → ℝ), 0 < Cδ₁ ∧ 0 < Cp ∧ (∀ r, 0 ≤ Cρ r) ∧
    ∀ (δ Cδ a₀ : ℝ) (F : ℝ² → ℝ) (V : ℝ² → ℝ²) (R : Region), Admissible δ Cδ F V R → 0 ≤ δ →
    0 < a₀ → T * (δ + a₀) ≤ 1 → ∀ r : ℝ, 1 / 2 ≤ r → r < 1 → T * (6 * T * (1 - r ^ 2)) ≤ 1 →
    ∃ (F₂ : ℝ² → ℝ) (V₂ : ℝ² → ℝ²), (∀ z ∉ R.Ω, F₂ z = F z ∧ V₂ z = V z) ∧ (∀ Mf B₀ : ℝ,
    0 ≤ Mf → (∀ x ∈ R.Ω, ‖dvec F x‖ ≤ Mf) → (∀ q, R.β q ≤ B₀) → LipschitzWith (C₂ Cδ * B₀).toNNReal
    (fun z ↦ F₂ z - F z) ∧ LipschitzWith (C₂ Cδ * B₀ * (Mf + B₀)).toNNReal fun z ↦ V₂ z - V z) ∧
    (∀ Mf B₀ : ℝ, 0 ≤ Mf → (∀ x ∈ R.Ω, ‖dvec F x‖ ≤ Mf) → (∀ q, R.β q ≤ B₀) →
    (∀ i j, LocallyIntegrable (Dart.hD F F₂ R.Ω i j) ∧ HasWeakPartialDeriv j (Dart.hD F F₂ R.Ω i j)
    (fun q ↦ fderiv ℝ (fun x ↦ F₂ x - F x) q (e i)) univ) ∧
    ∀ D D' : Set ℝ², (∀ z ∈ D, ∀ w ∈ R.Ω, ‖w - z‖ ≤ T * a₀ * (B₀ / R.A) → w ∈ D') → ∀ t : ℝ,
    0 < t → ENNReal.ofReal (t ^ 2) * volume {z | (z ∈ D ∧ z ∈ R.Ω) ∧ t < frob (hess F₂ z)} ≤
    ENNReal.ofReal (Cρ r) * (ENNReal.ofReal (R.A ^ 2 / a₀ ^ 2) * volume D')) ∧
    (∀ bV, PerData a₀ F V R bV → ∀ k z, F₂ (z + lat 1 k) = F₂ z ∧ V₂ (z + lat 1 k) = V₂ z + bV k) ∧
    ∀ D : Set ℝ², ∃ R' : ℕ → Region, (∀ n, Admissible δ' Cδ₁ F₂ V₂ (R' n) ∧ (R' n).Ω ⊆ R.Ω ∧
    Bornology.IsBounded (R' n).Ω) ∧ (∀ n n', n ≠ n' → Disjoint (R' n).Ω (R' n').Ω) ∧
    (∀ B₀ : ℝ, (∀ q, R.β q ≤ B₀) → 0 ≤ B₀ → ∀ n q, (R' n).β q ≤ Cb * Unit.l T (1 - r ^ 2) * B₀) ∧
    ∑' n, volume (R' n).Ω ≤ ENNReal.ofReal (Cv * Unit.l T (1 - r ^ 2) ^ 7) * volume D ∧
    ∑' n, ENNReal.ofReal ((R' n).A ^ 2) * volume (R' n).Ω ≤
    ENNReal.ofReal (Cp * Unit.l T (1 - r ^ 2)) * (ENNReal.ofReal (R.A ^ 2 / a₀ ^ 2) * volume D) ∧
    (∀ Mf B₀ : ℝ, 0 ≤ Mf → (∀ x ∈ R.Ω, ‖dvec F x‖ ≤ Mf) → (∀ q, R.β q ≤ B₀) → R.Ω ⊆ D → ∀ᵐ q,
    q ∈ R.Ω → (∀ n, q ∉ (R' n).Ω) → ∀ i j, defect F₂ V₂ q i j = 0) ∧ (∀ bV, PerData a₀ F V R bV →
    D = Dart.cell₀ → (∀ n k n' k', (n, k) ≠ (n', k') → Disjoint {q | q - lat 1 k ∈ (R' n).Ω}
    {q | q - lat 1 k' ∈ (R' n').Ω}) ∧ ∀ Mf B₀ : ℝ, 0 ≤ Mf → (∀ x ∈ R.Ω, ‖dvec F x‖ ≤ Mf) →
    (∀ q, R.β q ≤ B₀) → ∀ᵐ q, (∀ n k, q - lat 1 k ∉ (R' n).Ω) → ∀ i j, defect F₂ V₂ q i j = 0) := by
  obtain ⟨κ, K, B, C, η, N, x, hκ, hK, hB, hC, hη, hN, H₁⟩ := exists_positions
  obtain ⟨k, d₀, d₁, Yk, Rk, θ, C₁, Cs, G', W', Tj, Cj, T, Cb, Cv, C₂, h0, hT, hCb, hCv, hC₂, hθ,
      H₂⟩ := Dart.mesh_two hκ hK hB hC
  obtain ⟨n₁, hn₁⟩ :
      ∃ n₁ : ℕ, n₁ = Fintype.card ((Fin 3 × Option Bool) × (SI N × SI N)) * maxLen + 1 := ⟨_, rfl⟩
  have hs := one_le_starK
  have hn0 : (0 : ℝ) < n₁ := by rw [hn₁]; positivity
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = T + 1 / η + 4 * starK + (K + 3) := ⟨_, rfl⟩
  have hη' : 0 < 1 / η := by positivity
  refine ⟨T₁, Cb, Cv * (2048 * n₁), C₂, by linarith, hCb, by positivity, hC₂, fun δ' hδ' ↦ ?_⟩
  obtain ⟨Cδ', Cδj, Cδ₁, Cp, CH, hCδ₁, hCp, hCH, H₂⟩ := H₂ δ' hδ'
  refine ⟨Cδ₁, Cp * (2048 * n₁), fun r ↦ 8 * Real.pi * CH T₁ r ^ 2 * (1024 * n₁),
      hCδ₁, by positivity, fun r ↦ by have := Real.pi_pos; positivity, ?_⟩
  intro δ Cδ a₀ F V R hadm hδ ha hTδ r hr hr1 hr2
  have hd : 0 < δ + a₀ := by linarith
  have part : ∀ t, t ≤ T₁ → t * (δ + a₀) ≤ 1 :=
    fun t t1 ↦ (mul_le_mul_of_nonneg_right t1 hd.le).trans hTδ
  have p1 : δ + a₀ ≤ η := by
    have := part (1 / η) (by linarith)
    rwa [one_div_mul_eq_div, div_le_one hη] at this
  have hG : Good δ Cδ a₀ F V R := by
    refine ⟨hadm, hδ, ?_, ha, ?_⟩
    · have := part 1 (by linarith)
      linarith
    · have := part (4 * starK) (by linarith)
      nlinarith
  have hτ : 0 < 1 - r ^ 2 := by nlinarith
  obtain ⟨W, G, Z, g, A, M, -, S, Ve, hZ, hA, hJ, H₁⟩ := H₁ δ Cδ a₀ F V R hadm hδ ha p1
  obtain ⟨P, m, s, Ju, HT⟩ := H₁ r (by linarith) hr1.le
  have hT0 : 0 < T₁ := by linarith
  obtain ⟨X, I, D₀, F₂, V₂, hbv, hIn, Un, hJD, Pa, hd1, hd2, e1, e2, eH, e3⟩ :=
    H₂ δ Cδ a₀ T₁ r F V R N x W.Y G Z g A M P m s hG S Ve hZ hA hJ hr hr1 Ju (part T (by linarith))
      (by linarith) ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hr2)
  have hper : ∀ bV, PerData a₀ F V R bV → ∃ σ, Dart.Build.Latt X I bV σ := fun bV HP ↦ by
    have key :
        ∀ k, ∃ σ : Equiv.Perm (Dart N x W.Y), Dart.Sym M F V g A P m s X.b (lat 1 k) (bV k) σ ∧
        ∀ h z, (z + lat 1 k ∈ hsq (σ h).q.1.1.1.1 ↔ z ∈ hsq h.q.1.1.1.1) ∧ h.q.1.1.1.1.1 + 1 ≤ 0 :=
      fun k ↦ by
      have e : -lat 1 k = lat 1 (-k) := by rw [← zero_sub, ← zero_sub, Dart.lat_sub, Dart.lat_zero]
      obtain ⟨τ, τ', T, T', hZv, hJ'⟩ := HT _ _ (HP.F k) (HP.V k) (HP.β k) (HP.shift hadm.A_pos k)
          (by rw [e]; exact HP.shift hadm.A_pos (-k))
      exact ⟨Dart.tlP M T T', T.sym S hZ T' hZv hJ' hbv,
        fun h z ↦ T.sq M (Dart.lat_apply k) (fun z ↦ by simpa using HP.small z) h z⟩
    choose σ h1 h2 using key
    exact ⟨σ, h1, fun k ↦ (hIn _ _ _ (h1 k)).1,
      fun k ↦ (hIn _ _ _ (h1 k)).2, fun k h z ↦ (h2 k h z).1,
      fun h ↦ Dart.hsq_cell ((fun a h ↦ by omega : ∀ a : ℤ, a + 1 ≤ 0 → a ≤ 0) _ (h2 0 h 0).2) _⟩
  have hex : ∀ Mf B₀ : ℝ, 0 ≤ Mf → (∀ x ∈ R.Ω, ‖dvec F x‖ ≤ Mf) → (∀ q, R.β q ≤ B₀) →
      ∀ D : Set ℝ², R.Ω ⊆ D → ∀ R' : ℕ → Region, (∀ i, ∃ n, R' n = I.NS D i) → ∀ᵐ q, q ∈ R.Ω →
      (∀ n, q ∉ (R' n).Ω) → ∀ i j, defect F₂ V₂ q i j = 0 := fun Mf B₀ hMf hM hB₀ D hD R' r2 ↦ by
    have hβ : ∀ q, 0 < R.β q ↔ q ∈ R.Ω := fun q ↦ ⟨fun h ↦ by
      by_contra hq
      exact h.ne' (hadm.β_zero q hq), hadm.β_pos q⟩
    have hV : ∀ᵐ z, z ∈ R.Ω → DifferentiableAt ℝ V₂ z := by
      filter_upwards [((e2 Mf hMf hM).2 B₀ hB₀).2.ae_differentiableAt (μ := volume)] with z h1 hz
      have h2 : DifferentiableAt ℝ V z :=
        (hadm.smooth_V.contDiffAt (hadm.isOpen.mem_nhds hz)).differentiableAt (by simp)
      have h3 := h1.add h2
      refine h3.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
      simp
    filter_upwards [I.exact_ae hβ hA Un Pa hd1 hd2 hV hD] with z h1 hz hn
    refine h1 hz fun i ↦ ?_
    obtain ⟨n, h⟩ := r2 i
    rw [← h]
    exact hn n
  have hnT : ∀ D : Set ℝ², (Dart.nT N : ℝ≥0∞) * (maxLen * volume D) ≤ n₁ * volume D := fun D ↦ by
    rw [hn₁, Dart.nT, ← mul_assoc]
    push_cast
    gcongr
    exact le_self_add
  refine ⟨F₂, V₂, e1, fun Mf B₀ hMf hM hB₀ ↦ (e2 Mf hMf hM).2 B₀ hB₀, fun Mf B₀ hMf hM hB₀ ↦ ?_,
    fun bV HP k z ↦ ?_, fun D ↦ ?_⟩
  rotate_left
  · obtain ⟨σ, L⟩ := hper bV HP
    have hβ : ∀ q, 0 < R.β q := fun q ↦ hadm.β_pos q (HP.Ω ▸ mem_univ q)
    exact (L.inv k).pair_per (L.sym k) (L.iso k) HP.Ω
      (fun z ↦ Dart.Parts.cover X.lines X.small Pa (hβ z)) hd2 z
  rotate_left
  · have hA := hadm.A_pos
    have HO := eH (T₁ * a₀ * (B₀ / R.A)) fun z ↦ by
      have b0 : 0 ≤ R.β z := by
        by_cases hz : z ∈ R.Ω
        · exact (hadm.β_pos z hz).le
        · rw [hadm.β_zero z hz]
      have h1 : R.β z / R.A ≤ B₀ / R.A := div_le_div_of_nonneg_right (hB₀ z) hA.le
      have h2 : K + 3 ≤ T₁ := by linarith
      gcongr
    have hβ0 : ∀ z, 0 ≤ R.β z := fun z ↦ by
      by_cases hz : z ∈ R.Ω
      · exact (hadm.β_pos z hz).le
      · rw [hadm.β_zero z hz]
    have hβ : ∀ q, 0 < R.β q ↔ q ∈ R.Ω := fun q ↦ ⟨fun h ↦ by
      by_contra hq
      exact h.ne' (hadm.β_zero q hq), hadm.β_pos q⟩
    refine ⟨fun i j ↦ ⟨Dart.hD_int M HO hadm (hCH _ _) i j, Dart.hess_dist M HO hadm
      (hCH _ _) (hC₂ Cδ).le (fun z hz ↦ (e1 z hz).1) (fun z hz ↦ ((e2 Mf hMf hM).1 z hz).1)
      (fun z hz ↦ ((e2 Mf hMf hM).1 z hz).2.1) i j⟩, fun D D' hD t ht ↦ ?_⟩
    have key := Dart.hess_weak M HO (hCH _ _) hβ0 (D := D) (D' := D')
        (fun z hz w hw hd ↦ hD z hz w ((hβ w).1 hw) hd) ht
    simp only [hβ] at key
    have hpi := Real.pi_pos
    refine key.trans ?_
    calc
      _ ≤ ENNReal.ofReal (8 * Real.pi * CH T₁ r ^ 2) *
          (ENNReal.ofReal (1024 * (R.A ^ 2 / a₀ ^ 2)) * (n₁ * volume D')) := by
          exact mul_le_mul_right (mul_le_mul_right (hnT D') _) _
      _ = ENNReal.ofReal (8 * Real.pi * CH T₁ r ^ 2) * (ENNReal.ofReal 1024 * ENNReal.ofReal n₁) *
          (ENNReal.ofReal (R.A ^ 2 / a₀ ^ 2) * volume D') := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1024), ENNReal.ofReal_natCast]
        ring
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨b1, b2, b3, b4, b5⟩ := e3 D
  have hnT := hnT D
  have hcd : Countable (Dart N x W.Y) := Dart.countable_dart M
  have hcn : Countable (X.NI D) := by unfold Dart.Build.NI; infer_instance
  obtain ⟨R', r1, r2, r3, r4⟩ := exists_enum (I.NS D)
  have hdom : Dart.Parts.dom N x W.Y ⊆ R.Ω := fun z hz ↦ by
    by_contra h
    exact hz.1.ne' (hadm.β_zero z h)
  have hl := Unit.l_pos hT0 hτ
  refine ⟨R', fun n ↦ ?_, fun n n' hn ↦ ?_, fun B₀ hB₀ h0 n q ↦ ?_, ?_,
    ?_, fun Mf B₀ hMf hM hB₀ hD ↦ hex Mf B₀ hMf hM hB₀ D hD R' r2, fun bV HP hD ↦ ?_⟩
  · rcases r1 n with h | ⟨i, h⟩ <;> rw [h]
    · exact ⟨admissible_empty, empty_subset _, Bornology.isBounded_empty⟩
    · exact ⟨(b1 i).1, (b1 i).2.1.trans hdom, (b1 i).2.2⟩
  · rcases r3 n n' hn with h | ⟨i, i', hi, e, e'⟩
    · rcases h with h | h <;> rw [h]
      exacts [Set.empty_disjoint _, Set.disjoint_empty _]
    · rw [e, e']
      exact b2 i i' hi
  · rcases r1 n with h | ⟨i, h⟩ <;> rw [h]
    · change (0 : ℝ) ≤ _
      positivity
    · exact b3 B₀ hB₀ i q
  · rw [r4 (fun R' ↦ volume R'.Ω) measure_empty]
    refine b4.trans ?_
    calc _ ≤ ENNReal.ofReal (Cv * Unit.l T₁ (1 - r ^ 2) ^ 7) * (2048 * (n₁ * volume D)) := by gcongr
      _ = ENNReal.ofReal (Cv * Unit.l T₁ (1 - r ^ 2) ^ 7) * ENNReal.ofReal (2048 * n₁) *
          volume D := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2048), ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]
        ring
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
  · rw [r4 (fun R' ↦ ENNReal.ofReal (R'.A ^ 2) * volume R'.Ω)
      (by change _ * volume (∅ : Set ℝ²) = 0; rw [measure_empty, mul_zero])]
    refine b5.trans ?_
    calc
      _ ≤ ENNReal.ofReal (Cp * Unit.l T₁ (1 - r ^ 2)) *
          (2 * (ENNReal.ofReal (1024 * (R.A ^ 2 / a₀ ^ 2)) * (n₁ * volume D))) := by gcongr
      _ = ENNReal.ofReal (Cp * Unit.l T₁ (1 - r ^ 2)) * ENNReal.ofReal (2048 * n₁) *
          (ENNReal.ofReal (R.A ^ 2 / a₀ ^ 2) * volume D) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2048), ENNReal.ofReal_mul (by norm_num :
          (0 : ℝ) ≤ 1024), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
        rw [show (2048 : ℝ≥0∞) = 2 * 1024 by norm_num]
        ring
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
  · subst hD
    obtain ⟨σ, L⟩ := hper bV HP
    refine ⟨fun n k n' k' hn ↦ Set.disjoint_left.2 fun q h1 h2 ↦ ?_, fun Mf B₀ hMf hM hB₀ ↦ ?_⟩
    · change q - lat 1 k ∈ (R' n).Ω at h1
      change q - lat 1 k' ∈ (R' n').Ω at h2
      have key : ∀ n p, p ∈ (R' n).Ω → ∃ i, R' n = I.NS _ i := fun n p hp ↦ by
        rcases r1 n with h | h
        · rw [h] at hp
          exact hp.elim
        · exact h
      obtain ⟨i, hi⟩ := key n _ h1
      obtain ⟨i', hi'⟩ := key n' _ h2
      by_cases hnn : n = n'
      · subst hnn
        rw [hi] at h1 h2
        exact hn (Prod.ext rfl (L.disj (e3 univ).2.1 i i k k' h1 h2).2)
      · rcases r3 n n' hnn with h | ⟨j, j', hj, e, e'⟩
        · rcases h with h | h
          · rw [h] at h1
            exact h1.elim
          · rw [h] at h2
            exact h2.elim
        · rw [e] at h1
          rw [e'] at h2
          exact hj (L.disj (e3 univ).2.1 j j' k k' h1 h2).1
    · have hcu : Countable (X.NI univ) := by unfold Dart.Build.NI; infer_instance
      obtain ⟨R₁, s1, s2, -⟩ := exists_enum (I.NS univ)
      filter_upwards [hex Mf B₀ hMf hM hB₀ univ (subset_univ _) R₁ s2] with q h1 h2
      refine h1 (HP.Ω ▸ mem_univ q) fun n hn ↦ ?_
      rcases s1 n with h | ⟨j, h⟩ <;> rw [h] at hn
      · exact hn.elim
      · obtain ⟨i, k, hi⟩ := L.all j hn
        obtain ⟨n', hn'⟩ := r2 i
        exact h2 n' k (by rw [hn']; exact hi)

end Dyadic

end Confinement
