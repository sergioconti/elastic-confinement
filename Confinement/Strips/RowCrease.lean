/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Cap

/-!
# The rounded crease along the edge

Away from the ends of the edge the rounded crease is Lipschitz, uniformly in `ε` (`Th.crease_far`),
and it is exact away from the cut (`Th.crease_exact`). A translation of the crease along the edge is
again a crease, with a tent of different height; so both the teeth away from the cut and the bounds
far from the cut follow from the results for one tooth.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Translations along the edge -/

/-- The point `q - c e₀`. -/
noncomputable def sh (c : ℝ) (q : ℝ²) : ℝ² := q + (-c) • e 0

@[simp] lemma sh_zero (c : ℝ) (q : ℝ²) : sh c q 0 = q 0 - c := by simp [sh, e, sub_eq_add_neg]

@[simp] lemma sh_one (c : ℝ) (q : ℝ²) : sh c q 1 = q 1 := by simp [sh, e]

lemma sh_sub (c : ℝ) (q q' : ℝ²) : sh c q - sh c q' = q - q' := by simp [sh]

lemma continuous_sh (c : ℝ) : Continuous (sh c) := by unfold sh; fun_prop

lemma Lp.shift {E : Type*} [NormedAddCommGroup E] {K : ℝ} {f : ℝ² → E} {c : ℝ} {q : ℝ²}
    (h : Lp K f (sh c q)) : Lp K (fun z ↦ f (sh c z)) q := by
  filter_upwards [(continuous_sh c).continuousAt.eventually h] with z hz
  rwa [sh_sub] at hz

lemma fderiv_shift (f : ℝ² → ℝ) (c : ℝ) :
    fderiv ℝ (fun z ↦ f (sh c z)) = fun q ↦ fderiv ℝ f (sh c q) :=
  funext fun _ ↦ fderiv_comp_add_right _

lemma qs_shift (F : ℝ² → ℝ) (V : Fin 2 → ℝ² → ℝ) (c : ℝ) (q d : ℝ²) :
    qs (fun z ↦ F (sh c z)) (fun j z ↦ V j (sh c z)) q d = qs F V (sh c q) d := by
  simp only [qs, fderiv_shift]

lemma ae_shift {p : ℝ² → Prop} (h : ∀ᵐ q, p q) (c : ℝ) : ∀ᵐ q, p (sh c q) :=
  (measurePreserving_add_right volume ((-c) • e 0 : ℝ²)).quasiMeasurePreserving.ae h

lemma Lp.fsum {ι : Type*} (s : Finset ι) {K : ℝ} {f : ι → ℝ² → ℝ} {q : ℝ²}
    (h : ∀ i ∈ s, Lp K (f i) q) : Lp (s.card * K) (fun z ↦ ∑ i ∈ s, f i z) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lp_const (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine ((h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))).mono (le_of_eq ?_)
    push_cast
    ring

/-! ### Null sets -/

lemma null_image {f : ℝ² → ℝ²}
    (hf : Differentiable ℝ f) : volume (f '' {z : ℝ² | z 1 = 0}) = 0 := by
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf.differentiableOn ?_
  have := volume_line (a := (0 : ℝ²)) (b := e 0) (fun h ↦ by
    have := congrArg (fun v : ℝ² ↦ v 0) h
    simp [e] at this)
  refine measure_mono_null (fun z hz ↦ ?_) this
  have hz' : z 1 = 0 := hz
  simp [orient, e, hz']

/-- Graphs over the edge are null sets. -/
lemma ae_graph {g : ℝ → ℝ} (hg : Differentiable ℝ g) : ∀ᵐ q : ℝ², q 1 ≠ g (q 0) := by
  have hd : Differentiable ℝ fun z : ℝ² ↦ (!₂[z 0, z 1 + g (z 0)] : ℝ²) := by
    rw [differentiable_euclidean]
    exact Fin.forall_fin_two.2
      ⟨(co 0).differentiable, (co 1).differentiable.add (hg.comp (co 0).differentiable)⟩
  rw [ae_iff]
  refine measure_mono_null (fun q hq ↦ ?_) (null_image hd)
  simp only [mem_ofPred_eq, not_not] at hq
  refine ⟨!₂[q 0, 0], rfl, ?_⟩
  ext j
  revert j
  refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
  change 0 + g (q 0) = q 1
  rw [hq, zero_add]

lemma ae_vert (c : ℝ) : ∀ᵐ q : ℝ², q 0 ≠ c := by
  have hd : Differentiable ℝ fun z : ℝ² ↦ (!₂[c + z 1, z 0] : ℝ²) := by
    rw [differentiable_euclidean]
    exact Fin.forall_fin_two.2 ⟨(co 1).differentiable.const_add c, (co 0).differentiable⟩
  rw [ae_iff]
  refine measure_mono_null (fun q hq ↦ ?_) (null_image hd)
  simp only [mem_ofPred_eq, not_not] at hq
  refine ⟨!₂[q 1, 0], rfl, ?_⟩
  ext j
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, rfl⟩
  change c + 0 = q 0
  rw [hq, add_zero]

/-! ### Other tents -/

/-- The same constants, with another bound for the slopes. -/
def Cst.wd (k : Cst) {M : ℝ} (hM : 1 ≤ M) : Cst := { k with Λ := M, hΛ := hM }

namespace Th

open Bx

variable {k : Cst} {M : ℝ} {hM : 1 ≤ M}

/-- The same profile, with another tent. -/
def re (T : Th k) (hM : 1 ≤ M) {ε sl sr z : ℝ} (hε : 0 < ε) (h1 : |sl| ≤ M) (h2 : |sr| ≤ M)
    (h3 : |z| ≤ M * (ε * T.l)) : Th (k.wd hM) where
  d := T.d
  σ := T.σ
  l := T.l
  ε := ε
  sl := sl
  sr := sr
  z := z
  A := T.A
  A₁ := T.A₁
  A₂ := T.A₂
  Ψ := T.Ψ
  P := T.P
  hd := T.hd
  hd1 := T.hd1
  hσ := T.hσ
  hl := T.hl
  hl1 := T.hl1
  hε := hε
  hsl := h1
  hsr := h2
  hz := h3

lemma ξ_left (T : Th k) {x : ℝ} (hx : x ≤ -(T.w₀ / 4)) :
    T.ξ x = T.ε * (1 + T.z + T.sl * x) ∧ T.ξ₁ x = T.ε * T.sl := by
  have hw := T.w₀_pos
  have hl := T.hl.ne'
  obtain ⟨h1, h2, -⟩ := rd_left (by linarith : 0 < T.w₀ / 4) hx
  have e1 : T.w₀ * (x / T.w₀) = x := by field_simp
  constructor
  · rw [ξ, ω, Tent.ξ, e1, h1]
    ring
  · rw [ξ₁, ω₁, Tent.ξ₁, e1, h2, w₀]
    field_simp
    ring

lemma ξ_right (T : Th k) {x : ℝ} (hx : T.w₀ / 4 ≤ x) :
    T.ξ x = T.ε * (1 + T.z - T.sr * x) ∧ T.ξ₁ x = -(T.ε * T.sr) := by
  have hw := T.w₀_pos
  have hl := T.hl.ne'
  obtain ⟨h1, h2, -⟩ := rd_right (by linarith : 0 < T.w₀ / 4) hx
  have e1 : T.w₀ * (x / T.w₀) = x := by field_simp
  constructor
  · rw [ξ, ω, Tent.ξ, e1, h1]
    ring
  · rw [ξ₁, ω₁, Tent.ξ₁, e1, h2, w₀]
    field_simp
    ring

lemma ξ_lin (T : Th k) (h : T.sl + T.sr = 0) (x : ℝ) :
    T.ξ x = T.ε * (1 + T.z + T.sl * x) ∧ T.ξ₁ x = T.ε * T.sl := by
  have hw := T.w₀_pos
  have hl := T.hl.ne'
  have e1 : T.w₀ * (x / T.w₀) = x := by field_simp
  constructor
  · rw [ξ, ω, Tent.ξ, e1, h]
    ring
  · rw [ξ₁, ω₁, Tent.ξ₁, e1, h, w₀]
    field_simp
    ring

/-- Two creases with the same profile and the same width, up to a translation. -/
lemma HZ_shift {k' : Cst} {T' : Th k'} {T : Th k} {c : ℝ}
    {q : ℝ²} (hd : T'.d = T.d) (hA : T'.A = T.A) (hΨ : T'.Ψ = T.Ψ)
    (h0 : T'.ξ (q 0 - c) = T.ξ (q 0)) (h1 : T'.ξ₁ (q 0 - c) = T.ξ₁ (q 0)) :
    T'.H (sh c q) = T.H q ∧ ∀ j, T'.Z j (sh c q) = T.Z j q := by
  refine ⟨?_, fun j ↦ ?_⟩
  · simp only [H, Fold.H, Fold.τ, sh_zero, sh_one, hd, hA, h0]
  · revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      simp [Z, Fold.Z, Fold.τ, hd, hA, hΨ, h0, h1]

/-! ### Bounds and exactness -/

/-- The crease is Lipschitz near the cut. -/
lemma crease_lip (k : Cst) : ∃ K : ℝ,
    0 ≤ K ∧ ∀ T : Th k, T.Sm → ∀ q, |T.X q| < 3 / 2 → Lp K T.H q ∧ ∀ j, Lp K (T.Z j) q := by
  obtain ⟨K, hK, L₂⟩ := mode_lip (k := k) 0 (R := fun _ ↦ 0) (R' := fun _ ↦ 0) (C := 1)
      zero_le_one fun x _ ↦ ⟨by simp, hasDerivAt_const x 0, by simp⟩
  have e1 : ∀ T : Th k, mG 0 T = T.H := fun T ↦ funext fun q ↦ by rw [mG, L]; ring
  have e2 : ∀ (T : Th k) j, mV 0 (fun _ ↦ 0) T j = T.Z j := fun T j ↦ funext fun q ↦ by simp [mV, L]
  have hD2 : 0 ≤ k.D ^ 2 := sq_nonneg _
  refine ⟨K + (k.D ^ 2 + 1), by positivity, fun T hT q hX ↦ ?_⟩
  have hX2 : |T.X q| < 2 := by linarith
  rcases le_or_gt |T.τ q| 1 with h1 | h1
  · obtain ⟨g1, g2⟩ := L₂ T hT q ⟨hX, h1⟩
    rw [e1] at g1
    exact ⟨g1.mono (by linarith),
        fun j ↦ by have := g2 j; rw [e2] at this; exact this.mono (by linarith)⟩
  · obtain ⟨g1, -, g3, -⟩ := cyl_lp T q
    have hτ : ContinuousAt T.τ q :=
      (Fold.hasFDerivAt_τ (ξ_pos hT hX2).ne' (dξ (T := T) (q 0))).continuousAt
    have hev : ∀ᶠ z in 𝓝 q, |T.X z| < 2 ∧ 1 ≤ |T.τ z| :=
      ((continuous_X (T := T)).abs.continuousAt.eventually_lt continuousAt_const hX2).and
        ((continuousAt_const.eventually_lt hτ.abs h1).mono fun z hz ↦ hz.le)
    exact ⟨(g1.mono (by linarith)).congr (hev.mono fun z hz ↦ (crease_out hT hz.1 hz.2).1),
      Fin.forall_fin_two.2 ⟨((lp_const (0 : ℝ)).mono (by positivity)).congr
      (hev.mono fun z hz ↦ (crease_out hT hz.1 hz.2).2.1),
      (g3.mono (by linarith)).congr (hev.mono fun z hz ↦ (crease_out hT hz.1 hz.2).2.2)⟩⟩

/-- The width away from the ends of the edge. -/
lemma width (T : Th k) (hz : T.z = 0) {x : ℝ} (hx : |x| ≤ 1 / (4 * k.Λ)) (h : T.w₀ / 4 ≤ |x|) :
    ∃ s, |s| ≤ k.Λ ∧ |s * x| ≤ 1 / 4 ∧ (∀ᶠ y in 𝓝 0, T.w₀ ≤ |x| → T.ξ (x + y) =
    T.ε * (1 + s * (x + y)) ∧ T.ξ₁ (x + y) = T.ε * s) ∧ T.ξ x = T.ε * (1 + s * x) := by
  have hw := T.w₀_pos
  have hΛ := k.hΛ
  have key : ∀ s, |s| ≤ k.Λ → |s * x| ≤ 1 / 4 := fun s hs ↦ by
    rw [abs_mul]
    calc _ ≤ k.Λ * (1 / (4 * k.Λ)) := mul_le_mul hs hx (abs_nonneg _) (by linarith)
      _ = _ := by field_simp
  have hev : ∀ᶠ y : ℝ in 𝓝 0, |y| < T.w₀ / 2 := by
    have : ContinuousAt (fun y : ℝ ↦ |y|) 0 := continuous_abs.continuousAt
    exact this.eventually_lt continuousAt_const (by simpa using hw)
  rcases le_abs.1 h with h1 | h1
  · refine ⟨-T.sr, by rw [abs_neg]; exact T.hsr, key _ (by rw [abs_neg]; exact T.hsr), ?_, ?_⟩
    · filter_upwards [hev] with y hy h2
      rw [abs_of_pos (by linarith)] at h2
      obtain ⟨g1, g2⟩ := T.ξ_right (x := x + y) (by linarith [(abs_lt.1 hy).1])
      rw [g1, g2, hz]
      constructor <;> ring
    · rw [(T.ξ_right h1).1, hz]
      ring
  · refine ⟨T.sl, T.hsl, key _ T.hsl, ?_, ?_⟩
    · filter_upwards [hev] with y hy h2
      rw [abs_of_neg (by linarith)] at h2
      obtain ⟨g1, g2⟩ := T.ξ_left (x := x + y) (by linarith [(abs_lt.1 hy).2])
      rw [g1, g2, hz]
      constructor <;> ring
    · rw [(T.ξ_left (by linarith)).1, hz]
      ring

/-- **The crease is Lipschitz** on the part of the edge which is not close to the ends. -/
theorem crease_far (k : Cst) : ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ T : Th k, T.z = 0 → T.ε / T.l ^ 3 ≤ δ →
    ∀ q : ℝ², |q 0| ≤ 1 / (4 * k.Λ) → Lp K T.H q ∧ ∀ j, Lp K (T.Z j) q := by
  have hΛ := k.hΛ
  have hM : 1 ≤ 2 * k.Λ := by linarith
  obtain ⟨K₁, hK₁, h1⟩ := crease_lip k
  obtain ⟨K₂, hK₂, h2⟩ := crease_lip (k.wd hM)
  have s1 : 0 < small k := by linarith [small_ge k]
  have s2 : 0 < small (k.wd hM) := by linarith [small_ge (k.wd hM), (k.wd hM).hΛ]
  refine ⟨min (1 / (4 * small k)) (1 / (8 * small (k.wd hM))),
    K₁ + K₂, by positivity, by positivity, fun T hz hδ q hq ↦ ?_⟩
  have hw := T.w₀_pos
  have hε := T.hε
  have hl := T.hl
  rcases lt_or_ge |T.X q| (3 / 2) with hX | hX
  · obtain ⟨g1, g2⟩ := h1 T (by
      have := hδ.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this
      change small k * (T.ε / T.l ^ 3) ≤ 1 / 4
      linarith) q hX
    exact ⟨g1.mono (by linarith), fun j ↦ (g2 j).mono (by linarith)⟩
  · have hx : T.w₀ ≤ |q 0| := by
      rw [X, abs_div, abs_of_pos hw, le_div_iff₀ hw] at hX
      linarith
    obtain ⟨s, a1, a2, a3, -⟩ := T.width hz hq (by linarith)
    obtain ⟨a4, a5⟩ := abs_le.1 a2
    have hp : 0 < 1 + s * q 0 := by linarith
    have hs : |s / (1 + s * q 0)| ≤ 2 * k.Λ := by
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      nlinarith
    obtain ⟨T', hT'⟩ : ∃ T' : Th (k.wd hM), T' = T.re hM (ε := T.ε * (1 + s * q 0))
        (sl := s / (1 + s * q 0)) (sr := -(s / (1 + s * q 0))) (z := 0) (by positivity) hs
        (by rw [abs_neg]; exact hs) (by rw [abs_zero]; positivity) := ⟨_, rfl⟩
    have hsm : T'.Sm := by
      have := hδ.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      have e1 : T'.ε / T'.l ^ 3 = T.ε / T.l ^ 3 * (1 + s * q 0) := by
        rw [hT']
        change T.ε * (1 + s * q 0) / T.l ^ 3 = _
        ring
      change small (k.wd hM) * (T'.ε / T'.l ^ 3) ≤ 1 / 4
      rw [e1]
      have h0 : 0 < T.ε / T.l ^ 3 := by positivity
      calc _ ≤ small (k.wd hM) * (T.ε / T.l ^ 3 * 2) := by gcongr; linarith
        _ ≤ _ := by linarith
    obtain ⟨g1, g2⟩ := h2 T' hsm (sh (q 0) q) (by rw [X, sh_zero, sub_self, zero_div]; norm_num)
    have hev : ∀ᶠ z in 𝓝 q, T.H z = T'.H (sh (q 0) z) ∧ ∀ j, T.Z j z = T'.Z j (sh (q 0) z) := by
      have hc : Tendsto (fun z : ℝ² ↦ z 0 - q 0) (𝓝 q) (𝓝 0) := by
        have : ContinuousAt (fun z : ℝ² ↦ z 0 - q 0) q :=
          ((co 0).continuous.sub continuous_const).continuousAt
        simpa [ContinuousAt] using this
      filter_upwards [hc.eventually a3] with z hz'
      obtain ⟨b1, b2⟩ := hz' hx
      rw [add_sub_cancel] at b1 b2
      obtain ⟨c1, c2⟩ := T'.ξ_lin (by rw [hT']; exact add_neg_cancel _) (z 0 - q 0)
      have d1 : T'.ε = T.ε * (1 + s * q 0) := by rw [hT']; rfl
      have d2 : T'.sl = s / (1 + s * q 0) := by rw [hT']; rfl
      have d3 : T'.z = 0 := by rw [hT']; rfl
      obtain ⟨f1, f2⟩ := HZ_shift (T' := T') (T := T) (c := q 0) (q := z) (by rw [hT']; rfl)
          (by rw [hT']; rfl) (by rw [hT']; rfl) (by
          rw [c1, b1, d1, d2, d3]
          field_simp
          ring) (by
          rw [c2, b2, d1, d2]
          field_simp)
      exact ⟨f1.symm, fun j ↦ (f2 j).symm⟩
    exact ⟨((g1.shift).congr (hev.mono fun z hz ↦ hz.1)).mono (by linarith), fun j ↦
      (((g2 j).shift).congr (hev.mono fun z hz ↦ hz.2 j)).mono (by linarith)⟩

/-- **The crease is exact** away from the cut. -/
theorem crease_exact (T : Th k) (hz : T.z = 0) {q : ℝ²} (hq : |q 0| ≤ 1 / (4 * k.Λ))
    (h : T.w₀ / 4 ≤ |q 0|) (d : ℝ²) : qs T.H T.Z q d = 0 := by
  obtain ⟨s, -, a2, -, a4⟩ := T.width hz hq h
  have h0 : T.ξ (q 0) ≠ 0 := by
    rw [a4]
    exact (mul_pos T.hε (by linarith [(abs_le.1 a2).1])).ne'
  have hD := Fold.defect (d := T.d) h0 (dξ (q 0)) (dξ₁ (q 0)) (T.P.deriv _) (T.P.derivΨ _) d
  refine hD.trans ?_
  rw [ω₂_zero (by
    rw [abs_div, abs_of_pos T.w₀_pos, le_div_iff₀ T.w₀_pos]
    linarith)]
  ring

/-- **The exterior cylinder is exact.** -/
theorem cyl_exact (T : Th k) {q : ℝ²} (hq : q 1 ≠ 0) (d : ℝ²) : qs T.cG T.cV q d = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, t = ss (q 1) := ⟨_, rfl⟩
  have ht2 : t ^ 2 = 1 := by
    rw [ht, ss]
    split_ifs <;> norm_num
  have hσ : T.σ ^ 2 = 1 := by rcases T.hσ with h | h <;> rw [h] <;> norm_num
  have hw := T.w₀_pos.ne'
  have hev : ∀ᶠ z : ℝ² in 𝓝 q, ss (z 1) = t ∧ |z 1| = t * z 1 := by
    have h1 : ∀ᶠ z : ℝ² in 𝓝 q, z 1 ≠ 0 := (co 1).continuous.continuousAt.eventually_ne hq
    filter_upwards [ev_ss hq] with z h2
    rw [← ht] at h2
    refine ⟨h2, ?_⟩
    rw [← h2, ss]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h), neg_one_mul]
  have hX : HasFDerivAt T.X ((1 / T.w₀) • co 0) q :=
    HasDerivAt.comp_hasFDerivAt (f := fun z : ℝ² ↦ z 0) q (dX (T := T) (q 0)) (hasFDerivAt_co 0 q)
  have hf := (bf_deriv (T.X q)).comp_hasFDerivAt q hX
  have hR := (bR_deriv (T.X q)).comp_hasFDerivAt q hX
  have h1 := hasFDerivAt_co 1 q
  have e1 : T.cG =ᶠ[𝓝 q] fun z ↦ T.d * (t * z 1) + T.σ * (T.w₀ * T.l) * bf (T.X z) :=
    hev.mono fun z hz ↦ by rw [cG, hz.2]
  have e2 : ∀ j, T.cV j =ᶠ[𝓝 q] (![fun z ↦ T.w₀ * T.l ^ 2 * bR (T.X z), fun z ↦ T.d ^ 2 * z 1 +
      2 * T.d * (T.σ * (T.w₀ * T.l) * bf (T.X z)) * t] : Fin 2 → ℝ² → ℝ) j := Fin.forall_fin_two.2
    ⟨.of_forall fun z ↦ by simp [cV], hev.mono fun z hz ↦ by simp [cV, hz.1]⟩
  rw [qs_congr e1 e2]
  have k1 := ((h1.const_mul t).const_mul T.d).add (hf.const_mul (T.σ * (T.w₀ * T.l)))
  have k2 := hR.const_mul (T.w₀ * T.l ^ 2)
  have k3 := (h1.const_mul (T.d ^ 2)).add
      (((hf.const_mul (T.σ * (T.w₀ * T.l))).const_mul (2 * T.d)).mul_const t)
  have k1' : fderiv ℝ (fun z ↦ T.d * (t * z 1) + T.σ * (T.w₀ * T.l) * bf (T.X z)) q = _ := k1.fderiv
  have k2' : fderiv ℝ (fun z ↦ T.w₀ * T.l ^ 2 * bR (T.X z)) q = _ := k2.fderiv
  have k3' : fderiv ℝ (fun z ↦ T.d ^ 2 * z 1 + 2 * T.d * (T.σ * (T.w₀ * T.l) * bf (T.X z)) * t) q =
      _ := k3.fderiv
  rw [qs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [k1', k2', k3']
  simp only [add_apply, smul_apply, smul_eq_mul, show ∀ j, co j d = d j from fun _ ↦ rfl]
  field_simp
  linear_combination (-(T.d ^ 2 * d 1 ^ 2)) * ht2 - (T.l ^ 2 * bb (T.X q) ^ 2 * d 0 ^ 2) * hσ

end Th

end Confinement
