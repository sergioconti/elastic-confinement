/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.CapLift
import Confinement.Strips.BoxTwo

/-!
# The filled boxes in the tooth

[CM], Section 6.1. The filling lemma in the four boxes, in the coordinates of the tooth (`Th.fill`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Bx

/-! ### The distance to the exact sides -/

/-- The distance to the exact sides. -/
noncomputable def hh (i : Bool) (z : ℝ²) : ℝ := bif i then min (1 - |z 0|) (z 1) else 1 - |z 0|

section

variable {ι ν : Type} {B : Kind ι ν} {p : Par}

lemma h_le (hB : B.Ok) {z : ℝ²} (hz : z ∈ Rect.Ω B.h₀) : (B.data p).h z ≤ 1 - |z 0| := by
  have hf : ∀ x : ℝ, (x = -1 ∨ x = 1) → !₂[x, z 1] ∈ (B.data p).ex := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hB.foot z hz x hx
    exact mem_iUnion.2 ⟨i, hi⟩
  have hd : ∀ x : ℝ, ‖z - !₂[x, z 1]‖ ≤ |z 0 - x| := fun x ↦ by
    refine (vec_norm_le _).trans ?_
    change |z 0 - x| + |z 1 - z 1| ≤ _
    simp
  rcases le_total 0 (z 0) with h | h
  · refine (infDist_le_dist_of_mem (hf 1 (.inr rfl))).trans ?_
    rw [dist_eq_norm]
    refine (hd 1).trans ?_
    rw [abs_of_nonpos (by linarith [hz.1.2]), abs_of_nonneg h]
    linarith
  · refine (infDist_le_dist_of_mem (hf (-1) (.inl rfl))).trans ?_
    rw [dist_eq_norm]
    refine (hd (-1)).trans ?_
    rw [abs_of_nonneg (by linarith [hz.1.1]), abs_of_nonpos h]
    linarith

lemma le_h (hB : B.Ok) {z : ℝ²} (hz : z ∈ Rect.Ω B.h₀) {m : ℝ} (h0 : m ≤ 1 - |z 0|)
    (h1 : ∀ i, ∀ q ∈ sd (B.φ i), |q 0| = 1 ∨ m ≤ |z 1 - q 1|) : m ≤ (B.data p).h z := by
  obtain ⟨i₀, hi₀⟩ := hB.foot z hz 1 (.inr rfl)
  refine (le_infDist ⟨_, mem_iUnion.2 ⟨i₀, hi₀⟩⟩).2 fun q hq ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq
  rw [dist_eq_norm]
  have g0 : |z 0 - q 0| ≤ ‖z - q‖ := abs_coord_le (z - q) 0
  have g1 : |z 1 - q 1| ≤ ‖z - q‖ := abs_coord_le (z - q) 1
  rcases h1 i q hi with h | h
  · have := abs_sub_abs_le_abs_sub (q 0) (z 0)
    rw [abs_sub_comm] at this
    linarith
  · linarith

end

lemma h_M (p : Par) {z : ℝ²} (hz : z ∈ Rect.Ω (-3)) : (boxM.data p).h z = hh false z := by
  refine le_antisymm (h_le boxM_ok hz) (le_h boxM_ok hz le_rfl fun i q hq ↦ .inl ?_)
  have hm := mem_sd q
  cases i <;> simp only [boxM, hm] at hq <;> rw [hq.1] <;> simp

lemma h_E (p : Par) {z : ℝ²} (hz : z ∈ Rect.Ω 0) : (boxE.data p).h z = hh true z := by
  have hz' : 0 < z 1 := hz.2.1
  refine le_antisymm (le_min (h_le boxE_ok hz) ?_)
    (le_h boxE_ok hz (min_le_left _ _) fun i q hq ↦ ?_)
  · have h1 : (!₂[z 0, 0] : ℝ²) ∈ (boxE.data p).ex := by
      refine mem_iUnion.2 ?_
      have hm := mem_sd (!₂[z 0, 0] : ℝ²)
      rcases le_total (z 0) (-(1 / 2)) with h | h
      · exact ⟨.a, hm.2.2.2.2.1.2 ⟨rfl, hz.1.1.le, h⟩⟩
      rcases le_total (z 0) (1 / 2) with h' | h'
      · exact ⟨.b, hm.2.2.2.2.2.1.2 ⟨rfl, h, h'⟩⟩
      · exact ⟨.c, hm.2.2.2.2.2.2.2 ⟨rfl, h', hz.1.2.le⟩⟩
    refine (infDist_le_dist_of_mem h1).trans ?_
    rw [dist_eq_norm]
    refine (vec_norm_le _).trans ?_
    change |z 0 - z 0| + |z 1 - 0| ≤ _
    rw [sub_self, abs_zero, zero_add, sub_zero, abs_of_pos hz']
  · have hm := mem_sd q
    have key : |q 0| = 1 ∨ q 1 = 0 := by
      cases i <;> simp only [boxE, hm] at hq
      · left; rw [hq.1]; simp
      · left; rw [hq.1]; simp
      · exact .inr hq.1
      · exact .inr hq.1
      · exact .inr hq.1
    refine key.imp id fun h ↦ ?_
    rw [h, sub_zero, abs_of_pos hz']
    exact min_le_right _ _

/-! ### The filling lemma in both boxes -/

/-- The lower end of the box. -/
noncomputable def h0 (i : Bool) : ℝ := bif i then 0 else -3

/-- The output of the filling lemma which is used below. -/
structure Filled (c C A L r : ℝ) (i : Bool) (p : Par) (G : ℝ² → ℝ) (V : Fin 2 → ℝ² → ℝ) : Prop where
  lG : ∀ q q', |G q - G q'| ≤ L * ‖q - q'‖
  lV : ∀ j q q', |V j q - V j q'| ≤ L * ‖q - q'‖
  seam : ∀ q : ℝ², ∀ s : ℝ, (s = 1 ∨ s = -1) → |q 0| = 1 → h0 i ≤ q 1 → q 1 ≤ 3 → 0 ≤ s * q 1 →
    G q = gF s p q ∧ ∀ j, V j q = vF s j p q
  bot : i = true →
    ∀ q : ℝ², |q 0| ≤ 1 → q 1 = 0 → G q = bf (q 0) ∧ ∀ j, V j q = if j = 0 then bR (q 0) else 0
  free : ∀ q : ℝ², ∀ s : ℝ, (s = 1 ∨ s = -1) → (i = true → s = 1) → |q 0| < 1 → 3 - r < s * q 1 →
    s * q 1 ≤ 3 → G q = gF s p q ∧ ∀ j, V j q = vF s j p q
  /-- at the end the values agree with the ones of the cylinder to second order -/
  side : i = true → ∀ q ∈ Rect.Ω (h0 i), |q 0| ≤ 3 / 8 → |G q - bf (q 0)| ≤ A * q 1 ^ 2
  /-- second-order agreement with the crease at the seams, and with the cylinder at the end, except
  in the corners -/
  touchS : ∀ q : ℝ², ∀ s : ℝ, (s = 1 ∨ s = -1) → |q 0| = 1 → h0 i < q 1 → q 1 < 3 → 0 < s * q 1 →
    ∀ᶠ z in 𝓝 q, z ∈ Rect.Ω (h0 i) → |G z - gC s p z| ≤ A * (1 - |z 0|) ^ 2
  touchE : i = true → ∀ q : ℝ², |q 0| < 1 → |q 0| ≠ 1 / 2 → q 1 = 0 →
    ∀ᶠ z in 𝓝 q, z ∈ Rect.Ω (h0 i) → |G z - bf (z 0)| ≤ A * z 1 ^ 2
  diff : ∀ q ∈ Rect.Ω (h0 i), DifferentiableAt ℝ G q
  hess : ∀ q ∈ Rect.Ω (h0 i), ∀ q' ∈ Rect.Ω (h0 i), ‖fderiv ℝ G q - fderiv ℝ G q'‖ ≤ A * ‖q - q'‖
  defect : ∀ᵐ q, q ∈ Rect.Ω (h0 i) →
    ∀ d : ℝ², c * hh i q ^ 2 * ‖d‖ ^ 2 ≤ qs G V q d ∧ qs G V q d ≤ C * hh i q ^ 2 * ‖d‖ ^ 2

/-- The filling lemma for both kinds of boxes. -/
lemma filled_of {ι ν : Type} {B : Kind ι ν} (hB : B.Ok) {i : Bool} (hi : B.h₀ = h0 i)
    (hd : ∀ p, ∀ z ∈ Rect.Ω (h0 i), (B.data p).h z = hh i z)
    (hΦ : ∀ x s : ℝ, |x| ≤ 1 → (s = 1 ∨ s = -1) → (i = true → s = 1) → (!₂[x, s * 3] : ℝ²) ∈ B.Φ)
    (he : i = true → ∀ c, IsE c → ∃ j, B.φ j = c) (hq : ∀ e s,
    (s = 1 ∨ s = -1) → (i = true → s = 1) → ∃ j, IsS (B.φ j) ∧ se (B.φ j) = e ∧ sg (B.φ j) = s) :
    ∃ δ₀ c C A L r : ℝ, 0 < δ₀ ∧ 0 < c ∧ 0 < C ∧ 0 < A ∧ 0 < L ∧ (0 < r ∧ r ≤ 1) ∧
    ∀ p : Par, (i = true → p.Flat) → p.δ ≤ δ₀ → ∃ G V, Filled c C A L r i p G V := by
  obtain ⟨δ₀, t, c, C, A, L, h1, h2, h3, H⟩ := fill_box hB
  have h03 : h0 i < 3 := by cases i <;> norm_num [h0]
  refine ⟨δ₀, c, max C 1, max A 1 + 8 * (L + 1) / t, L + 1,
    min t 1, h1, h3, by positivity, by positivity, by positivity,
    ⟨by positivity, min_le_right _ _⟩, fun p hp hδ ↦ ?_⟩
  have hf : B.Fits p := fun h ↦ hp (by
    rw [hi] at h
    cases i
    · norm_num [h0] at h
    · rfl)
  obtain ⟨G, V, lG, lV, bd, fr, sd', df, hs, qd⟩ := H p hf hδ
  rw [hi] at bd fr sd' df hs qd
  have fr' : ∀ q : ℝ², q 1 = 3 ∨ q 1 = h0 i ∨ |q 0| = 1 → |q 0| ≤ 1 → h0 i ≤ q 1 → q 1 ≤ 3 →
      q ∈ frontier (Rect.Ω (h0 i)) := fun q hq a b c ↦ by
      rw [Rect.frontier_eq h03]
      refine ⟨⟨abs_le.1 a, b, c⟩, ?_⟩
      rcases hq with h | h | h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl h))
      · rcases (abs_eq zero_le_one).1 h with h | h
        · exact .inr (.inl h)
        · exact .inl h
  have vl : ∀ q j, (V q = !₂[B.Vb 0 p q, B.Vb 1 p q]) → comps V j q = B.Vb j p q := fun q j h ↦ by
    rw [comps, h]
    revert j
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  refine ⟨G, comps V, ⟨fun q q' ↦ ?_, fun j q q' ↦ ?_, fun q s hs1 h h0' h3 hsq ↦ ?_,
    fun hit q h h0' ↦ ?_, fun q s hs1 his h h0' h3 ↦ ?_, fun hit q hq hX ↦ ?_,
    fun q s hs1 h h1' h3 hsq ↦ ?_, fun hit q h h2' h0' ↦ ?_, df, fun q hq q' hq' ↦ ?_, ?_⟩⟩
  · have := lG.dist_le_mul q q'
    rw [Real.dist_eq, dist_eq_norm] at this
    exact this.trans (by gcongr; linarith)
  · have := (lip_comps lV j).dist_le_mul q q'
    rw [Real.dist_eq, dist_eq_norm] at this
    exact this.trans (by gcongr; linarith)
  · obtain ⟨b, hb⟩ := ps_or ((abs_eq zero_le_one).1 h).symm
    obtain ⟨b1, b2⟩ := bd q (fr' q (.inr (.inr h)) h.le h0' h3)
    have hl : -3 ≤ q 1 := le_trans (by cases i <;> norm_num [h0]) h0'
    have hU : q ∈ U := ⟨by rw [h]; norm_num, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    obtain ⟨e1, e2⟩ := hB.b_seam p q hU b hb
    obtain ⟨a1, a2⟩ := F_seam p hs1 hb hU hsq
    exact ⟨b1.trans (e1.trans a1.symm), fun j ↦ (vl q j b2).trans ((e2 j).trans (a2 j).symm)⟩
  · subst hit
    obtain ⟨b1, b2⟩ := bd q (fr' q (.inr (.inl h0')) h h0'.ge (by linarith))
    obtain ⟨e1, e2, e3⟩ := hB.b_end hi p (hp rfl) q h0'
    refine ⟨b1.trans e1, fun j ↦ (vl q j b2).trans ?_⟩
    revert j
    exact Fin.forall_fin_two.2 ⟨e2, e3⟩
  · have hr := min_le_right t 1
    have hr' := min_le_left t 1
    have h5 : h0 i ≤ q 1 ∧ |q 1| ≤ 3 := by
      cases i
      · rcases hs1 with rfl | rfl <;> refine ⟨?_, abs_le.2 ⟨?_, ?_⟩⟩ <;>
          simp only [h0, Bool.cond_false] <;> linarith
      · obtain rfl := his rfl
        refine ⟨?_, abs_le.2 ⟨?_, ?_⟩⟩ <;> simp only [h0, Bool.cond_true] <;> linarith
    have h6 := abs_le.1 h5.2
    rcases h3.lt_or_eq with h4 | h4
    · by_cases h7 : q 1 = 3
      · exact absurd (by rcases hs1 with rfl | rfl <;> linarith) h4.ne
      have h8 : q 1 ≠ h0 i := by
        intro h8
        cases i
        · rw [h8] at h4 h0'
          rcases hs1 with rfl | rfl <;> simp only [h0, Bool.cond_false] at h4 h0' <;> linarith
        · obtain rfl := his rfl
          rw [h8] at h0'
          simp only [h0, Bool.cond_true] at h0'
          linarith
      have hz : q ∈ Rect.Ω (h0 i) :=
        ⟨abs_lt.1 h, lt_of_le_of_ne h5.1 h8.symm, lt_of_le_of_ne h6.2 h7⟩
      have hn : q ∈ (B.data p).nearΦ t := ⟨!₂[q 0, s * 3], hΦ _ s h.le hs1 his, by
        refine (vec_norm_le _).trans_lt ?_
        change |q 0 - q 0| + |q 1 - s * 3| < t
        rw [sub_self, abs_zero, zero_add, abs_lt]
        rcases hs1 with rfl | rfl <;> constructor <;> linarith⟩
      obtain ⟨b1, b2⟩ := fr q hz hn
      rw [(GF_eq (B := B) (p := p) hs1 (by linarith : 0 < s * q 1)).self_of_nhds] at b1
      rw [(VF_eq (B := B) (p := p) hs1 (by linarith : 0 < s * q 1)).self_of_nhds] at b2
      refine ⟨b1, fun j ↦ ?_⟩
      rw [comps, b2]
      exact congrFun (congrFun (comps_VF (s := s) p) j) q
    · have hfr : q ∈ frontier (Rect.Ω (h0 i)) := by
        rcases hs1 with rfl | rfl
        · exact fr' q (.inl (by linarith)) h.le h5.1 h6.2
        · have h8 : i = false := by
            cases i
            · rfl
            · exact absurd (his rfl) (by norm_num)
          subst h8
          exact fr' q (.inr (.inl (by simp only [h0, Bool.cond_false]; linarith))) h.le h5.1 h6.2
      obtain ⟨b1, b2⟩ := bd q hfr
      obtain ⟨e1, e2⟩ := hB.b_free p q (by rw [hi]; exact hfr) s hs1 (by linarith)
      exact ⟨b1.trans e1, fun j ↦ (vl q j b2).trans (e2 j)⟩
  · subst hit
    obtain ⟨j, hj⟩ := he rfl .e₂ (by simp [IsE])
    obtain ⟨x1, x2⟩ := abs_le.1 hX
    have hy : 0 < q 1 := hq.2.1
    have hL : (0 : ℝ) ≤ L := L.2
    have hbf : bf (q 0) = 1 / 4 - q 0 ^ 2 / 2 := by
      rcases bump_cases (q 0) with h | h | h | h | h
      · linarith
      · linarith
      · exact h.2.1
      · linarith
      · linarith
    rcases lt_or_ge (q 1) (t / 8) with h | h
    · obtain ⟨-, -, -, -, -, ⟨f0, f1⟩, -⟩ := Rect.loc_eq q
      have h4 := sd' j q hq
      rw [hj, f0, f1] at h4
      have h5 : ln Rect.Pc.e₂ = 1 := rfl
      rw [h5] at h4
      have h6 := (h4 (by nlinarith) (by nlinarith) (by linarith)).1
      have e : (B.data p).gw j q = bf (q 0) := by
        rw [hbf]
        have := gw_end p Rect.Pc.e₂ (.inr (.inl rfl)) q
        rw [← hj] at this
        refine this.trans ?_
        rw [hj]
        rfl
      rw [e] at h6
      refine h6.trans ?_
      have : A ≤ max A 1 + 8 * (L + 1) / t :=
        (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
      gcongr
    · obtain ⟨b1, -⟩ := bd !₂[q 0, 0] (fr' _ (.inr (.inl rfl)) (by change |q 0| ≤ 1; linarith)
          (le_of_eq rfl) (by change (0 : ℝ) ≤ 3; norm_num))
      obtain ⟨e1, -, -⟩ := hB.b_end hi p (hp rfl) !₂[q 0, 0] rfl
      have h4 := lG.dist_le_mul q !₂[q 0, 0]
      rw [Real.dist_eq, dist_eq_norm, b1, e1] at h4
      have h5 : ‖q - !₂[q 0, 0]‖ ≤ q 1 := by
        refine (vec_norm_le _).trans (le_of_eq ?_)
        change |q 0 - q 0| + |q 1 - 0| = _
        rw [sub_self, abs_zero, zero_add, sub_zero, abs_of_pos hy]
      have h6 : q 1 ≤ 8 / t * q 1 ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        nlinarith
      calc |G q - bf (q 0)| ≤ L * q 1 := h4.trans (by gcongr)
        _ ≤ (L + 1) * (8 / t * q 1 ^ 2) := by gcongr; linarith
        _ = 8 * (L + 1) / t * q 1 ^ 2 := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · -- the seams
    obtain ⟨b, hb⟩ := ps_or ((abs_eq zero_le_one).1 h).symm
    have his : i = true → s = 1 := fun hit ↦ by
      subst hit
      rcases hs1 with h | h
      · exact h
      · rw [h] at hsq
        simp only [h0, Bool.cond_true] at h1'
        linarith
    obtain ⟨j, hj, hj1, hj2⟩ := hq b s hs1 his
    have hU : q ∈ U := ⟨by rw [h]; norm_num,
        abs_lt.2 ⟨by have : -3 ≤ h0 i := (by cases i <;> norm_num [h0]); linarith, by linarith⟩⟩
    have hqb : ps b * q 0 = 1 := by rw [hb, ps_sq]
    have c0 : ContinuousAt (fun z : ℝ² ↦ ps b * z 0) q :=
      (continuous_const.mul (co 0).continuous).continuousAt
    have c1 : ContinuousAt (fun z : ℝ² ↦ s * z 1) q :=
      (continuous_const.mul (co 1).continuous).continuousAt
    have hs3 : s * q 1 < 3 := by
      rcases hs1 with rfl | rfl
      · linarith
      · have : -3 ≤ h0 i := by cases i <;> norm_num [h0]
        linarith
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = min (min (t * (s * q 1 / 2)) (t * ((3 - s * q 1) / 2))) t := ⟨_, rfl⟩
    have hμ0 : 0 < μ := by
      rw [hμ]
      have : 0 < 3 - s * q 1 := by linarith
      positivity
    have e1 : ∀ᶠ z : ℝ² in 𝓝 q, 1 - μ < ps b * z 0 :=
      c0.eventually (lt_mem_nhds (by change _ < ps b * q 0; rw [hqb]; linarith))
    have e2 : ∀ᶠ z : ℝ² in 𝓝 q, 1 / 4 < ps b * z 0 :=
      c0.eventually (lt_mem_nhds (by change _ < ps b * q 0; rw [hqb]; norm_num))
    have e3 : ∀ᶠ z : ℝ² in 𝓝 q, s * q 1 / 2 < s * z 1 := c1.eventually (lt_mem_nhds (by linarith))
    have e4 : ∀ᶠ z : ℝ² in 𝓝 q, s * z 1 < s * q 1 + (3 - s * q 1) / 2 :=
      c1.eventually (gt_mem_nhds (by linarith))
    filter_upwards [e1, e2, e3, e4, isOpen_U.mem_nhds hU] with z z1 z2 z3 z4 z5 hz
    have hx : 1 - |z 0| = 1 - ps b * z 0 := by
      cases b
      · rw [show ps false = -1 from rfl] at z2 ⊢
        rw [abs_of_neg (by linarith)]
        ring
      · rw [show ps true = 1 from rfl] at z2 ⊢
        rw [abs_of_pos (by linarith)]
        ring
    have hl : (Rect.fr (B.φ j)).loc z 1 = 1 - ps b * z 0 ∧ (Rect.fr (B.φ j)).loc z 0 = s * z 1 ∧
        ln (B.φ j) = 3 := by
      have hl := Rect.loc_eq z
      rw [← hj1, ← hj2]
      generalize B.φ j = c at hj
      cases c <;> simp only [IsS, reduceCtorEq, or_true, or_false] at hj <;>
        simp only [hl, ps, se, sg, ln, Bool.cond_true, Bool.cond_false] <;>
          refine ⟨by ring, by ring, trivial⟩
    have m1 : μ ≤ t * (s * q 1 / 2) := by rw [hμ]; exact (min_le_left _ _).trans (min_le_left _ _)
    have m2 : μ ≤ t * ((3 - s * q 1) / 2) := by
      rw [hμ]; exact (min_le_left _ _).trans (min_le_right _ _)
    have m3 : μ ≤ t := by rw [hμ]; exact min_le_right _ _
    have n1 : t * (s * q 1 / 2) ≤ t * (s * z 1) := by gcongr
    have n2 : t * ((3 - s * q 1) / 2) ≤ t * (3 - s * z 1) := by gcongr; linarith
    have key := (sd' j z hz (by rw [hl.1, hl.2.1]; linarith)
        (by rw [hl.1, hl.2.1, hl.2.2]; linarith) (by rw [hl.1]; linarith)).1
    have hg : (B.data p).gw j z = gC s p z := by
      refine (gw_seam p _ hj z).trans ?_
      rw [hj1, hj2]
      exact (p.ex s hs1 b z z5 z2.le).1.symm
    rw [hl.1, hg, ← hx] at key
    refine key.trans ?_
    have hL : (0 : ℝ) ≤ L := L.2
    have : A ≤ max A 1 + 8 * (L + 1) / t :=
      (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
    gcongr
  · -- the end
    subst hit
    have hL : (0 : ℝ) ≤ L := L.2
    have hA' : A ≤ max A 1 + 8 * (L + 1) / t :=
      (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨x1, x2⟩ := abs_lt.1 h
    have c0 : ContinuousAt (fun z : ℝ² ↦ z 0) q := (co 0).continuous.continuousAt
    have c1 : ContinuousAt (fun z : ℝ² ↦ z 1) q := (co 1).continuous.continuousAt
    -- the piece, its interval, and the values
    obtain ⟨c, hc, α, β', hα, hβ', hαβ⟩ :
        ∃ c, IsE c ∧ ∃ α β : ℝ, α < q 0 ∧ q 0 < β ∧ ∀ z : ℝ², α < z 0 → z 0 < β →
        qf c (z 0) = bf (z 0) ∧ (Rect.fr c).loc z 1 = z 1 ∧ min (z 0 - α) (β - z 0) ≤
        (Rect.fr c).loc z 0 ∧ min (z 0 - α) (β - z 0) ≤ ln c - (Rect.fr c).loc z 0 := by
      rcases lt_or_ge (q 0) (-(1 / 2)) with h4 | h4
      · refine ⟨.e₁, by simp [IsE], -1, -(1 / 2), x1, h4, fun z a b ↦ ?_⟩
        have hl := Rect.loc_eq z
        refine ⟨?_, by simp only [hl], ?_, ?_⟩
        · rcases bump_cases (z 0) with h | h | h | h | h
          · linarith
          · rw [h.2.1, qf]; ring
          all_goals linarith
        · simp only [hl]
          exact (min_le_left _ _).trans (by linarith)
        · simp only [hl, ln]
          exact (min_le_right _ _).trans (by linarith)
      rcases lt_or_ge (1 / 2) (q 0) with h5 | h5
      · refine ⟨.e₃, by simp [IsE], 1 / 2, 1, h5, x2, fun z a b ↦ ?_⟩
        have hl := Rect.loc_eq z
        refine ⟨?_, by simp only [hl], ?_, ?_⟩
        · rcases bump_cases (z 0) with h | h | h | h | h
          · linarith
          · linarith
          · linarith
          · rw [h.2.1, qf]
          · linarith
        · simp only [hl]
          exact (min_le_right _ _).trans (by linarith)
        · simp only [hl, ln]
          exact (min_le_left _ _).trans (by linarith)
      · have h6 : -(1 / 2) < q 0 := lt_of_le_of_ne h4 fun e ↦ h2' (by rw [← e]; norm_num)
        have h7 : q 0 < 1 / 2 := lt_of_le_of_ne h5 fun e ↦ h2' (by rw [e]; norm_num)
        refine ⟨.e₂, by simp [IsE], -(1 / 2), 1 / 2, h6, h7, fun z a b ↦ ?_⟩
        have hl := Rect.loc_eq z
        refine ⟨?_, by simp only [hl], ?_, ?_⟩
        · rcases bump_cases (z 0) with h | h | h | h | h
          · linarith
          · linarith
          · rw [h.2.1, qf]
          · linarith
          · linarith
        · simp only [hl]
          exact (min_le_left _ _).trans (by linarith)
        · simp only [hl, ln]
          exact (min_le_right _ _).trans (by linarith)
    obtain ⟨j, hj⟩ := he rfl c hc
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = min (q 0 - α) (β' - q 0) / 2 := ⟨_, rfl⟩
    have hμ0 : 0 < μ := by
      rw [hμ]
      exact div_pos (lt_min (by linarith) (by linarith)) two_pos
    have m1 : 2 * μ ≤ q 0 - α := by rw [hμ]; linarith [min_le_left (q 0 - α) (β' - q 0)]
    have m2 : 2 * μ ≤ β' - q 0 := by rw [hμ]; linarith [min_le_right (q 0 - α) (β' - q 0)]
    have e1 : ∀ᶠ z : ℝ² in 𝓝 q, q 0 - μ < z 0 := c0.eventually (lt_mem_nhds (by linarith))
    have e2 : ∀ᶠ z : ℝ² in 𝓝 q, z 0 < q 0 + μ := c0.eventually (gt_mem_nhds (by linarith))
    have e3 : ∀ᶠ z : ℝ² in 𝓝 q, z 1 < min (t * μ) t :=
      c1.eventually (gt_mem_nhds (by change q 1 < _; rw [h0']; positivity))
    filter_upwards [e1, e2, e3] with z z1 z2 z3 hz
    obtain ⟨a1, a2, a3, a4⟩ := hαβ z (by linarith) (by linarith)
    have a5 : μ ≤ min (z 0 - α) (β' - z 0) := le_min (by linarith) (by linarith)
    have a6 : t * μ ≤ t * (Rect.fr c).loc z 0 := by gcongr; linarith
    have a7 : t * μ ≤ t * (ln c - (Rect.fr c).loc z 0) := by gcongr; linarith
    have a8 := lt_min_iff.1 z3
    have key := (sd' j z hz (by rw [hj, a2]; linarith) (by rw [hj, a2]; linarith)
        (by rw [hj, a2]; linarith)).1
    have hg : (B.data p).gw j z = bf (z 0) := by
      have h8 : IsE (B.φ j) := by rw [hj]; exact hc
      refine (gw_end p _ h8 z).trans ?_
      rw [hj, a1]
    rw [hg, hj, a2] at key
    exact key.trans (by gcongr)
  · exact (hs q hq q' hq').trans (by
          gcongr
          exact (le_max_left _ _).trans (le_add_of_nonneg_right (by have := L.2; positivity)))
  · filter_upwards [qd] with q hq hq1 d
    obtain ⟨a, b⟩ := hq hq1 d
    rw [hd p q hq1] at a b
    exact ⟨a, b.trans (by gcongr; exact le_max_left _ _)⟩

lemma filled (i : Bool) :
    ∃ δ₀ c C A L r : ℝ, 0 < δ₀ ∧ 0 < c ∧ 0 < C ∧ 0 < A ∧ 0 < L ∧ (0 < r ∧ r ≤ 1) ∧
    ∀ p : Par, (i = true → p.Flat) → p.δ ≤ δ₀ → ∃ G V, Filled c C A L r i p G V := by
  cases i
  · refine filled_of boxM_ok rfl (fun p z hz ↦ h_M p hz) (fun x s hx hs _ ↦ ?_)
      (fun h ↦ absurd h (by decide)) fun e s hs _ ↦ ?_
    · rcases hs with rfl | rfl
      · exact ⟨.inl (one_mul 3), hx⟩
      · exact ⟨.inr (neg_one_mul 3), hx⟩
    · rcases hs with rfl | rfl <;> cases e
      · exact ⟨.a, by simp [IsS, boxM], rfl, rfl⟩
      · exact ⟨.c, by simp [IsS, boxM], rfl, rfl⟩
      · exact ⟨.b, by simp [IsS, boxM], rfl, rfl⟩
      · exact ⟨.d, by simp [IsS, boxM], rfl, rfl⟩
  · refine filled_of boxE_ok rfl (fun p z hz ↦ h_E p hz) (fun x s hx _ hs ↦ ?_)
      (fun _ c hc ↦ ?_) fun e s _ hs ↦ ?_
    · rw [hs rfl]
      exact ⟨one_mul 3, hx⟩
    · rcases hc with rfl | rfl | rfl
      · exact ⟨.a, rfl⟩
      · exact ⟨.b, rfl⟩
      · exact ⟨.c, rfl⟩
    · obtain rfl := hs rfl
      cases e
      · exact ⟨.l, by simp [IsS, boxE], rfl, rfl⟩
      · exact ⟨.r, by simp [IsS, boxE], rfl, rfl⟩

end Bx

end Confinement
