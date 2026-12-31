/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.BoxPair
import Confinement.Strips.Rect

/-!
# The chord condition in the boxes

[CM], Section 6.1, assumption (H4). For the reference data the chord condition is verified in
`Boxes.lean`. By compactness it holds with a uniform constant if two points have a distance at least
`r₁`, and it is stable under small changes of the data.
-/

open Set Filter Topology

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Bx

open Box

lemma Gam_eq (G : ℝ² → ℝ) (Z : Fin 2 → ℝ² → ℝ) (q q' : ℝ²) :
    Gam G Z q q' = Gm (q 0) (q 1) (G q) (Z 0 q) (Z 1 q) (q' 0) (q' 1) (G q') (Z 0 q') (Z 1 q') := by
  rw [Gam, Gm]
  ring

lemma Gm_symm (X η g v w X' η' g' v' w' : ℝ) :
    Gm X η g v w X' η' g' v' w' = Gm X' η' g' v' w' X η g v w := by
  rw [Gm, Gm]
  ring

lemma Ωc_sub {h₀ : ℝ} (hh : -3 ≤ h₀) : Rect.Ωc h₀ ⊆ U :=
  fun q hq ↦ ⟨abs_lt.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
    abs_lt.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩

lemma UC.continuousOn {F : Par → ℝ² → ℝ} (h : UC F) (p : Par) : ContinuousOn (F p) U := by
  obtain ⟨K, hK, hF⟩ := h
  refine (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun q hq q' hq' ↦ ?_).continuousOn
  rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, dist_eq_norm]
  exact (hF p).1.2 q hq q' hq'

/-- **Compactness and stability.** -/
theorem chord_uniform {h₀ : ℝ} (hh : -3 ≤ h₀) {G : Par → ℝ² → ℝ} {Z : Fin 2 → Par → ℝ² → ℝ}
    (hG : UC G) (hZ : ∀ j, UC (Z j)) {S : Set ℝ²} (hS : IsClosed S) (hSΩ : S ⊆ Rect.Ωc h₀)
    (h : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → 0 < Gam (G .ref) (fun j ↦ Z j .ref) q q')
    {r₁ : ℝ} (hr : 0 < r₁) : ∃ m₀ δ₀ : ℝ, 0 < m₀ ∧ 0 < δ₀ ∧ ∀ p : Par,
    p.δ ≤ δ₀ → ∀ q ∈ S, ∀ q' ∈ S, r₁ ≤ ‖q - q'‖ → m₀ ≤ Gam (G p) (fun j ↦ Z j p) q q' := by
  have hSU : S ⊆ U := hSΩ.trans (Ωc_sub hh)
  have hSc : IsCompact S := Rect.isCompact.of_isClosed_subset hS hSΩ
  -- the difference of the data
  obtain ⟨C, hC, hdiff⟩ : ∃ C : ℝ, 0 < C ∧ ∀ p : Par, ∀ q ∈ S, ∀ q' ∈ S,
      |Gam (G p) (fun j ↦ Z j p) q q' - Gam (G .ref) (fun j ↦ Z j .ref) q q'| ≤ C * p.δ := by
    obtain ⟨A, hA, hA'⟩ := hG
    obtain ⟨B₀, hB₀, hB₀'⟩ := hZ 0
    obtain ⟨B₁, hB₁, hB₁'⟩ := hZ 1
    refine ⟨16 * B₀ + 16 * B₁ + 8 * (A * A), by positivity, fun p q hq q' hq' ↦ ?_⟩
    have hd := p.hδ
    have hn := Rect.diam hh (hSΩ hq) (hSΩ hq')
    have x0 : |q 0 - q' 0| ≤ 8 := (abs_coord_le (q - q') 0).trans hn
    have x1 : |q 1 - q' 1| ≤ 8 := (abs_coord_le (q - q') 1).trans hn
    have t : ∀ (F : Par → ℝ² → ℝ) (K : ℝ), (∀ q ∈ U, |F p q - F .ref q| ≤ K * p.δ) →
        |(F p q - F p q') - (F .ref q - F .ref q')| ≤ 2 * (K * p.δ) := fun F K hF ↦ by
      rw [show (F p q - F p q') - (F .ref q - F .ref q') =
        (F p q - F .ref q) - (F p q' - F .ref q') by ring]
      linarith [abs_sub (F p q - F .ref q) (F p q' - F .ref q'), hF q (hSU hq), hF q' (hSU hq')]
    have t0 := t _ _ (hB₀' p).2
    have t1 := t _ _ (hB₁' p).2
    have t2 := t _ _ (hA' p).2
    have b1 : |G p q - G p q'| ≤ 2 * A := by
      linarith [abs_sub (G p q) (G p q'), (hA' p).1.1 q (hSU hq), (hA' p).1.1 q' (hSU hq')]
    have b2 : |G .ref q - G .ref q'| ≤ 2 * A := by
      linarith [abs_sub (G .ref q) (G .ref q'), (hA' .ref).1.1 q (hSU hq),
        (hA' .ref).1.1 q' (hSU hq')]
    have m0 := mul_le_mul t0 x0 (abs_nonneg _) (by positivity)
    have m1 := mul_le_mul t1 x1 (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul t2 ((abs_add_le (G p q - G p q') (G .ref q - G .ref q')).trans
        (add_le_add b1 b2)) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at m0 m1 m2
    have m0' := abs_le.1 m0
    have m1' := abs_le.1 m1
    have m2' := abs_le.1 m2
    rw [Gam, Gam, abs_le]
    constructor <;> nlinarith
  -- the minimum
  set T : Set (ℝ² × ℝ²) := (S ×ˢ S) ∩ {x | r₁ ≤ ‖x.1 - x.2‖} with hT
  have hTc : IsCompact T := (hSc.prod hSc).inter_right (isClosed_le continuous_const (by fun_prop))
  have hcont : ContinuousOn (fun x : ℝ² × ℝ² ↦ Gam (G .ref) (fun j ↦ Z j .ref) x.1 x.2) T := by
    have c1 : ∀ {F : Par → ℝ² → ℝ}, UC F → ContinuousOn (fun x : ℝ² × ℝ² ↦ F .ref x.1) T := fun hF ↦
      (hF.continuousOn _).comp continuous_fst.continuousOn fun x hx ↦ hSU hx.1.1
    have c2 : ∀ {F : Par → ℝ² → ℝ}, UC F → ContinuousOn (fun x : ℝ² × ℝ² ↦ F .ref x.2) T := fun hF ↦
      (hF.continuousOn _).comp continuous_snd.continuousOn fun x hx ↦ hSU hx.1.2
    have c3 : ∀ i : Fin 2, ContinuousOn (fun x : ℝ² × ℝ² ↦ x.1 i - x.2 i) T := fun i ↦ by fun_prop
    exact ((((c1 (hZ 0)).sub (c2 (hZ 0))).mul (c3 0)).add
      (((c1 (hZ 1)).sub (c2 (hZ 1))).mul (c3 1))).sub (((c1 hG).sub (c2 hG)).pow 2)
  have hm : ∃ m, 0 < m ∧ ∀ x ∈ T, m ≤ Gam (G .ref) (fun j ↦ Z j .ref) x.1 x.2 := by
    rcases T.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx ↦ by simp [he] at hx⟩
    · obtain ⟨x, hx, hmin⟩ := hTc.exists_isMinOn hne hcont
      refine ⟨_, h x.1 hx.1.1 x.2 hx.1.2 fun e ↦ ?_, fun y hy ↦ hmin hy⟩
      have h1 : r₁ ≤ ‖x.1 - x.2‖ := hx.2
      rw [e, sub_self, norm_zero] at h1
      linarith
  obtain ⟨m, hm0, hm⟩ := hm
  refine ⟨m / 2, m / (2 * C), by positivity, by positivity, fun p hp q hq q' hq' hn ↦ ?_⟩
  have h1 := hm (q, q') ⟨⟨hq, hq'⟩, hn⟩
  have h2 := (abs_le.1 (hdiff p q hq q' hq')).1
  have h3 : C * p.δ ≤ m / 2 := by
    calc _ ≤ C * (m / (2 * C)) := by gcongr
      _ = _ := by field_simp
  dsimp only at h1
  linarith

/-! ### The reference data -/

lemma ref_F {s : ℝ} (hs : s = 1 ∨ s = -1)
    (q : ℝ²) : gF s .ref q = s * (q 1 ^ 2 / 2) + s * (bf (q 0) / 2) ∧
    vF s 0 .ref q = Rm (q 0) ∧ vF s 1 .ref q = q 1 ^ 3 / 3 + bf (q 0) * q 1 := by
  have h5 : ∀ s x, (Par.ref).P s x = 0 := fun _ _ ↦ rfl
  have h6 : ∀ s j x, (Par.ref).Q s j x = 0 := fun _ _ _ ↦ rfl
  have h7 : ∀ j x, fderiv ℝ ((Par.ref).P s) x (e j) = 0 := fun j x ↦ by
    change fderiv ℝ (fun _ : ℝ² ↦ (0 : ℝ)) x (e j) = 0
    rw [fderiv_const_apply]
    rfl
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by rw [gF, gC, h5, add_zero], ?_, ?_⟩
  · rw [vF, vC, dC, h6, h7]
    simp
  · rw [vF, vC, dC, h6, h7]
    simp only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    linear_combination (bf (q 0) * q 1) * hs2

lemma ref_ip (q : ℝ²) :
    ip sG .ref q = eb (q 1) ∧ ip (sV 0) .ref q = 0 ∧ ip (sV 1) .ref q = q 1 ^ 3 / 3 := by
  have h : ∀ b, (Par.ref).N b = ⟨1, 0, 0, 0, 0, 0, 0⟩ := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ip, sG, sV, h, eb, ite_true,
    show (1 : Fin 2) ≠ 0 from by decide, ite_false, inv_one] <;> ring

lemma ref_ip' (x y : ℝ) : ip sG .ref !₂[x, y] = eb y ∧ ip (sV 0) .ref !₂[x, y] = 0 ∧
    ip (sV 1) .ref !₂[x, y] = y ^ 3 / 3 := ref_ip _

lemma ref_F' {s : ℝ} (hs : s = 1 ∨ s = -1)
    (x y : ℝ) : gF s .ref !₂[x, y] = s * (y ^ 2 / 2) + s * (bf x / 2) ∧
    vF s 0 .ref !₂[x, y] = Rm x ∧ vF s 1 .ref !₂[x, y] = y ^ 3 / 3 + bf x * y := ref_F hs _

lemma ref_E (q : ℝ²) : gE .ref q = eb (q 1) + bf (q 0) * (1 - q 1 / 6) ∧
    vE 0 .ref q = bR (q 0) * (1 - q 1 / 3) + Rm (q 0) * (q 1 / 3) ∧
    vE 1 .ref q = q 1 ^ 3 / 3 + bf (q 0) * q 1 := by
  obtain ⟨h1, h2, h3⟩ := ref_ip q
  obtain ⟨k1, k2, k3⟩ := ref_ip' (q 0) 3
  obtain ⟨m1, m2, m3⟩ := ref_F' (.inl rfl) (q 0) 3
  have e3 : eb 3 = 9 / 2 := by rw [eb]; norm_num
  simp only [gE, vE, aE, bE, h1, h2, h3, k1, k2, k3, m1, m2, m3, e3, ite_true,
    show (1 : Fin 2) ≠ 0 from by decide, ite_false]
  simp only [Matrix.cons_val_zero]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma ref_M (q : ℝ²) : gM .ref q = eb (q 1) + bf (q 0) * (q 1 / 6) ∧ vM 0 .ref q = Rm (q 0) ∧
    vM 1 .ref q = q 1 ^ 3 / 3 + bf (q 0) * q 1 := by
  obtain ⟨h1, h2, h3⟩ := ref_ip q
  obtain ⟨k1, k2, k3⟩ := ref_ip' (q 0) 3
  obtain ⟨l1, l2, l3⟩ := ref_ip' (q 0) (-3)
  obtain ⟨m1, m2, m3⟩ := ref_F' (.inl rfl) (q 0) 3
  obtain ⟨n1, n2, n3⟩ := ref_F' (.inr rfl) (q 0) (-3)
  have e3 : eb 3 = 9 / 2 := by rw [eb]; norm_num
  have e5 : eb (-3) = -(9 / 2) := by rw [eb]; norm_num
  simp only [gM, vM, bM, h1, h2, h3, k1, k2, k3, l1, l2, l3, m1, m2, m3, n1, n2, n3, e3, e5,
    ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
  simp only [Matrix.cons_val_zero]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma seam_val {X : ℝ} (h : X = -1 ∨ X = 1) : bf X = 0 ∧ Rm X = bR X := by
  obtain ⟨a1, a2, a3, -, a5, -, a7, -⟩ := bump_one
  rcases h with rfl | rfl
  · exact ⟨a5, by rw [Rm_one.2, a7]⟩
  · exact ⟨a1, by rw [Rm_one.1, a3]⟩

lemma eb3 : eb 3 = 9 / 2 ∧ eb (-3) = -(9 / 2) := by
  have : eb 3 = 9 / 2 := by
    rw [eb_pos (by norm_num)]
    norm_num
  exact ⟨this, by rw [eb_neg, this]⟩

set_option maxHeartbeats 1000000 in
-- one proof for all pairs of sides of the box
/-- **(H4)** for the reference data in the box at the end. -/
theorem pos_E {q q' : ℝ²} (hq : q ∈ frontier (Rect.Ω 0)) (hq' : q' ∈ frontier (Rect.Ω 0))
    (hne : q ≠ q') : 0 < Gam (gE .ref) (fun j ↦ vE j .ref) q q' := by
  rw [Rect.frontier_eq (by norm_num)] at hq hq'
  obtain ⟨⟨hX, hY⟩, hq⟩ := hq
  obtain ⟨⟨hX', hY'⟩, hq'⟩ := hq'
  have hne' : q 0 ≠ q' 0 ∨ q 1 ≠ q' 1 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hne (by ext i; fin_cases i; exacts [h.1, h.2])
  rw [Gam_eq]
  obtain ⟨a1, a2, a3⟩ := ref_E q
  obtain ⟨b1, b2, b3⟩ := ref_E q'
  rw [a1, a2, a3, b1, b2, b3]
  have seamv : ∀ q : ℝ², (q 0 = -1 ∨ q 0 = 1) → eb (q 1) + bf (q 0) * (1 - q 1 / 6) = eb (q 1) ∧
      bR (q 0) * (1 - q 1 / 3) + Rm (q 0) * (q 1 / 3) = bR (q 0) ∧
      q 1 ^ 3 / 3 + bf (q 0) * q 1 = q 1 ^ 3 / 3 := fun q h ↦ by
    rw [(seam_val h).1, (seam_val h).2]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have endv : ∀ q : ℝ², q 1 = 0 → eb (q 1) + bf (q 0) * (1 - q 1 / 6) = bf (q 0) ∧
      bR (q 0) * (1 - q 1 / 3) + Rm (q 0) * (q 1 / 3) = bR (q 0) ∧
      q 1 ^ 3 / 3 + bf (q 0) * q 1 = 0 := fun q h ↦ by
    rw [h, eb]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have topv : ∀ q : ℝ², q 1 = 3 → eb (q 1) + bf (q 0) * (1 - q 1 / 6) = gf (q 0) ∧
      bR (q 0) * (1 - q 1 / 3) + Rm (q 0) * (q 1 / 3) = Rm (q 0) ∧
      q 1 ^ 3 / 3 + bf (q 0) * q 1 = wf (q 0) := fun q h ↦ by
    rw [h, eb3.1, gf, wf]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have cl : ∀ q : ℝ², (q 0 = -1 ∨ q 0 = 1 ∨ q 1 = 0 ∨ q 1 = 3) →
      (q 0 = -1 ∨ q 0 = 1) ∨ q 1 = 0 ∨ q 1 = 3 := fun q h ↦ by tauto
  rcases cl q hq with h | h | h <;> rcases cl q' hq' with h' | h' | h'
  · rw [(seamv q h).1, (seamv q h).2.1, (seamv q h).2.2, (seamv q' h').1, (seamv q' h').2.1,
      (seamv q' h').2.2]
    exact seam_seam h h' hne'
  · rw [(seamv q h).1, (seamv q h).2.1, (seamv q h).2.2, (endv q' h').1, (endv q' h').2.1,
      (endv q' h').2.2, Gm_symm, h']
    exact end_seam hX' h hY.1 (by rw [h'] at hne'; exact hne'.imp Ne.symm id)
  · rw [(seamv q h).1, (seamv q h).2.1, (seamv q h).2.2, (topv q' h').1, (topv q' h').2.1,
      (topv q' h').2.2, Gm_symm, h']
    exact free_seam hX' h ⟨by linarith [hY.1], hY.2⟩ (by rw [h'] at hne'; exact hne'.imp Ne.symm id)
  · rw [(endv q h).1, (endv q h).2.1, (endv q h).2.2, (seamv q' h').1, (seamv q' h').2.1,
      (seamv q' h').2.2, h]
    exact end_seam hX h' hY'.1 (by rw [h] at hne'; exact hne'.imp id Ne.symm)
  · rw [(endv q h).1, (endv q h).2.1, (endv q h).2.2, (endv q' h').1, (endv q' h').2.1,
      (endv q' h').2.2, h, h']
    exact end_end hX hX' (hne'.resolve_right (by rw [h, h']; simp))
  · rw [(endv q h).1, (endv q h).2.1, (endv q h).2.2, (topv q' h').1, (topv q' h').2.1,
      (topv q' h').2.2, Gm_symm, h, h']
    exact free_end hX' hX
  · rw [(topv q h).1, (topv q h).2.1, (topv q h).2.2, (seamv q' h').1, (seamv q' h').2.1,
      (seamv q' h').2.2, h]
    exact free_seam hX h' ⟨by linarith [hY'.1], hY'.2⟩
      (by rw [h] at hne'; exact hne'.imp id Ne.symm)
  · rw [(topv q h).1, (topv q h).2.1, (topv q h).2.2, (endv q' h').1, (endv q' h').2.1,
      (endv q' h').2.2, h, h']
    exact free_end hX hX'
  · rw [(topv q h).1, (topv q h).2.1, (topv q h).2.2, (topv q' h').1, (topv q' h').2.1,
      (topv q' h').2.2, h, h']
    exact free_free hX hX' (hne'.resolve_right (by rw [h, h']; simp))

lemma pos_M' {q q' : ℝ²} (hq : q ∈ frontier (Rect.Ω (-3)))
    (hq' : q' ∈ frontier (Rect.Ω (-3))) (hne : q ≠ q') : 0 < Gm (q 0) (q 1)
    (eb (q 1) + bf (q 0) * (q 1 / 6)) (Rm (q 0)) (q 1 ^ 3 / 3 + bf (q 0) * q 1) (q' 0) (q' 1)
    (eb (q' 1) + bf (q' 0) * (q' 1 / 6)) (Rm (q' 0)) (q' 1 ^ 3 / 3 + bf (q' 0) * q' 1) := by
  rw [Rect.frontier_eq (by norm_num)] at hq hq'
  obtain ⟨⟨hX, hY⟩, hq⟩ := hq
  obtain ⟨⟨hX', hY'⟩, hq'⟩ := hq'
  have hne' : q 0 ≠ q' 0 ∨ q 1 ≠ q' 1 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hne (by ext i; fin_cases i; exacts [h.1, h.2])
  have seamv : ∀ q : ℝ², (q 0 = -1 ∨ q 0 = 1) → eb (q 1) + bf (q 0) * (q 1 / 6) = eb (q 1) ∧
      Rm (q 0) = bR (q 0) ∧ q 1 ^ 3 / 3 + bf (q 0) * q 1 = q 1 ^ 3 / 3 := fun q h ↦ by
    rw [(seam_val h).1, (seam_val h).2]
    refine ⟨?_, rfl, ?_⟩ <;> ring
  have botv : ∀ q : ℝ², q 1 = -3 → eb (q 1) + bf (q 0) * (q 1 / 6) = -gf (q 0) ∧
      q 1 ^ 3 / 3 + bf (q 0) * q 1 = -wf (q 0) := fun q h ↦ by
    rw [h, eb3.2, gf, wf]
    constructor <;> ring
  have topv : ∀ q : ℝ², q 1 = 3 → eb (q 1) + bf (q 0) * (q 1 / 6) = gf (q 0) ∧
      q 1 ^ 3 / 3 + bf (q 0) * q 1 = wf (q 0) := fun q h ↦ by
    rw [h, eb3.1, gf, wf]
    constructor <;> ring
  -- the free side below and a seam
  have low : ∀ X X₀ η : ℝ, X ∈ Icc (-1 : ℝ) 1 → (X₀ = -1 ∨ X₀ = 1) → η ∈ Icc (-3 : ℝ) 3 →
      (X ≠ X₀ ∨ η ≠ -3) → 0 < Gm X (-3) (-gf X) (Rm X) (-wf X) X₀ η (eb η) (bR X₀) (η ^ 3 / 3) :=
    fun X X₀ η h1 h2 h3 h4 ↦ by
    have h5 := free_seam (η := -η) h1 h2 ⟨by linarith [h3.2], by linarith [h3.1]⟩
      (h4.imp id fun h h' ↦ h (by linarith))
    rw [← reflect, neg_neg, eb_neg, neg_neg, show -((-η) ^ 3 / 3) = η ^ 3 / 3 by ring] at h5
    exact h5
  have cl : ∀ q : ℝ², (q 0 = -1 ∨ q 0 = 1 ∨ q 1 = -3 ∨ q 1 = 3) →
      (q 0 = -1 ∨ q 0 = 1) ∨ q 1 = -3 ∨ q 1 = 3 := fun q h ↦ by tauto
  rcases cl q hq with h | h | h <;> rcases cl q' hq' with h' | h' | h'
  · rw [(seamv q h).1, (seamv q h).2.1, (seamv q h).2.2, (seamv q' h').1, (seamv q' h').2.1,
      (seamv q' h').2.2]
    exact seam_seam h h' hne'
  · rw [(seamv q h).1, (seamv q h).2.1, (seamv q h).2.2, (botv q' h').1, (botv q' h').2, Gm_symm,
      h']
    exact low _ _ _ hX' h hY (by rw [h'] at hne'; exact hne'.imp Ne.symm id)
  · rw [(seamv q h).1, (seamv q h).2.1, (seamv q h).2.2, (topv q' h').1, (topv q' h').2, Gm_symm,
      h']
    exact free_seam hX' h hY (by rw [h'] at hne'; exact hne'.imp Ne.symm id)
  · rw [(botv q h).1, (botv q h).2, (seamv q' h').1, (seamv q' h').2.1, (seamv q' h').2.2, h]
    exact low _ _ _ hX h' hY' (by rw [h] at hne'; exact hne'.imp id Ne.symm)
  · rw [(botv q h).1, (botv q h).2, (botv q' h').1, (botv q' h').2, h, h', reflect]
    exact free_free hX hX' (hne'.resolve_right (by rw [h, h']; simp))
  · rw [(botv q h).1, (botv q h).2, (topv q' h').1, (topv q' h').2, Gm_symm, h, h']
    exact free_opp _ _
  · rw [(topv q h).1, (topv q h).2, (seamv q' h').1, (seamv q' h').2.1, (seamv q' h').2.2, h]
    exact free_seam hX h' hY' (by rw [h] at hne'; exact hne'.imp id Ne.symm)
  · rw [(topv q h).1, (topv q h).2, (botv q' h').1, (botv q' h').2, h, h']
    exact free_opp _ _
  · rw [(topv q h).1, (topv q h).2, (topv q' h').1, (topv q' h').2, h, h']
    exact free_free hX hX' (hne'.resolve_right (by rw [h, h']; simp))

/-- **(H4)** for the reference data in the box at the change of sign. -/
theorem pos_M {q q' : ℝ²} (hq : q ∈ frontier (Rect.Ω (-3))) (hq' : q' ∈ frontier (Rect.Ω (-3)))
    (hne : q ≠ q') : 0 < Gam (gM .ref) (fun j ↦ vM j .ref) q q' := by
  rw [Gam_eq]
  obtain ⟨a1, a2, a3⟩ := ref_M q
  obtain ⟨b1, b2, b3⟩ := ref_M q'
  simp only [a1, a2, a3, b1, b2, b3]
  exact pos_M' hq hq' hne

end Bx

end Confinement
