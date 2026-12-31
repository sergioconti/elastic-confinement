/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Setup
import Confinement.Junction.Adm

/-!
# Filling a junction

[CM], Lemma 7.1, for all configurations close to a given reference triangle: the filling lemma is
applied in the triangle between the outermost rulings of the three strips. The condition on the
sizes of the teeth does not depend on their number.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Jt

variable {Z : Type}

/-- At each corner the first piece of one side and the last piece of the preceding side agree to
first order. -/
def Match (M : Fin 3 → ℕ) (G : Fin 3 → ℕ → Z × ℝ² → ℝ) (W : Fin 3 → ℕ → Z × ℝ² → ℝ²)
    (l : Fin 3 → ℕ → Z → ℝ² × ℝ) (z : Z) : Prop := ∀ i, let X := cQ M l z i
    G i 0 (z, X) = G (i + 2) (M (i + 2)) (z, X) ∧ W i 0 (z, X) = W (i + 2) (M (i + 2)) (z, X) ∧
      fderiv ℝ (fun y ↦ G i 0 (z, y)) X = fderiv ℝ (fun y ↦ G (i + 2) (M (i + 2)) (z, y)) X ∧
      fderiv ℝ (fun y ↦ W i 0 (z, y)) X = fderiv ℝ (fun y ↦ W (i + 2) (M (i + 2)) (z, y)) X

/-- **The pair in the junction.** It continues the exact pairs `G i k`, `W i k` given on the sides,
and its defect is comparable to `h² Id`, with `h` the distance to the boundary. -/
structure Filled (s c C K : ℝ) (L : ℝ≥0) (M : Fin 3 → ℕ) (Q t : Fin 3 → ℝ²) (σ : Fin 3 → ℕ → ℝ)
    (G : Fin 3 → ℕ → ℝ² → ℝ) (W : Fin 3 → ℕ → ℝ² → ℝ²) (Gf : ℝ² → ℝ) (Vf : ℝ² → ℝ²) : Prop where
  lipG : LipschitzWith L Gf
  lipV : LipschitzWith L Vf
  val : ∀ i, ∀ k ≤ M i, ∀ x, σ i k ≤ x → x ≤ σ i (k + 1) →
    Gf (Q i + x • t i) = G i k (Q i + x • t i) ∧ Vf (Q i + x • t i) = W i k (Q i + x • t i)
  near : ∀ i, ∀ k ≤ M i, ∀ X ∈ Om Q t,
    ht Q t i X < s * (al Q t i X - σ i k) → ht Q t i X < s * (σ i (k + 1) - al Q t i X) →
    ht Q t i X < s → |Gf X - G i k X| ≤ K * ht Q t i X ^ 2 ∧ ‖Vf X - W i k X‖ ≤ K * ht Q t i X ^ 2
  diff : ∀ X ∈ Om Q t, DifferentiableAt ℝ Gf X
  grad : ∀ X ∈ Om Q t, ∀ Y ∈ Om Q t, ‖fderiv ℝ Gf X - fderiv ℝ Gf Y‖ ≤ K * ‖X - Y‖
  two : ∀ᵐ X, X ∈ Om Q t → ∀ d : ℝ², c * infDist X (frontier (Om Q t)) ^ 2 * ‖d‖ ^ 2 ≤
    qs Gf (comps Vf) X d ∧ qs Gf (comps Vf) X d ≤ C * infDist X (frontier (Om Q t)) ^ 2 * ‖d‖ ^ 2

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z₀ : Z}

variable {g : ℝ} {n : Fin 3 → ℕ} {a : Fin 3 → ℝ}
  {A P τ : Fin 3 → ℝ²} {r : ℝ} {G : Fin 3 → ℕ → Z × ℝ² → ℝ}
  {W : Fin 3 → ℕ → Z × ℝ² → ℝ²} {l : Fin 3 → ℕ → Z → ℝ² × ℝ} (S : Setup g n a A P τ r z₀ G W l)

include S

/-- (H1) and the curvatures on all pieces. -/
theorem Setup.sides {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝 z₀, ∀ i : Ix (nM n), ∃ κ μ : ℝ → ℝ,
    let p := cQ (nM n) l z i.1 + cσ (nM n) l z i.1 i.2 • ct (nM n) l z i.1
    let ℓ := cσ (nM n) l z i.1 (i.2 + 1) - cσ (nM n) l z i.1 i.2
    Side 100 ℓ (fun q ↦ G i.1 i.2 (z, un (ct (nM n) l z i.1) q + p))
    (fun q ↦ fr (ct (nM n) l z i.1) (W i.1 i.2 (z, un (ct (nM n) l z i.1) q + p))) κ μ ∧
    ∀ x, 0 ≤ x → x ≤ ℓ → |κ x - Jp.cc i.2 / a i.1| ≤ ε ∧ |μ x| ≤ ε := by
  have L := S.lines
  refine eventually_all.2 fun i ↦ ?_
  have hi : (i.2 : ℕ) ≤ nM n i.1 := by omega
  obtain ⟨k1, k2, k3, k4, k5⟩ := kn_spec (by rw [nM]; omega) hi
  have a0 := S.ref.a_pos i.1
  have s1 := cσ_at L i.1 (k := i.2) (by omega)
  have s2 := cσ_at L i.1 (k := i.2 + 1) (by omega)
  have q0 := cQ_at L i.1
  have t0 := ct_at L i.1
  have hp : ContinuousAt (fun z ↦ cQ (nM n) l z i.1 + cσ (nM n) l z i.1 i.2 • ct (nM n) l z i.1)
      z₀ := q0.1.add (s1.1.smul t0.1)
  have ep : cQ (nM n) l z₀ i.1 + cσ (nM n) l z₀ i.1 i.2 • ct (nM n) l z₀ i.1 =
      P i.1 + (a i.1 * kn (nM n i.1) i.2) • τ i.1 := by
    rw [q0.2.1, s1.2.1, t0.2]
  have k6 : kn (nM n i.1) i.2 ≤ 2 * (2 * n i.1 + 1) := by rw [← nM_cast]; linarith
  have h1 :=
    fam_side (S.fam i.1) (S.ref.tri.nt i.1) (S.a_ge i.1) (S.a_le i.1) (k := i.2) hi hp t0.1 t0.2 (by
      rw [ep, inner_add_right, S.mid, real_inner_smul_right, real_inner_self_eq_norm_sq,
        S.ref.tri.nt]
      change _ = a i.1 * (kn (nM n i.1) i.2 - _)
      ring) (fun q hq ↦ by
      rw [ep, mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_un (S.ref.tri.nt i.1)]
      have h2 :=
        S.point_mem i.1 (s := a i.1 * kn (nM n i.1) i.2) (by positivity) (by rw [mul_comm]; gcongr)
      linarith [mem_closedBall_zero_iff.1 hq]) hε
  have h2 : ∀ᶠ z in 𝓝 z₀, cσ (nM n) l z i.1 (i.2 + 1) - cσ (nM n) l z i.1 i.2 < 5 / 2 :=
    (s2.1.sub s1.1).eventually (gt_mem_nhds (by
    change cσ (nM n) l z₀ i.1 (i.2 + 1) - cσ (nM n) l z₀ i.1 i.2 < 5 / 2
    rw [s1.2.1, s2.2.1, ← mul_sub]
    have h3 : kn (nM n i.1) (i.2 + 1) - kn (nM n i.1) i.2 ≤ 1 := by
      linarith [(abs_le.1 k1).1, (abs_le.1 k2).2]
    have h4 : a i.1 * (kn (nM n i.1) (i.2 + 1) - kn (nM n i.1) i.2) ≤ 2 * 1 :=
      mul_le_mul (S.a_le i.1) h3 (by linarith) (by norm_num)
    linarith))
  filter_upwards [h1, h2] with z h1 h2
  obtain ⟨κ, μ, h3, h4⟩ :=
    h1 _ (show sideN 100 (cσ (nM n) l z i.1 (i.2 + 1) - cσ (nM n) l z i.1 i.2) ⊆ closedBall 0 4
      from fun q hq ↦ by
    rw [mem_closedBall_zero_iff]
    refine (vec_norm_le q).trans ?_
    have := abs_lt.2 (⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ : -(3 : ℝ) < q 0 ∧ q 0 < 3)
    linarith [hq.2])
  exact ⟨κ, μ, h3, fun x h0 h1 ↦ h4 x ⟨by linarith, by linarith⟩⟩

/-- The pieces agree at the knots. -/
theorem Setup.knots : ∀ᶠ z in 𝓝 z₀, ∀ i : Fin 3, ∀ k ∈ Finset.range (nM n i),
    let X := cQ (nM n) l z i + cσ (nM n) l z i (k + 1) • ct (nM n) l z i
    G i k (z, X) = G i (k + 1) (z, X) ∧ W i k (z, X) = W i (k + 1) (z, X) ∧
      fderiv ℝ (fun y ↦ G i k (z, y)) X = fderiv ℝ (fun y ↦ G i (k + 1) (z, y)) X ∧
      fderiv ℝ (fun y ↦ W i k (z, y)) X = fderiv ℝ (fun y ↦ W i (k + 1) (z, y)) X := by
  have L := S.lines
  refine eventually_all.2 fun i ↦ (Finset.eventually_all _).2 fun k hk ↦ ?_
  have hk' := Finset.mem_range.1 hk
  have s1 := cσ_at L i (k := k + 1) (by omega)
  have q0 := cQ_at L i
  have t0 := ct_at L i
  obtain ⟨-, -, -, k4, k5⟩ := kn_spec (M := nM n i) (k := k + 1) (by omega) (by omega)
  obtain ⟨-, -, k3, -, -⟩ := kn_spec (M := nM n i) (k := k + 1) (by omega) (by omega)
  have a0 := S.ref.a_pos i
  have h1 : ∀ᶠ z in 𝓝 z₀, ‖cQ (nM n) l z i + cσ (nM n) l z i (k + 1) • ct (nM n) l z i‖ < r :=
    (q0.1.add (s1.1.smul t0.1)).norm.eventually (gt_mem_nhds (by
      change ‖cQ (nM n) l z₀ i + cσ (nM n) l z₀ i (k + 1) • ct (nM n) l z₀ i‖ < r
      rw [q0.2.1, s1.2.1, t0.2]
      have h6 : kn (nM n i) (k + 1) ≤ 2 * (2 * n i + 1) := by rw [← nM_cast]; linarith
      have h2 :=
        S.point_mem i (s := a i * kn (nM n i) (k + 1)) (by positivity) (by rw [mul_comm]; gcongr)
      linarith))
  filter_upwards [h1, (S.fam i).contact k hk', lines_tri L] with z h1 h2 ⟨_, _, h3, _⟩
  refine h2 _ (mem_closedBall_zero_iff.2 h1.le) ?_
  have h4 := h3 i (k + 1) (by omega)
  rw [inner_add_right, real_inner_smul_right, cσ, div_mul_cancel₀ _ h4.ne']
  ring

omit S

/-- **[CM], Lemma 7.1**, close to a reference triangle. The threshold for the ratio of the sizes of
the teeth depends only on the angles. -/
theorem junction_local {g : ℝ} (hg : 0 < g) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : Fin 3 → ℕ) (a : Fin 3 → ℝ)
    (A P τ : Fin 3 → ℝ²) (r : ℝ) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (z₀ : Z)
    (G : Fin 3 → ℕ → Z × ℝ² → ℝ) (W : Fin 3 → ℕ → Z × ℝ² → ℝ²) (l : Fin 3 → ℕ → Z → ℝ² × ℝ),
    Setup g n a A P τ r z₀ G W l → (∀ i, |1 / a i - 1 / a (i + 1)| ≤ ε₀) →
    ∃ (s c C K : ℝ) (L : ℝ≥0), 0 < s ∧ 0 < c ∧ ∀ᶠ z in 𝓝 z₀, Match (nM n) G W l z →
    ∃ (Gf : ℝ² → ℝ) (Vf : ℝ² → ℝ²), Filled s c C K L (nM n) (cQ (nM n) l z) (ct (nM n) l z)
    (cσ (nM n) l z) (fun i k X ↦ G i k (z, X)) (fun i k X ↦ W i k (z, X)) Gf Vf := by
  obtain ⟨M, hM, HA⟩ :=
    adm (g := g / 2) (d := 1 / 8) (M₀ := 100) (by positivity) (by norm_num) (by norm_num)
  obtain ⟨μ₀, r₁, hμ₀, hr₁, HF⟩ := PolyData.filling (M := M) (by linarith)
  refine ⟨μ₀ / 2, by positivity, fun n a A P τ r Z _ _ z₀ G W l S ha ↦ ?_⟩
  obtain ⟨m₀, hm₀, hm⟩ := gm_unif S.ref hr₁
  obtain ⟨Lm, hLm⟩ : ∃ Lm, Lm = ∑ i, (nM n i : ℝ) * a i + 1 := ⟨_, rfl⟩
  have hLi : ∀ i, (nM n i : ℝ) * a i < Lm := fun i ↦ by
    have h1 : ∀ j ∈ Finset.univ, 0 ≤ (nM n j : ℝ) * a j :=
      fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (S.ref.a_pos j).le
    have := Finset.single_le_sum h1 (Finset.mem_univ i)
    rw [hLm]
    linarith
  have hL0 : 0 < Lm := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (S.ref.a_pos 0).le) (hLi 0)
  obtain ⟨s, c, C, K, L, hs, hc, HF⟩ := HF (4 * Lm / (g / 2)) m₀ (by positivity) hm₀
  refine ⟨s, c, C, K, L, hs, hc, ?_⟩
  have LL := S.lines
  have h5 : ∀ᶠ z in 𝓝 z₀, ∀ i, cl (nM n) l z i < Lm := eventually_all.2 fun i ↦
    (cl_at LL i).1.eventually (gt_mem_nhds (by simp only; rw [(cl_at LL i).2]; exact hLi i))
  have h6 : ∀ᶠ z in 𝓝 z₀, ∀ i j : Ix (nM n), _ :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ S.chord hm i j
  filter_upwards [lines_tri LL, S.sides (ε := μ₀ / 4) (by positivity), S.knots, h5, h6]
      with z ⟨H, C', _, _⟩ h2 h3 h5 h6 hMa
  choose κ μ hS hκ using h2
  obtain ⟨D, hD⟩ : ∃ D, D = dat (cQ (nM n) l z) (ct (nM n) l z) H.nt (nM n) (cσ (nM n) l z)
      (fun i X ↦ G i.1 i.2 (z, X)) (fun i X ↦ W i.1 i.2 (z, X)) κ μ := ⟨_, rfl⟩
  have hv : ∀ v, G (D.fst v).1.1 (D.fst v).1.2 (z, (D.fr (D.fst v)).p) =
      G (D.snd v).1.1 (D.snd v).1.2 (z, (D.fr (D.fst v)).p) ∧ W (D.fst v).1.1 (D.fst v).1.2
      (z, (D.fr (D.fst v)).p) = W (D.snd v).1.1 (D.snd v).1.2 (z, (D.fr (D.fst v)).p) ∧
      fderiv ℝ (fun X ↦ G (D.fst v).1.1 (D.fst v).1.2 (z, X)) (D.fr (D.fst v)).p =
      fderiv ℝ (fun X ↦ G (D.snd v).1.1 (D.snd v).1.2 (z, X)) (D.fr (D.fst v)).p ∧
      fderiv ℝ (fun X ↦ W (D.fst v).1.1 (D.fst v).1.2 (z, X)) (D.fr (D.fst v)).p =
      fderiv ℝ (fun X ↦ W (D.snd v).1.1 (D.snd v).1.2 (z, X)) (D.fr (D.fst v)).p := by
    subst hD
    rintro (i | ⟨i, k⟩)
    · have h := hMa i
      have e : ((dat (cQ (nM n) l z) (ct (nM n) l z) H.nt (nM n) (cσ (nM n) l z)
          (fun i X ↦ G i.1 i.2 (z, X)) (fun i X ↦ W i.1 i.2 (z, X)) κ μ).fr (⟨i, 0⟩, false)).p =
          cQ (nM n) l z i := by
        rw [end_eq]
        simp [C'.zero]
      change let X := ((dat _ _ _ _ _ _ _ κ μ).fr (⟨i, 0⟩, false)).p; G i 0 (z, X) =
          G (i + 2) (nM n (i + 2)) (z, X) ∧ W i 0 (z, X) = W (i + 2) (nM n (i + 2)) (z, X) ∧
          fderiv ℝ (fun y ↦ G i 0 (z, y)) X = fderiv ℝ (fun y ↦ G (i + 2) (nM n (i + 2)) (z, y)) X ∧
          fderiv ℝ (fun y ↦ W i 0 (z, y)) X = fderiv ℝ (fun y ↦ W (i + 2) (nM n (i + 2)) (z, y)) X
      rw [e]
      exact h
    · obtain ⟨b1, b2, b3, b4⟩ := h3 i k (Finset.mem_range.2 k.2)
      exact ⟨b1.symm, b2.symm, b3.symm, b4.symm⟩
  have hlen : ∀ i : Ix (nM n), 0 ≤ cσ (nM n) l z i.1 (i.2 + 1) - cσ (nM n) l z i.1 i.2 := fun i ↦ by
    linarith [C'.gap i.1 i.2 (by omega)]
  have hcurv : ∀ v, |D.κe (D.fst v) 0 - D.ς v * D.κe (D.snd v) 0| ≤ μ₀ := by
    subst hD
    rintro (i | ⟨i, k⟩)
    · have b1 := (hκ ⟨i, 0⟩ 0 le_rfl (hlen _)).1
      have b2 := (hκ ⟨i + 2, Fin.last _⟩
          (cσ (nM n) l z (i + 2) (nM n (i + 2) + 1) - cσ (nM n) l z (i + 2) (nM n (i + 2)) - 0)
          (by rw [sub_zero]; exact hlen ⟨i + 2, Fin.last _⟩) (by rw [sub_zero]; exact le_rfl)).1
      have b3 := ha (i + 2)
      rw [(cyc i).1] at b3
      have c1 : Jp.cc (nM n (i + 2)) = 1 := by
        rw [Jp.cc, ite_eq_left ⟨2 * n (i + 2) + 1, by rw [nM]; ring⟩]
      have c0 : Jp.cc 0 = 1 := by simp [Jp.cc]
      simp only [Fin.val_last, Fin.val_zero, c1, c0] at b1 b2
      change |κ ⟨i, 0⟩ 0 - 1 * κ ⟨i + 2, Fin.last _⟩
        (cσ (nM n) l z (i + 2) (nM n (i + 2) + 1) - cσ (nM n) l z (i + 2) (nM n (i + 2)) - 0)| ≤ μ₀
      rw [abs_le] at b1 b2 b3 ⊢
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
    · have b1 := (hκ ⟨i, k.succ⟩ 0 le_rfl (hlen _)).1
      have b2 := (hκ ⟨i, k.castSucc⟩ (cσ (nM n) l z i (k + 1) - cσ (nM n) l z i k - 0)
        (by rw [sub_zero]; exact hlen ⟨i, k.castSucc⟩) (by rw [sub_zero]; exact le_rfl)).1
      simp only [Fin.val_succ, Fin.val_castSucc, Jp.cc_succ, neg_div] at b1 b2
      change |κ ⟨i, k.succ⟩ 0 -
        -1 * κ ⟨i, k.castSucc⟩ (cσ (nM n) l z i (k + 1) - cσ (nM n) l z i k - 0)| ≤ μ₀
      rw [abs_le] at b1 b2 ⊢
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have hker : ∀ e : Ix (nM n) × Bool, |D.me e 0| ≤ μ₀ := by
    subst hD
    rintro ⟨i, b⟩
    cases b
    · exact (hκ i 0 le_rfl (hlen _)).2.trans (by linarith)
    · change |-μ i (cσ (nM n) l z i.1 (i.2 + 1) - cσ (nM n) l z i.1 i.2 - 0)| ≤ μ₀
      rw [abs_neg, sub_zero]
      exact (hκ i _ (hlen _) le_rfl).2.trans (by linarith)
  have hsd : ∀ i, ∀ X ∈ sd (cQ (nM n) l z) (ct (nM n) l z) (nM n) (cσ (nM n) l z) i,
      D.Gb X = G i.1 i.2 (z, X) ∧ D.Vb X = W i.1 i.2 (z, X) := by
    subst hD
    exact fun i X hX ↦
        ⟨bdv_eq (nt := H.nt) (B := fun i X ↦ G i.1 i.2 (z, X)) H C' (fun v ↦ (hv v).1) hX,
        bdv_eq (nt := H.nt) (B := fun i X ↦ W i.1 i.2 (z, X)) H C' (fun v ↦ (hv v).2.1) hX⟩
  have hch : ∀ p ∈ frontier (Om (cQ (nM n) l z) (ct (nM n) l z)),
      ∀ p' ∈ frontier (Om (cQ (nM n) l z) (ct (nM n) l z)),
      r₁ ≤ ‖p - p'‖ → m₀ ≤ Gam D.Gb (comps D.Vb) p p' := fun p hp p' hp' hr ↦ by
    rw [bdry_eq H C', mem_iUnion] at hp hp'
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hp'
    have e := sd_point H hi
    have e' := sd_point H hj
    have h7 := h6 i j _ _ hi.2.1 hi.2.2 hj.2.1 hj.2.2
    simp only at h7
    rw [← e, ← e'] at h7
    rw [Gam_eq, (hsd i p hi).1, (hsd i p hi).2, (hsd j p' hj).1, (hsd j p' hj).2]
    exact h7 hr
  have hadm : D.Admissible M (4 * Lm / (g / 2)) μ₀ r₁ m₀ := by
    subst hD
    exact HA Lm μ₀ r₁ m₀ _ _ H.nt _ _ _ _ _ κ μ H C' (fun i ↦ (h5 i).le) hS hv hcurv
      (fun v ↦ ⟨hker _, hker _⟩) hch
  obtain ⟨Gf, Vf, f1, f2, f3, -, f5, f6, f7, f8⟩ := HF _ _ D μ₀ le_rfl hadm
  have eΩ : D.Ω = Om (cQ (nM n) l z) (ct (nM n) l z) := by rw [hD]; rfl
  have eh : ∀ X, D.h X = infDist X (frontier (Om (cQ (nM n) l z) (ct (nM n) l z))) := fun X ↦ by
    have : D.ex = frontier (Om (cQ (nM n) l z) (ct (nM n) l z)) := by
      rw [bdry_eq H C', hD]
      exact iUnion_congr fun i ↦ side_eq i
    rw [PolyData.h, this]
  rw [eΩ] at f3 f5 f6 f7 f8
  refine ⟨Gf, Vf, f1, f2, fun i k hk x h0 h1 ↦ ?_, fun i k hk X hX h0 h1 h7 ↦ ?_, f6, f7, ?_⟩
  · have hm' : cQ (nM n) l z i + x • ct (nM n) l z i ∈
        sd (cQ (nM n) l z) (ct (nM n) l z) (nM n) (cσ (nM n) l z) ⟨i, k, Nat.lt_succ_of_le hk⟩ := by
      obtain ⟨e1, e2, -⟩ := H.point i x
      exact ⟨e1, by rw [e2]; exact h0, by rw [e2]; exact h1⟩
    have hf :
        cQ (nM n) l z i + x • ct (nM n) l z i ∈ frontier (Om (cQ (nM n) l z) (ct (nM n) l z)) := by
      rw [bdry_eq H C', mem_iUnion]
      exact ⟨_, hm'⟩
    obtain ⟨e1, e2⟩ := f3 _ hf
    obtain ⟨e3, e4⟩ := hsd _ _ hm'
    exact ⟨e1.trans e3, e2.trans e4⟩
  · have hl := loc_eq (nt := H.nt) (Q := cQ (nM n) l z) (σ := cσ (nM n) l z)
        (⟨i, k, Nat.lt_succ_of_le hk⟩ : Ix (nM n)) X
    have h8 := f5 ⟨i, k, Nat.lt_succ_of_le hk⟩ X hX
    subst hD
    rw [gw_eq, Vw_eq] at h8
    change (Fr _ _ H.nt _ _ _).loc X 1 < s * (Fr _ _ H.nt _ _ _).loc X 0 →
      (Fr _ _ H.nt _ _ _).loc X 1 < s * ((cσ (nM n) l z i (k + 1) - cσ (nM n) l z i k) -
      (Fr _ _ H.nt _ _ _).loc X 0) → (Fr _ _ H.nt _ _ _).loc X 1 < s →
      |Gf X - G i k (z, X)| ≤ K * (Fr _ _ H.nt _ _ _).loc X 1 ^ 2 ∧
      ‖Vf X - W i k (z, X)‖ ≤ K * (Fr _ _ H.nt _ _ _).loc X 1 ^ 2 at h8
    rw [hl.1, hl.2] at h8
    refine h8 h0 ?_ h7
    simp only
    rw [show cσ (nM n) l z i (k + 1) - cσ (nM n) l z i k - (al (cQ (nM n) l z) (ct (nM n) l z) i X -
      cσ (nM n) l z i k) = cσ (nM n) l z i (k + 1) - al (cQ (nM n) l z) (ct (nM n) l z) i X by ring]
    exact h1
  · simpa only [eh] using f8

end Jt

end Confinement
