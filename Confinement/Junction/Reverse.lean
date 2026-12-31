/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Junction.Family

/-!
# The strip with the opposite orientation

[CM], Section 7.1: the profile of a chain of teeth is symmetric, so the direction of the strip can
be reversed. We also change the space of parameters.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Confinement

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Jt

lemma kn_rev {M k : ℕ} (hk : k ≤ M + 1) : kn M (M + 1 - k) = M - kn M k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    rw [Nat.sub_zero, kn_last, kn_zero, sub_zero]
  rcases Nat.lt_or_ge M k with h' | h'
  · have : k = M + 1 := by omega
    subst this
    rw [Nat.sub_self, kn_zero, kn_last, sub_self]
  · rw [kn, kn, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left h', Nat.cast_sub hk]
    push_cast
    ring

lemma cc_rev {n k : ℕ} (hk : k ≤ 2 * (2 * n + 1)) :
    Jp.cc (2 * (2 * n + 1) - k) = Jp.cc k ∧ Jp.hh (2 * (2 * n + 1) - k) = Jp.hh k := by
  have h : Even (2 * (2 * n + 1) - k) ↔ Even k := by
    rw [Nat.even_sub hk]
    simp
  simp only [Jp.cc, Jp.hh, h, and_self]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z₀ : Z}
variable {n : ℕ} {a : ℝ} {τ A : ℝ²} {r : ℝ} {G : ℕ → Z × ℝ² → ℝ} {W : ℕ → Z × ℝ² → ℝ²}
  {l : ℕ → Z → ℝ² × ℝ}

/-- The strip with the opposite orientation. -/
theorem Fam.rev (F : Fam n a τ A r z₀ G W l) :
    Fam n a (-τ) (A + (a * (2 * (2 * n + 1) / 12)) • τ) r z₀ (fun k ↦ G (2 * (2 * n + 1) - k))
    (fun k ↦ W (2 * (2 * n + 1) - k)) (fun k z ↦ -l (2 * (2 * n + 1) + 1 - k) z) := by
  refine ⟨fun k hk ↦ ?_, fun k _ ↦ (F.cont _ (by omega)).neg, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨U, h1, h2, h3, h4, h5, h6⟩ := F.piece (2 * (2 * n + 1) - k) (by omega)
    refine ⟨U, h1, h2, h3, h4, h5, fun X hX ↦ ?_⟩
    obtain ⟨e1, e2⟩ := h6 X hX
    obtain ⟨c1, c2⟩ := cc_rev hk
    have hy : ⟪τ, X⟫ / a + (2 * n + 1) - ((2 * (2 * n + 1) - k : ℕ) : ℝ) =
        -(⟪-τ, X⟫ / a + (2 * n + 1) - k) := by
      rw [Nat.cast_sub hk, inner_neg_left]
      push_cast
      ring
    rw [hy] at e1 e2
    rw [c1, c2] at e1
    refine ⟨by rw [e1, neg_sq], ?_⟩
    rw [e2, Nat.cast_sub hk]
    push_cast
    module
  · beta_reduce
    rw [F.val _ (by omega), kn_rev hk]
    ext1
    · rfl
    · push_cast
      simp only [Prod.snd_neg]
      ring
  · have h := F.contact (2 * (2 * n + 1) - (k + 1)) (by omega)
    rw [show 2 * (2 * n + 1) - (k + 1) + 1 = 2 * (2 * n + 1) - k by omega] at h
    filter_upwards [h] with z h X hX hl
    rw [show 2 * (2 * n + 1) + 1 - (k + 1) = 2 * (2 * n + 1) - k by omega, Prod.fst_neg,
      Prod.snd_neg, inner_neg_left, neg_inj] at hl
    obtain ⟨h1, h2, h3, h4⟩ := h X hX hl
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

section pull

variable {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

lemma pull_smooth (π : Z' →L[ℝ] Z) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Z × ℝ² → E} {U : Set (Z × ℝ²)} (h : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x : Z' × ℝ² ↦ f (π x.1, x.2)) {x | (π x.1, x.2) ∈ U} :=
  h.comp ((π.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hx ↦ hx

lemma pull_open (π : Z' →L[ℝ] Z) {U : Set (Z × ℝ²)}
    (h : IsOpen U) : IsOpen {x : Z' × ℝ² | (π x.1, x.2) ∈ U} :=
  h.preimage ((π.continuous.comp continuous_fst).prodMk continuous_snd)

/-- The strip as a function of further parameters. -/
theorem Fam.pull {z₀' : Z'} (π : Z' →L[ℝ] Z) (F : Fam n a τ A r (π z₀') G W l) : Fam n a τ A r z₀'
    (fun k x ↦ G k (π x.1, x.2)) (fun k x ↦ W k (π x.1, x.2)) (fun k z ↦ l k (π z)) where
  piece k hk := by
    obtain ⟨U, h1, h2, h3, h4, h5, h6⟩ := F.piece k hk
    exact ⟨{x | (π x.1, x.2) ∈ U}, pull_open π h1, h2, pull_smooth π h3,
      pull_smooth π h4, fun z X hX d ↦ h5 (π z) X hX d, fun X hX ↦ h6 X hX⟩
  cont k hk := ContinuousAt.comp (F.cont k hk) π.continuous.continuousAt
  val k hk := F.val k hk
  contact k hk := π.continuous.continuousAt.eventually (F.contact k hk)

end pull

end Jt

end Confinement
