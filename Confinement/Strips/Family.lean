/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Strips.Ruled
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Integrals which depend on parameters

A family `G u s = ∑ m_k(u) h_k(s)`, with smooth `m_k` and locally bounded `h_k`. Such families are
closed under sums, products and primitives in `s`, and the integrals are smooth functions of `u`.
This is used for the six equations in [CM], Lemma 6.2.
-/

open Set MeasureTheory intervalIntegral
open scoped ContDiff

namespace Confinement

/-- A measurable, locally bounded function. -/
structure LB (h : ℝ → ℝ) : Prop where
  meas : Measurable h
  bdd : ∀ r : ℝ, ∃ S, ∀ s, |s| ≤ r → |h s| ≤ S

namespace LB

variable {g h : ℝ → ℝ}

lemma of_continuous (h1 : Continuous h) : LB h := by
  refine ⟨h1.measurable, fun r ↦ ?_⟩
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn h1.continuousOn
  exact ⟨S, fun s hs ↦ hS s (abs_le.1 hs)⟩

lemma of_bdd (h1 : Measurable h) {S : ℝ} (h2 : ∀ s, |h s| ≤ S) : LB h :=
  ⟨h1, fun _ ↦ ⟨S, fun s _ ↦ h2 s⟩⟩

lemma mul (H : LB g) (H' : LB h) : LB fun s ↦ g s * h s := by
  refine ⟨H.meas.mul H'.meas, fun r ↦ ?_⟩
  obtain ⟨S, hS⟩ := H.bdd r
  obtain ⟨S', hS'⟩ := H'.bdd r
  refine ⟨S * S', fun s hs ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hS s hs) (hS' s hs) (abs_nonneg _) ((abs_nonneg _).trans (hS s hs))

lemma int (H : LB h) (a b : ℝ) : IntervalIntegrable h volume a b := by
  obtain ⟨S, hS⟩ := H.bdd (max |a| |b|)
  refine (intervalIntegrable_const (c := S)).mono_fun' H.meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun s hs ↦ hS s ?_)
  exact abs_le_max_abs_abs (uIoc_subset_uIcc hs).1 (uIoc_subset_uIcc hs).2 |>.trans (by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, max_comm])

lemma prim (H : LB h) (a : ℝ) : LB fun s ↦ ∫ t in a..s, h t :=
  of_continuous (continuous_primitive H.int a)

end LB

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A family with finitely many terms. -/
def Fam (G : U → ℝ → ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (m : ι → U → ℝ) (h : ι → ℝ → ℝ),
    (∀ k, ContDiff ℝ ∞ (m k)) ∧ (∀ k, LB (h k)) ∧ ∀ u s, G u s = ∑ k, m k u * h k s

namespace Fam

variable {G G' : U → ℝ → ℝ}

lemma of_fun {h : ℝ → ℝ} (H : LB h) : Fam fun (_ : U) s ↦ h s := ⟨Unit,
    inferInstance, fun _ _ ↦ 1, fun _ ↦ h, fun _ ↦ contDiff_const, fun _ ↦ H, fun u s ↦ by simp⟩

lemma coef {m : U → ℝ} (H : ContDiff ℝ ∞ m) : Fam fun u (_ : ℝ) ↦ m u := ⟨Unit, inferInstance,
    fun _ ↦ m, fun _ _ ↦ 1, fun _ ↦ H, fun _ ↦ .of_continuous continuous_const, fun u s ↦ by simp⟩

lemma add (H : Fam G) (H' : Fam G') : Fam fun u s ↦ G u s + G' u s := by
  obtain ⟨ι, _, m, h, h1, h2, h3⟩ := H
  obtain ⟨ι', _, m', h', h1', h2', h3'⟩ := H'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim m m', Sum.elim h h', ?_, ?_, fun u s ↦ ?_⟩
  · rintro (k | k)
    exacts [h1 k, h1' k]
  · rintro (k | k)
    exacts [h2 k, h2' k]
  · dsimp only
    rw [h3, h3', Fintype.sum_sum_type]
    rfl

lemma mul (H : Fam G) (H' : Fam G') : Fam fun u s ↦ G u s * G' u s := by
  obtain ⟨ι, _, m, h, h1, h2, h3⟩ := H
  obtain ⟨ι', _, m', h', h1', h2', h3'⟩ := H'
  refine ⟨ι × ι', inferInstance, fun k u ↦ m k.1 u * m' k.2 u, fun k s ↦ h k.1 s * h' k.2 s,
    fun k ↦ (h1 _).mul (h1' _), fun k ↦ (h2 _).mul (h2' _), fun u s ↦ ?_⟩
  dsimp only
  rw [h3, h3', Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  ring

lemma prim (H : Fam G) (a : ℝ) : Fam fun u s ↦ ∫ t in a..s, G u t := by
  obtain ⟨ι, _, m, h, h1, h2, h3⟩ := H
  refine ⟨ι, inferInstance, m, fun k s ↦ ∫ t in a..s, h k t,
    h1, fun k ↦ (h2 k).prim a, fun u s ↦ ?_⟩
  simp only [h3]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ ((h2 k).int a s).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- The integrals are smooth functions of the parameters. -/
lemma contDiff (H : Fam G) (s : ℝ) : ContDiff ℝ ∞ fun u ↦ G u s := by
  obtain ⟨ι, _, m, h, h1, h2, h3⟩ := H
  simp only [h3]
  exact ContDiff.sum fun k _ ↦ (h1 k).mul contDiff_const

lemma lb (H : Fam G) (u : U) : LB (G u) := by
  obtain ⟨ι, _, m, h, h1, h2, h3⟩ := H
  refine ⟨?_, fun r ↦ ?_⟩
  · have : G u = fun s ↦ ∑ k, m k u * h k s := funext fun s ↦ h3 u s
    rw [this]
    exact Finset.measurable_sum _ fun k _ ↦ (h2 k).meas.const_mul _
  · choose S hS using fun k ↦ (h2 k).bdd r
    refine ⟨∑ k, |m k u| * S k, fun s hs ↦ ?_⟩
    rw [h3]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hS k s hs) (abs_nonneg _)

end Fam

end Confinement
