/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Tools.Index

/-!
# The periodic solution of the von Kármán equation

[CM], Section 2.1: Proposition 2.1 implies Theorem 1.3, with `F₀ = 0`, `V₀(q) = q` and `b = 1`.
-/

open MeasureTheory

namespace Confinement

theorem vonKarmanSolution_of_correction (h : Correction) : VonKarmanSolution := by
  obtain ⟨δ₀, C, hδ, h⟩ := h
  obtain ⟨F, V, hF, hV, hS, hper, -, -, hH⟩ := h 1 1 0 (fun _ ↦ 0) id LinearMap.id one_pos one_pos
    contDiff_const contDiff_id (by simp) (by simp) (fun q ↦ by
      have : ∀ i j : Fin 2,
          defect (fun _ ↦ 0) id q i j - (if i = j then (1 : ℝ) ^ 2 else 0) = 0 := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [defect, e]
      simp only [this, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity)
  refine ⟨F, V, hF, hV, ?_, by simpa using hper, hessianInWeakL2_iff.2 hH⟩
  filter_upwards [hS] with q hq
  exact sym_eq_iff.2 hq

end Confinement
