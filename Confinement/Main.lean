/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Iteration.Correction
import Confinement.LowerBound
import Confinement.Physical.Disk
import Confinement.Reduction.Compression
import Confinement.Reduction.Free
import Confinement.Reduction.PeriodicIsometry
import Confinement.Reduction.Solution
import Confinement.Regions.OneStep

/-!
# The main theorems

The theorems stated in `Confinement/Statement.lean`: Theorem 1.1, Theorem 1.3 and Corollary 1.4 of
the paper, and the result on compression. The lower bound in Theorem 1.1 is the theorem of S. Conti
and P. Dondl, proved in the library `logconfinement`. The proof of the other results has three
parts:

* the construction, [CM], Sections 4-7: Proposition 3.1 (`Dyadic.one_step`);
* the iteration, [CM], Section 3: Proposition 3.1 implies Proposition 2.1 (`correction`);
* the reduction, [CM], Section 2: Proposition 2.1 implies the theorems.

In the comments of all files [CM] is the document `formalization.pdf` in this repository. It lists
the assertions which are proved here, with references to the paper: S. Conti, F. Maggi, *Sharp
energy estimates for the elastic confinement problem*. Theorems 1.1-1.3, Corollary 1.4 and
(1.1)-(1.8) have the same numbers in both, all other numbers are those of `formalization.pdf`.
-/

namespace Confinement

/-- **[CM], Proposition 2.1.** Correction of an approximate solution of the von Kármán equation. -/
theorem correction : Correction := correction_of_oneStep Dyadic.one_step

/-- **Theorem 1.3.** A periodic solution of the von Kármán equation. -/
theorem vonKarmanSolution : VonKarmanSolution := vonKarmanSolution_of_correction correction

/-- **Corollary 1.4.** A periodic isometry with Hessian in weak `L²`. -/
theorem periodicIsometry : PeriodicIsometry := periodicIsometry_of_solution vonKarmanSolution

/-- **Theorem 1.1, the lower bound in (1.3)** (S. Conti, P. Dondl). -/
theorem confinementLowerBound : ConfinementLowerBound :=
  confinementLowerBound_of_logConfinement LogConfinementSobolev.confinedDiscSobolev

/-- **Theorem 1.1, the upper bound in (1.3).** Confinement of physical disks. -/
theorem physicalConfinement : PhysicalConfinement := physicalConfinement_of_correction correction

/-- **Theorem 1.1, (1.4).** Confinement of free disks. -/
theorem freeConfinement : FreeConfinement := freeConfinement_of_solution vonKarmanSolution

/-- Compression, von Kármán energy (not in the paper). -/
theorem vonKarmanCompression : VonKarmanCompression :=
  vonKarmanCompression_of_solution vonKarmanSolution

end Confinement

-- Axiom check: only `propext`, `Classical.choice` and `Quot.sound` may appear (no `sorryAx`).
#print axioms Confinement.vonKarmanSolution
#print axioms Confinement.periodicIsometry
#print axioms Confinement.confinementLowerBound
#print axioms Confinement.physicalConfinement
#print axioms Confinement.freeConfinement
#print axioms Confinement.vonKarmanCompression
-- The two propositions on which the theorems are based.
#print axioms Confinement.Dyadic.one_step
#print axioms Confinement.correction
