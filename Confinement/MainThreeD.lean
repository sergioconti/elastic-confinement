/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Main
import Confinement.ThreeD.Free
import Confinement.ThreeD.LowerBound
import Confinement.ThreeD.Physical

/-!
# The theorems in three-dimensional elasticity

The two parts of Theorem 1.2 of the paper and the lower bound, stated in
`Confinement/StatementThreeD.lean`. The former follow from the correction result (`correction`), see
`Confinement/ThreeD/`. The latter is the theorem of S. Conti and P. Dondl, proved in the library
`logconfinement`.
-/

namespace Confinement

/-- **Theorem 1.2 (i).** Confinement of thin plates in a small ball. -/
theorem freeConfinement3d : FreeConfinement3d := freeConfinement3d_of_correction correction

/-- **Theorem 1.2 (ii).** Confinement of embedded plates. -/
theorem physicalConfinement3d : PhysicalConfinement3d :=
  physicalConfinement3d_of_correction correction

/-- **The lower bound in three dimensions** (S. Conti, P. Dondl), for Sobolev maps. -/
theorem confinementLowerBound3d : ConfinementLowerBound3d :=
  confinementLowerBound3d_of_logConfinement LogConfinementThreeD.confinedSheet3d

end Confinement

-- Axiom check: only `propext`, `Classical.choice` and `Quot.sound` may appear (no `sorryAx`).
#print axioms Confinement.freeConfinement3d
#print axioms Confinement.physicalConfinement3d
#print axioms Confinement.confinementLowerBound3d
