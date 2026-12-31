/-
Copyright (c) 2026 Sergio Conti, Francesco Maggi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Francesco Maggi
-/
import Confinement.Statement
import Sobolev.DeGiorgi.SobolevSpace.WeakDerivatives

/-!
# The link to the library `rigidity`

The weak derivative used in the statements is the one of the library `rigidity`.
-/

namespace Confinement

theorem hasWeakPartialDeriv_iff {d : ℕ} {i : Fin d} {g f : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    HasWeakPartialDeriv i g f Ω ↔ DeGiorgi.HasWeakPartialDeriv i g f Ω :=
  Iff.rfl

end Confinement
