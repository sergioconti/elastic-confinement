# Lean 4 formalization of "Sharp energy estimates for the elastic confinement problem"

Lean 4 / Mathlib formalization of the results in the introduction of the paper

> S. Conti, F. Maggi, *Sharp energy estimates for the elastic confinement problem*, 2026, to appear in cvgmt and/or arXiv. The precise reference will be inserted in an updated version of this file

The public repository of this code is [sergioconti/elastic-confinement](https://github.com/sergioconti/elastic-confinement).

**The details are explained in [`formalization.pdf`](formalization.pdf).** This document lists the assertions which are proved here, from the
theorems to the main steps of the construction, each with its place in the code and in the paper. It explains how the statements in Lean are to be
read, where the formal proof differs from the one in the paper, and what is not formalized.

In the comments of the Lean files `formalization.pdf` is cited as [CM], and the numbers there are those of this document. Theorems 1.1-1.3,
Corollary 1.4 and the equations (1.1)-(1.8) have the same numbers in the paper.

A thin elastic disk of radius `r₀` can be confined in a ball of radius `η r₀`, `η < 1`, with elastic energy of order
`h² log(r₀/h)`, and not with less. The construction starts from a periodic solution of the von Kármán equation
`sym ∇V = ∇F ⊗ ∇F` with Hessian in weak `L²`.

The formal proof is complete. It contains no `sorry` and uses only the three standard axioms of
Lean/Mathlib (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

[`Confinement/Statement.lean`](Confinement/Statement.lean) and
[`Confinement/StatementThreeD.lean`](Confinement/StatementThreeD.lean) state the nine theorems. They
contain first the definitions, which are close to the notation of the paper, and then the theorems in the order of the paper.
The first **imports only Mathlib**, the second only the first. A reader who wants to check *what* has been proved only needs to
read these files. The theorems are in [`Confinement/Main.lean`](Confinement/Main.lean) and
[`Confinement/MainThreeD.lean`](Confinement/MainThreeD.lean).

| Paper | Content | Statement | Theorem |
| --- | --- | --- | --- |
| Theorem 1.1, lower bound in (1.3) | maps in `W^{2,2}` of the disk of radius `r₀` into the ball of radius `η r₀` have energy at least `c(η) h² log(r₀/h)` | `ConfinementLowerBound` | `confinementLowerBound` |
| Theorem 1.1, upper bound in (1.3) | physical disks of thickness `2h` in the ball of radius `η r₀`, energy at most `C(η) h² log(r₀/h)` | `PhysicalConfinement` | `physicalConfinement` |
| Theorem 1.1, (1.4) | smooth maps into the ball of radius `η r₀`, energy at most `C (h²/η²) (1 + log(η r₀/h))` | `FreeConfinement` | `freeConfinement` |
| Theorem 1.2 (i) | three-dimensional elasticity, maps into the ball of radius `η r₀` with `dist(∇ψ, SO(3)) ≤ δ` everywhere, `C` depends only on `δ` | `FreeConfinement3d` | `freeConfinement3d` |
| Theorem 1.2 (ii) | the same for smooth embeddings of the closed plate, `C` depends on `δ` and `η` | `PhysicalConfinement3d` | `physicalConfinement3d` |
| remark after Theorem 1.2 | three-dimensional elasticity, maps in `W^{1,2}` of the plate into the ball of radius `η r₀` have energy at least `c(η) h² log(r₀/h)` | `ConfinementLowerBound3d` | `confinementLowerBound3d` |
| Theorem 1.3 | periodic solution of `sym ∇V = ∇F ⊗ ∇F`, Hessian in weak `L²` | `VonKarmanSolution` | `vonKarmanSolution` |
| Corollary 1.4 | periodic isometry `ℝ² → ℝ³`, Hessian in weak `L²` | `PeriodicIsometry` | `periodicIsometry` |
| not in the paper | compression, von Kármán energy at most `C (h²/ε²) (1 + log(ε/h))` | `VonKarmanCompression` | `vonKarmanCompression` |

The paper states Theorem 1.1 with infima over classes of maps. Here the upper bounds give a map, and the lower bound holds for
all maps in `W^{2,2}`.

**The lower bounds** are the theorems of S. Conti and P. Dondl on confined sheets, `confinedDiscSobolev` and `confinedSheet3d`
in [logconfinement](https://github.com/sergioconti/logconfinement), for radius `1`. In two dimensions the energy there is
`∫ dist²(∇u, O(2,3)) + h² |∇²u|²`.
[`Confinement/LowerBound.lean`](Confinement/LowerBound.lean) contains the change to the energy with
`|(∇u)ᵀ∇u - Id|²` and the scaling, [`Confinement/ThreeD/LowerBound.lean`](Confinement/ThreeD/LowerBound.lean) the scaling in
three dimensions.

## Structure of the proof

The proof of the other results is based on two propositions, stated in
[`Confinement/Propositions.lean`](Confinement/Propositions.lean): Proposition 3.1 (`OneStep`) is one step of the
iteration, and Proposition 2.1 (`Correction`) its result. This section gives only an overview, the main steps with the
names of the lemmas are in [`formalization.pdf`](formalization.pdf). All numbers here are those of that document.

| Folder | `formalization.pdf` | Content |
| --- | --- | --- |
| `Reduction/` | Sections 2.1-2.3 | Proposition 2.1 implies `VonKarmanSolution`, `PeriodicIsometry`, `VonKarmanCompression`, `FreeConfinement` |
| `Physical/` | Section 2.3 | Proposition 2.1 implies `PhysicalConfinement` |
| `ThreeD/` | Section 2.4 | Proposition 2.1 implies the upper bounds in three dimensions; the lower bound |
| `Iteration/` | Section 3.1 | Proposition 3.1 implies Proposition 2.1 |
| `Isotropy/` | Section 5.2 | three-point lemma, smoothing, restoring isotropy |
| `Filling/` | Section 5.1 | the filling lemma |
| `Mesh/` | Section 4 | the triangulations, the affine pair, the sites, the positions of the junctions |
| `Strips/` | Section 6 | rounded creases, caps and strips |
| `Junction/` | Sections 6.4, 7.1 | the junctions of three strips |
| `Regions/` | Sections 3.2, 7.2, 7.3 | the regions, gluing, estimates, periodicity, proof of Proposition 3.1 |
| `Tools/` | - | Kirszbraun's theorem, weak derivatives, bi-Lipschitz changes of variables, scaling, three-point condition |

* `scripts/meshes.py` generated the data file `Mesh/AcuteData.lean` from the points in the caption of Figure 4.1. It is
  not part of the proof: the data are checked by Lean.
* `scripts/check.sh` checks the compiled proofs again, see below.

## Building

Lean `v4.36.0` and Mathlib `v4.36.0`, as in the libraries
[rigidity](https://github.com/sergioconti/rigidity), from which the results on weak derivatives and
mollification are taken, and [logconfinement](https://github.com/sergioconti/logconfinement), from which the lower bounds are
taken. The latter also brings [clampedcones](https://github.com/sergioconti/clampedcones).

```sh
lake exe cache get     # download precompiled Mathlib
lake build
```

The build must finish with `Build completed successfully` and print, for the nine theorems and the two
propositions,

```
'Confinement.vonKarmanSolution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

From a fresh clone this takes about 15 minutes on a machine with 36 cores, and about 10 GB of disk space. There
should be no warnings from the files in `Confinement/`; the ones from the other libraries are harmless.

## Checking the compiled proofs again

```sh
bash scripts/check.sh     # after lake build
```

This exports the nine theorems with everything they depend on, including the parts of Mathlib, and checks them from scratch
with two proof checkers: Lean's own kernel, and [nanoda](https://github.com/ammkrn/nanoda_lib), an independent checker written
in Rust. Both are part of the Lean distribution. Only the three standard axioms are admitted. The script takes about 5 minutes and
needs 1 GB of disk space for the export. It must end with `all checks passed`.

Last complete check with Lean `v4.36.0`: 31 December 2026, all nine theorems.

`leanchecker Confinement`, which checks all compiled files in one call, does not work with Lean `v4.36.0`: it ends with a
segmentation fault. This is an [error of this version of Lean](https://github.com/leanprover/lean4/issues/16267), not of the proofs,
and it is corrected in `v4.37.0`. One file at a time works (`lake env leanchecker Confinement.Main`), and so does the script above.

## Authorship and license

The Lean code in this repository and the document `formalization.pdf` were written by the AI model Claude Opus 5.6 (Anthropic),
using Claude Code, under the guidance of Sergio Conti and Francesco Maggi. The authors of the paper are Sergio Conti and
Francesco Maggi. The correctness of the proofs is checked by the Lean kernel.

Copyright (c) 2026 Sergio Conti, Francesco Maggi.
Released under the Apache License 2.0, see [`LICENSE`](LICENSE). One definition is derived from
the Lean project DeGiorgi by S. Armstrong and J. Kempe; see [`NOTICE`](NOTICE).
