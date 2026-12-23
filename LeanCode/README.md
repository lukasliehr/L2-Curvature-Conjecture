# The proof in Lean

This folder contains the formal proof of the two theorems in [Showcase.lean](Showcase.lean). The library has 11,990 modules and about 1.5 million lines. It uses Lean 4.32.1 and a fixed version of mathlib.

| File | Content |
|:---|:---|
| [Showcase.lean](Showcase.lean) | The statement: both theorems with all definitions that mathlib does not have. The proofs are `sorry`. The top folder has a copy of this file. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same file with the proofs from the library |
| [Curvature](Curvature) | The library, with the main results in [MainResult.lean](Curvature/Final/Continuation/MainResult.lean) and [GivenResult.lean](Curvature/Final/Continuation/GivenResult.lean) |
| [ledger.tsv](ledger.tsv) | The Lean names for all 2,533 numbered statements of the blueprint |
| [docs](docs) | Notes on the definitions and the design of the library |
| [scripts](scripts) | The check described below |

## Check the proof

You need [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. Run these commands in this folder:

```sh
lake exe cache get
python3 scripts/check.py
```

The first command downloads the compiled mathlib. The second one

1. builds the library and both showcase files,
2. compares both showcase files, which must have the same definitions and the same statements,
3. collects the axioms behind both theorems and accepts only `propext`, `Classical.choice` and `Quot.sound`,
4. checks that every numbered statement of the blueprint has existing Lean declarations,
5. lets the kernel of Lean check every module once more with `leanchecker`.

The first build compiles the whole library and takes a long time. So does the last step. The option `--no-replay` skips it, and the variable `CURVATURE_REPLAY_JOBS` sets the number of parallel processes.

To compile only the statement, run `lake build +Showcase`. This needs mathlib but not the library. The script [formulas.py](scripts/formulas.py) tests the coordinate formulas of the statement outside Lean on known metrics such as Schwarzschild and Kerr.

## From the blueprint to Lean

Each row of [ledger.tsv](ledger.tsv) belongs to one numbered statement. It gives the number, the page in [Blueprint.pdf](../Blueprint.pdf), the label and the lines in the [TeX files](../Blueprint), and the Lean names. Every statement comes after the results that its proof uses. Comments in the Lean files cite the statements by their labels. The check confirms that the Lean names exist. It cannot confirm that they express the text.

These directories of the library contain most of each part.

| Part | Subject | Directories |
|---:|:---|:---|
| 1 | The main theorems and Fourier analysis | [Sobolev](Curvature/Sobolev), [Introduction](Curvature/Introduction), [Weighted](Curvature/Weighted), [Registration](Curvature/Registration), [Fourier](Curvature/Fourier) |
| 2 | Energy spaces, operators and geometric identities | [Geometry](Curvature/Geometry), [Hilbert](Curvature/Hilbert), [Elliptic](Curvature/Elliptic) |
| 3 | Elliptic regularity and the harmonic radius | [Harmonic](Curvature/Harmonic), [Weighted](Curvature/Weighted), [Analysis](Curvature/Analysis), [Green](Curvature/Green) |
| 4 | Wave energy and the parabolic graph equation | [Parabolic](Curvature/Parabolic), [Bel](Curvature/Bel), [Wave](Curvature/Wave) |
| 5 | Heat flow, trace estimates and local existence | [Einstein](Curvature/Einstein), [Sharp](Curvature/Sharp), [Heat](Curvature/Heat), [FIO](Curvature/FIO) |
| 6 | Maximal graphs, null measures and registration | [Graph](Curvature/Graph), [Registration](Curvature/Registration), [Measure](Curvature/Measure), [Optical](Curvature/Optical) |
| 7 | Small data and the Coulomb frame | [Coulomb](Curvature/Coulomb), [Connection](Curvature/Connection), [Strategy](Curvature/Strategy) |
| 8 | Constraint extension and the initial optical function | [Initial](Curvature/Initial), [Extension](Curvature/Extension) |
| 9 | Fourier integral operators and the initial inverse | [Initial](Curvature/Initial) |
| 10 | Exterior geometry, transported frames and cap traces | [Optical](Curvature/Optical), [Exterior](Curvature/Exterior) |
| 11 | Optical estimates and curvature potentials | [Optical](Curvature/Optical) |
| 12 | Angular alignment and the optical bootstrap | [Optical](Curvature/Optical), [AngularCutoff](Curvature/AngularCutoff) |
| 13 | Signed angular sums and shear | [Aggregation](Curvature/Aggregation), [Optical](Curvature/Optical), [TransportCap](Curvature/TransportCap) |
| 14 | Quadratic contractions and the scalar error | [Aggregation](Curvature/Aggregation), [Optical](Curvature/Optical) |
| 15 | Strichartz estimates for the parametrix | [Strategy](Curvature/Strategy), [Strichartz](Curvature/Strichartz), [Dispersive](Curvature/Dispersive), [Optical](Curvature/Optical) |
| 16 | Wave representation and bilinear estimates | [ProductSlab](Curvature/ProductSlab), [Restart](Curvature/Restart) |
| 17 | Elliptic recovery and higher derivatives | [Recovery](Curvature/Recovery) |
| 18 | The bootstrap argument and transfer of the bounds | [LowReference](Curvature/LowReference), [Registration](Curvature/Registration), [Cartan](Curvature/Cartan) |
| 19 | Higher-order energy and local continuation | [Terminal](Curvature/Terminal), [Registration](Curvature/Registration), [WaveAtlas](Curvature/WaveAtlas) |
| 20 | Continuation, proof of the main theorem and uniqueness | [DivCurl](Curvature/DivCurl), [Introduction](Curvature/Introduction), [Geometry](Curvature/Geometry), [Restart](Curvature/Restart), [Registration](Curvature/Registration) |

## Notes

* [The statement for readers](docs/showcase.md)
* [Finite curvature arrays](docs/arrays.md)
* [Bel–Robinson tensor and closed cuts](docs/bel.md)
* [Leaf spaces for the Coulomb problem](docs/coulomb.md)
* [The Riemannian distance](docs/distance.md)
* [Euclidean evolution and the Einstein system](docs/einstein.md)
* [The extension on the ball and the constraint problem](docs/extension.md)
* [Exterior geometry](docs/exterior.md)
* [Fourier background](docs/fourier-background.md)
* [Geometry and the two boundary caps](docs/geometry.md)
* [Ordered graphs and intrinsic recovery](docs/graphs.md)
* [Harmonic charts and their limits](docs/harmonic.md)
* [Closed forms and connection energy](docs/heat.md)
* [Initial graphs on the auxiliary strip](docs/initial.md)
* [Scalar estimates and the Cauchy data map](docs/inversion.md)
* [The massive operators](docs/massive.md)
* [Measures and representatives](docs/measure.md)
* [Estimates in normal coordinates](docs/normal.md)
* [Parabolic estimates on the plane](docs/parabolic.md)
* [Recovery of the connection from the potential](docs/recovery.md)
* [Registration on a physical slab](docs/registration.md)
* [Fourier analysis and weak derivatives](docs/sobolev.md)
* [The small slab and its connection arrays](docs/strategy.md)
* [The two-point kernel and the parametrix](docs/strichartz.md)
* [Time domains, initial data and smooth leaves](docs/temporal.md)
* [Mixed tensors and coordinate changes](docs/tensors.md)
* [Terminal estimates](docs/terminal.md)
* [Weighted Sobolev spaces](docs/weighted.md)
