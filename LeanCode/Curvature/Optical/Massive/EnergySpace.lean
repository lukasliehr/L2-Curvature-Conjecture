import Curvature.Optical.Massive.EnergySpace.Classes
import Curvature.Optical.Massive.EnergySpace.Recovery
import Curvature.Optical.Massive.EnergySpace.Smooth

/-!
# Component energy space, spatial recovery, and traces

Lemma 76.24 (`st:fm110-2:energy-space`). The leaves carry only
the slice hypotheses. The finite tensor lists use real orthogonal
sums, with two copies for each complexification as in Definition
76.7. The space of joint L² classes is `EnergySpace.space`.
Its norm sums the three unweighted bulk terms and the initial
area interpolation norm.

* `intrinsic_iff` and `Intrinsic.components` give the Bochner
  characterization and the norm comparisons.
* `weighted_iff` and `weighted_list` identify the weak equations
  before any flat derivative estimate. `weighted_spatial` and
  `weighted_identification` recover the spatial domain and the
  actual slice form gradient without a time derivative.
* `Intrinsic.trace`, `Intrinsic.classical`, `Intrinsic.euclidean`,
  `Intrinsic.trace_fixed` and `Intrinsic.derivative_fixed` apply
  to the same representative.
* `Intrinsic.map` commutes with the trace and derivative.
  `Intrinsic.extend` extends a fixed fibre map without increasing
  the operator norm.
* `weak_energy` gives the extended comparison directly in the
  Hodge setting on one full tensor bundle.
-/
