# Time domains, initial data and smooth leaves

[Time intervals](../Curvature/Geometry/Time.lean) use the ordinary real
subtype. `Time.Interval` allows empty and singleton sets. `Time.Domain`
has a strict pair. `Time.Forward` adds a zero initial time and the forward
conditions. The filter of a missing endpoint agrees with the order filter
on the subtype. [The affine charts](../Curvature/Geometry/Time/Charts.lean)
have derivative −1 at an upper end in the real time direction.

## Initial labels and the two forms

* [MaximalData](../Curvature/Introduction/Maximal.lean) includes the
  carrier in its own universe. Its measurable space is Borel. The
  [constraint formulas](../Curvature/Introduction/Maximal/Constraints.lean)
  use the actual tensor derivative, raising its direction and tracing
  against the last slot of the second form. The remaining slot is the
  one-form index. `constraints_iff` checks the trace-zero reduction.
* [The exterior chart](../Curvature/Introduction/End/Chart.lean) uses
  an open partial homeomorphism in the maximal atlas and gives a smooth
  diffeomorphism of open subtypes. `of_diffeo` supplies the converse.
  [The weighted tests](../Curvature/Introduction/End/Weights.lean)
  expand both Cartesian arrays with the full exterior measure, one
  term for each multi-index. The datum admits a common chart when
  `AsymptoticallyFlat` holds.
* [Volume radius](../Curvature/Introduction/VolumeRadius.lean) is a
  double infimum of extended ratios. `le_iff` converts a lower bound
  to ball inequalities, also when the volume is infinite. An empty
  manifold has infinite volume radius.

## Temporal geometry

* [The temporal slab](../Curvature/Measure/Coarea/Temporal/Basic.lean)
  permits empty levels and arbitrary smooth parametrizations of the
  entire fibre. Its [measure disintegration](../Curvature/Measure/Coarea/Temporal.lean)
  includes the individual Borel sections, the two measure identities
  and the complex integral formula. The absolute spacetime measure
  vanishes on the faces.
* [Temporal.Space](../Curvature/Geometry/Temporal/Basic.lean) uses
  the literal level subtype. [Flattening](../Curvature/Geometry/Temporal/FlatChart.lean)
  uses a smooth transverse coordinate, with open extensions both
  ways. [Its differential](../Curvature/Geometry/Temporal/FullLevel.lean)
  is invertible on the ambient tangent space. An included end
  has the inward half-space model. The real clock can be only C¹.
  [The time orientation](../Curvature/Geometry/Temporal/Orientation.lean)
  is determined by positive clock derivative on timelike vectors.
* On a fixed leaf the [smooth conormal](../Curvature/Geometry/Temporal/Conormal.lean)
  annihilates the image of the tangent inclusion. After raising it,
  the coefficient relating it to the continuous clock normal has a
  locally constant sign. This proves [smoothness on the leaf](../Curvature/Geometry/Temporal/Leaf.lean).
* [A normal parametrization](../Curvature/Geometry/Temporal/Parametrization.lean)
  is represented by a total function on real times, constrained on
  the given interval. `P.homeo` acts on the subtype, `P.diffeo h s`
  is the actual fixed-time diffeomorphism and `P.label` is the second
  component of the inverse. The [pullback formulas](../Curvature/Geometry/Temporal/Second.lean)
  compare derivatives on the original leaf and on the label manifold.
  The [smooth product result](../Curvature/Geometry/NormalLapse.lean)
  assumes joint smoothness up to the included ends.
* [Causal curves](../Curvature/Geometry/Causal.lean) use finite
  subdivisions on positive closed subintervals. Each piece has its
  own one-sided derivative at a join. [The Cauchy proof](../Curvature/Introduction/CauchyRestriction.lean)
  uses normal curves for continuation. The [cut atlas](../Curvature/Geometry/TimeCut.lean)
  is on the full subtype with the specified interval of clock values.
