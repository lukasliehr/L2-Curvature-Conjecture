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

## Time derivatives, restrictions and the normal product

On a leaf [the local extension lemma](../Curvature/Geometry/Temporal/NormalExtension.lean)
identifies the covariant derivative along the inclusion for any smooth
representative that agrees near the point. In a product chart the
[orthogonal projection](../Curvature/Geometry/Temporal/Regularity/Projection.lean)
of a local reference field gives the normal up to normalization.
[Parameter regularity](../Curvature/Geometry/Temporal/Regularity.lean)
requires all spatial words of the lapse to be continuous. The metric,
normal and second form each have one time derivative in addition.

[Interior evolution](../Curvature/Geometry/Temporal/Interior.lean)
uses a local ambient representative. [Continuation](../Curvature/Geometry/Temporal/Endpoints/Continuation.lean)
works on relative boxes. A matrix path can be prolonged by its tangent
line for the [trace computation](../Curvature/Geometry/Temporal/Endpoints/Trace.lean).
The [resulting identities](../Curvature/Geometry/Temporal/Evolution.lean)
include the density law and proper acceleration. Only the vacuum
consequences use the Ricci equation.

A [development](../Curvature/Introduction/Development/Basic.lean)
is a predicate on the datum, carrier with its atlas, forward interval,
metric, clock, initial map and product. Each of these objects can occur
in subsequent statements with its original universe. The [cut](../Curvature/Introduction/Development/Restriction.lean)
uses the same initial points and transfers both initial tensors.
The [smooth product](../Curvature/Geometry/NormalProduct.lean) works on
arbitrary time domains with a prescribed starting leaf.
At a possible endpoint limit a common local time window works for all
nearby states. [Maximality](../Curvature/Geometry/NormalProduct/Global/Endpoints.lean)
then puts the limit time in the interval. This is the argument in
[Part 20](../../Blueprint/part20.tex#L5101-L5142). On a smooth development,
uniqueness identifies this product with the given one.
[Maximal slabs](../Curvature/Geometry/MaximalSlab.lean) also verify
the boundary equality before using the temporal spacetime API.

## Prescribed developments

[The standing assumptions](../Curvature/Introduction/Development/Setting.lean)
separate the order-zero size and volume radius from the cutoff
condition and the provisional curvature bound. The
[low-order window](../Curvature/Introduction/Development/Controlled.lean)
is a nonempty compact interval in the original forward time subtype.
It may be a singleton or omit zero. The initial measure is still
transported by the diffeomorphism at time zero. Lapse smoothness
on each full leaf follows by composing spatial smoothness in the
original labels with the inverse slice map.

## Weighted continuous end atlases

[An end atlas](../Curvature/Introduction/Development/Atlas/Basic.lean)
over a nonempty interval has one relatively closed core and one
clock-preserving homeomorphism. Its spatial charts are smooth on
each leaf. The inverse formula follows by injectivity of the ambient
homeomorphism. The intersection with a single time is compact by
the core condition. [Weighted continuity](../Curvature/Introduction/Development/Atlas/Fields.lean)
concerns the two Hilbert classes on the full Euclidean exterior of
radius one. Spatial derivatives of differences suffice to test this
joint continuity. No time derivatives of the spatial charts enter.

[The common exterior](../Curvature/Introduction/Development/ProperEnd.lean)
excludes labels from the base cap, the intervening slab core and the
lifted sphere. On the remaining labels the spatial radius is continuous
throughout the compact interval. [The uniform comparison](../Curvature/Introduction/Development/WindowMetric.lean)
uses one bound on the sum of both class norms and one radius for the
requested accuracy. [Transport through a cut](../Curvature/Introduction/Development/AtlasCut.lean)
uses pullback of both forms on the full leaves. The Cartesian arrays
then agree on exactly the original exterior. This proves admissibility
of the initial-labelled restriction, including for a C¹ clock.

## Changing the starting leaf

[Shifted cuts](../Curvature/Introduction/Development/Shift.lean)
start at the minimum of any retained interval of positive length.
Translation acts on the real clock. The spatial change of labels
is constant along the normal flow. This gives the prescribed initial
embedding on the new half-space model and transports both forms,
even when the two original spacetime models differ. The new
development is smooth when the original clock is smooth.

[Curvature continuity](../Curvature/Introduction/Development/CurvatureContinuity.lean)
uses a compact time neighbourhood of each included time. Choose
the exterior bound on the second form there before specifying the
accuracy of the tail estimate. The same compact region of initial
labels then serves throughout the neighbourhood. See also the
[unit volume comparison](../Curvature/Introduction/Development/VolumeContinuity.lean).
