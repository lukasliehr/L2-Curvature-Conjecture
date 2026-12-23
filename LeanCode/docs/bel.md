# Bel–Robinson tensor and closed cuts

## Frame and sign

The [metric volume](../Curvature/Bel/Conventions/Fibre.lean) depends on
the positive ray of alternating forms. Its definition in a positive
basis is independent of the basis. Time orientation is separate.
[The contraction](../Curvature/Bel/Q/Contraction.lean) permutes before
raising to retain the ordered free slots. In the adapted frame compute
the two placements of the time slots [independently](../Curvature/Bel/QComponents.lean).
The [Maxwell identity](../Curvature/Bel/Maxwell.lean) gives pair
symmetries. [Polarization](../Curvature/Bel/Algebra.lean) gives total
symmetry. The null formula [in the observer metric](../Curvature/Bel/NullFlux.lean)
inserts the outgoing vector in the final slot. Every alternating
pair has two ordered representatives. The square sum is four times
the flux. No incoming alpha term occurs.

## Closed comparison domains

A [coordinate cut](../Curvature/Bel/Cuts/Data.lean) uses finitely
many continuous inequalities. Each defining function needs a smooth
open domain around its nonpositive set. For the
[cutoff identity](../Curvature/Bel/Cuts/Identity.lean), derivatives
of the one-sided profiles are supported in the nonpositive strips.
The compact auxiliary cutoff stops contributing to the derivative
once those strips are narrow enough. The selected faces use squared
widths. In [one chart](../Curvature/Bel/Cuts/ChartLimit.lean) the
limit is an equality on a selected face. On other faces only the
upper bound is needed. This is why the
[divergence inequality](../Curvature/Bel/Cuts/ClosedDivergence.lean)
requires null intersections only between distinct selected faces.

On the [input face](../Curvature/Bel/GraphInput.lean), projection
of the restricted coordinate measure gives ordinary spatial volume.
On the prescribed graph, the restriction of the defining function
has zero differential almost everywhere on the common set. The spatial
Jacobian formula then converts its induced volume to the same spatial
integral. This identifies the flux even for a common set of empty
interior. See [the proof](../../Blueprint/part04.tex#L4376-L4441).
The [other faces](../Curvature/Bel/OtherTraces.lean) use both clock
signs and an optional optical restriction. [The balance](../Curvature/Bel/Balance.lean)
is stated before any specialization to a vacuum curvature current.

## Regional balance and cap energies

In the [regional norms](../Curvature/Regional/Norms.lean) the null
direction is inserted in the first slot. Pair exchange and skew
symmetry identify its squared norm with the last-slot convention of
the [frame bound](../Curvature/Regional/Algebra.lean).
The [regional trilinear estimate](../Curvature/Regional/Estimate.lean)
controls the integral of the absolute value on every Borel subset
using the original regional norms. At a zero of the tensor its
quadratic pressure vanishes. The normalized multiplier can therefore
be assigned zero there.

[Balance](../Curvature/Regional/Balance.lean) uses a relative or
interior chart with the original metric, observer and lapse. Its
[bulk volume](../Curvature/Regional/BulkMeasures.lean),
[leaf measure](../Curvature/Regional/ChartMeasures.lean) and
[fixed-level measures](../Curvature/Regional/Balance/Phase.lean)
are identified separately. The resulting two estimates control the
actual slice and phase suprema. With the prescribed smallness tests,
[absorption](../Curvature/Regional/Interior.lean) bounds the sum of
their squares by 24 times the incoming graph energy.

On [both caps](../Curvature/Registration/Family/Caps.lean) the
ambient jet keeps all ordered slots. The three tangent columns alone
give the volume. The cap chart identities hold on every Borel subset.
The graph observer is the physical normal transported to the graph.
The [tilt estimate](../Curvature/Registration/Family/Member/Tilt.lean)
uses the four-slot change of observer before the integral is
transferred to the physical cap.

## Scalar cuts

[The scalar divergence inequality](../Curvature/ScalarRegion/ClosedCuts.lean)
uses the same closed-cut calculus, with either the stress current
or the value current. The squared radial inequality removes the
coordinate singularity at the centre since the radius is positive.
The proof retains the whole top when it coincides with the earlier
graph. The [energy proof](../Curvature/ScalarRegion/Energy.lean)
first bounds each actual supremum using the finite absolute divergence
of its current. This permits absorption in real numbers, including
for the empty array and the empty family of faces.

## Higher derivatives on a registered window

The [graph estimate](../Curvature/Registration/Prefix/Trace.lean)
bounds the fourth power of the connection by integrating over full
normal columns, including the part below the earlier graph.
For [section estimates](../Curvature/SpatialCap/Cut.lean), shifting
the smooth transition by one unit preserves the function and its
spatial derivative on an open neighbourhood of the closed inequality.
Only volume-null conclusions use the zero volume of a sphere. The
section estimate includes its whole intersection with that sphere.
See [Part 19](../../Blueprint/part19.tex#L2502-L2577).

The [higher flux](../Curvature/Registration/Prefix/JetFlux.lean)
inserts L in the first curvature slot after all derivative slots. The [row identity](../Curvature/Registration/Prefix/JetFlux/Rows.lean)
recovers the missing direction from the Lorentz trace and the three
orthogonal projections of the spatial frame. [The proof](../../Blueprint/part19.tex#L4403-L4441)
therefore involves no derivatives of an auxiliary screen basis.
[The chart-to-face identity](../Curvature/Registration/Prefix/JetMeasure.lean)
relates the area on each fixed section to the intrinsic section
measure and then integrates in the original clock.

For [the wave source](../Curvature/Registration/Prefix/Source.lean)
the four differentiated directions have to refer to one coefficient
and the same cut. Combine them before taking an absolute value.
The terms with the highest reference index then use just the
zeroth physical flux. The [connection products](../Curvature/ScalarRegion/ConnectionProducts.lean)
account for all covariant slots, including the old derivative slots.
