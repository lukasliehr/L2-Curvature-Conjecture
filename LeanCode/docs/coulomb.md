# Leaf spaces for the Coulomb problem

The setting of [Definition 40.1](../../Blueprint/part07.tex#L10360-L10461) works on a connected complete
Riemannian three-manifold with a finite Sobolev constant. The Lean
version is in [Coulomb/Setting](../Curvature/Coulomb/Setting.lean).

## Representatives and norms

Sections are functions into the tensor bundle with a finite list of
Euclidean labels. A field is an element of $L^p$ if it is measurable in
the charts and its length has finite extended norm. All predicates
respect almost everywhere equality. This avoids a quotient of a
bundle-valued space. The norms are values of `eLpNorm`, so an infinite
norm needs no separate case.

`Coulomb.length` agrees with the [sequence norm](../Curvature/Sequence/Bundle.lean)
and in any orthonormal frame with the square sum of the components.
`Smooth.cov` is the Levi-Civita derivative with the derivative index in
the last slot. Weak derivatives are tested with compactly supported
smooth fields. A compact field on a manifold without global coordinates
only needs its components in charts.

## Exhaustions

Hypothesis (E) asks for compact sets and cutoffs indexed by real radii
at least one. `Coulomb.Exhaustion` records the four bounds with a single
constant. [For a metric on ℝ³](../Curvature/Coulomb/Exhaustion.lean)
comparable to the Euclidean one, dilations of a fixed cutoff give every
constant above an explicit threshold. The same comparison gives the
Sobolev inequality. The gradient norm in $L^3$ is invariant under
dilation, so the bound does not depend on the radius.

## Coordinate paths

[Window/Paths](../Curvature/Coulomb/Window/Paths.lean) fixes what a smooth
time family is. `BoundedPath a b k r f` and `SobolevPath a b k r f` say that
the functions f(t) are represented by a path of class $C^k$ on the closed
interval into $C_b^r$ or $H^r$. Statements use functions on
$\mathbb R^3$, and the classes only occur in the representing path. For a
singleton both conditions are membership of the single function.

* `bounded_slices` gives paths into all $C_b^r$ from f in $C_b^0$ and
  $D_xf$ in all $H^q$.
* `Window.W` is the square-sum version of $H^r$. The identity on classes is
  a continuous linear equivalence, so both spaces have the same smooth curves.
* `smooth_cap` replaces a joint smoothness hypothesis on
  $[a,b]\times U$ by interior smoothness and continuous extensions of the mixed partials.
* On an interval of positive length bounded mixed partials of all orders are
  the same as smooth paths into every $C_b^r$. See
  [Window/BoundedDerivatives](../Curvature/Coulomb/Window/BoundedDerivatives.lean).

## Windows and buffers

[A window](../Curvature/Coulomb/Data/Window.lean) and [a classical
buffer](../Curvature/Coulomb/Data/Buffer.lean) are two records over the same
[family of slice data](../Curvature/Coulomb/Data/Family.lean). The metric is the
one of `SlabMetric`, hence the same as for the framed products of the
small slab. A window on a singleton consists of the slice alone. A buffer
on a singleton is one leaf of a normal product on a longer interval, because
its lapse, second form and $D\mathbf R$ must be defined.

## Fermi frames and the restart

A frame with `D_T e_i = a_i T` has no rotational connection in the normal
direction. [The transport equation](../Curvature/Coulomb/Window/TransportChart.lean)
gives the time derivative of the leaf connection by the curvature and the
acceleration, in any chart with normal time direction.
[The Fermi frame](../Curvature/Coulomb/Data/FermiFrame.lean) of a buffer solves a
matrix equation in the spaces of bounded functions. Its derivative is a
path in the Sobolev spaces, since the coefficient has this property.

Norms with a moving metric become norms in a fixed `L²` space through the
components in a Fermi frame. [The estimate](../Curvature/Coulomb/Data/FixedEnergy.lean)
then differentiates a path in a fixed Hilbert space.
[The connection bounds](../Curvature/Coulomb/Data/ConnectionBounds.lean) are derived from
paths of the metric and the frame, without a separate compactness argument.
[The Bochner bound](../Curvature/Coulomb/Restart/Bochner.lean) holds on every
Riemannian 3-manifold with the Sobolev and curvature hypotheses, first for
tests and then on the completion.

## Windows in fixed coordinates

[The gauge algebra](../Curvature/Elliptic/Gauge/Algebra.lean) uses mathlib's exponential in a normed algebra. The
derivative of the conjugation is an integral over the segment, which gives
[the rotation formulas](../Curvature/Elliptic/Gauge/Rotation.lean) without power series.
[Integer Sobolev multipliers](../Curvature/Sobolev/Multipliers/Product.lean) act on lists of weak derivatives, and
`W^{m,∞}` is a closed space of such lists.

[The window coefficients](../Curvature/Coulomb/Window/Coefficients.lean) are smooth paths in these spaces.
[The leaf spaces](../Curvature/Coulomb/Window/Spaces.lean) are the fixed coordinate spaces with an
equivalent norm that depends continuously on the time. [The scalar inverse](../Curvature/Coulomb/Restart/InverseOperator.lean)
is unique among all functions in `L⁶` with a square integrable weak differential.
The [supremum bound](../Curvature/Coulomb/Restart/Supremum.lean) holds for the continuous representative.

## Temporal norms and normal products

[The path spaces](../Curvature/Connection/Temporal/Background.lean) with values in `L^p`, in intersections and in `H^m`
are stated for functions with Borel slices and agree with the continuous paths of classes.
[Products](../Curvature/Connection/Temporal/Products.lean) of finitely many paths and the interpolation between two
exponents hold for every measure. [A normal product](../Curvature/Connection/Temporal/NormalProduct.lean) covers a time interval of
positive length and the germ along one slice by one structure. Its fields are functions on a set of
the coordinate space with unique derivatives. [A vacuum normal chart](../Curvature/Connection/Temporal/VacuumChart.lean) with a frame is an example.

[The potential](../Curvature/Connection/Temporal/PotentialArray.lean) of the temporal connection satisfies its equation on each leaf, and
[the energies in the chart](../Curvature/Connection/Temporal/ChartEnergy.lean) are the sums over its entries.

## Initial Coulomb geometry

[The initial geometry](../Curvature/Coulomb/Initial/ChartGeometry.lean) of a restart uses the pointwise comparison of the metric with
the identity only. [The curvature bound](../Curvature/Coulomb/Initial/CurvatureBound.lean) at the initial leaf follows from the leaf
identities. [The norms of a datum](../Curvature/Extension/DatumNorms/Sizes.lean) are the ones of the extension and buffer parts
in one notation.

[The inclusions between windows](../Curvature/Coulomb/Window/Inclusions/Second.lean) take local second derivatives into fixed
powers. [The inverse with a parameter](../Curvature/Hilbert/ParameterInverse/Basic.lean) is differentiated in the parameter
as a map of operators, for every order.

[Paths in a window](../Curvature/Coulomb/Window/Inclusions/Paths.lean) are continuous into the fixed Sobolev spaces of the window.
On a single time the statement is membership. [The restart norms](../Curvature/Coulomb/Restart/Intrinsic/Norms.lean) are
intrinsic norms of a leaf and need no chart. [The Fermi paths](../Curvature/Connection/Fermi/Paths.lean) are solutions of the
frame equation with values in the window spaces. [The wave equation of the spatial part](../Curvature/Connection/Curl/SpatialWave.lean)
and [the signed curl](../Curvature/Connection/Curl/SignedCurl.lean) hold in every Coulomb setting.

[The gauge of a restart](../Curvature/Coulomb/Restart/Gauge.lean) is one fixed point on each leaf of a window. A single time is the case
a = b. The radius and the thresholds are explicit functions of the window constants.
[The initial connection](../Curvature/Coulomb/Initial/TemporalBound/Estimate.lean) takes the metric of the chart and its smallness as two
hypotheses. [The Fermi transport](../Curvature/Coulomb/Buffer/Transport.lean) of a buffer includes the case of equal times.

[The continuity of the temporal connection](../Curvature/Connection/Temporal/Continuity/Statement.lean) is stated with one structure for each group of
norms. [The spatial records](../Curvature/Coulomb/TimeRecord/Spatial.lean) of a framed window give paths in every Sobolev space for the entries of the
connection, the acceleration and the curvature.

[The initial Coulomb frame](../Curvature/Coulomb/InitialFrame/Result.lean) depends on the metric only. [The initial chart](../Curvature/Coulomb/InitialFrame/ReferenceInitial.lean)
has its constants chosen before the chart, and the eleven leaf norms are defined there.

[The overlap of two frames](../Curvature/Coulomb/Restart/Overlap/Result.lean) uses the agreement on the common interval and the smoothness of the
normalized frame on the larger one. All derivatives within the two slabs then agree at the initial time.
