# Euclidean evolution and the Einstein system

## Solving the linear symmetric system

The [coefficient tuple](../Curvature/Wave/Coefficients.lean) has a distinct
supremum for each field and each mixed derivative. The maximum over
orders at most m gives the coefficient bound. [Time multipliers](../Curvature/Wave/TimeMultipliers.lean)
use the subspace of smooth bounded jets, with a norm controlling every
derivative through the requested order. [Multiplication](../Curvature/Wave/Multipliers.lean)
extends from smooth tests and agrees with multiplication on representatives.

[The projected equation](../Curvature/Wave/Equation.lean) uses one
frequency cutoff or the identity at every order. The estimate
[without any support restriction](../Curvature/Wave/SupportIndependent.lean)
uses the explicit constant in Lemma 18.25. It combines the differentiated
equation with bounds on the commutator and time derivative one order
lower. Energy is summed over multi-indices before applying the integrating
factor to its square root. [Regularization](../Curvature/Wave/Regularized.lean)
acts on the full space. The inverse leading coefficient need not preserve
the range of a projection.

[Theorem 18.26](../Curvature/Wave/Euclidean.lean) works with one
compatible family over all integer orders. The output supplies smooth
representatives for every time, the equation in the original Sobolev
classes and the equation pointwise. Uniqueness allows a competitor with
the specified low regularity. [The compact-data theorem](../Curvature/Wave/CompactEvolution.lean)
uses propagation on shrinking balls to obtain the stated support and
uniqueness among all classical solutions of class C¹.

## Coefficient geometry

[Symmetric matrices](../Curvature/Einstein/Basic.lean) form the
self-adjoint real submodule with the Euclidean operator norm. Use this
norm for distances and coefficient regions. The [entry equivalences](../Curvature/Einstein/Coordinates.lean)
also realize these matrices as a closed subspace of the full Euclidean
entry array. In the latter norm an off-diagonal entry is counted twice.
The two spaces have the same topology. Their norms need separate
estimates.

[Extrema](../Curvature/Einstein/Extrema.lean) uses the least member of
an ordered orthogonal diagonalization, with the equivalent quadratic
form bound. [The gap](../Curvature/Einstein/Gap.lean) uses the actual
complement in the symmetric subspace. The
[canonical sets](../Curvature/Einstein/CanonicalRegions.lean)
control both a matrix and its inverse. [Cauchy data](../Curvature/Einstein/Cauchy.lean)
use time index zero and the within-derivative on each included time face.

## The reduced equation and the frozen solve

[The reduced source](../Curvature/Einstein/Reduced.lean) uses the
first-derivative index before both metric slots. The
[Ricci expansion](../Curvature/Einstein/Ricci.lean) holds on relative
open sets up to the included faces. [The frozen system](../Curvature/Einstein/Frozen.lean)
uses five rows for each component. [The cone speed](../Curvature/Einstein/ConeSpeed.lean)
is the maximum length of the spatial part of a null vector with time
part one. The [local harmonic functions](../Curvature/Einstein/LocalWave.lean)
are solved on a smaller cylinder after cutting off the coefficients.
The [two-sided proof](../Curvature/Wave/Centered.lean) solves backwards
to find the left datum, then forwards for twice the time. Uniqueness
on the first half gives the identity initial jet at the centre.

The derivative state in [Reduction](../Curvature/Einstein/Reduction.lean)
has four rows, each one in the ten-dimensional symmetric subspace with
its Euclidean entry norm. `Reduction.row` and `Reduction.pack` identify
this state with forty real components. For the coefficient map,
`Reduction.decode` returns the symmetric matrix in the operator norm.

[Curve](../Curvature/Einstein/State/Basic.lean) records one continuous
representative per slice and compatible real Sobolev lifts at every
order. The [Hilbert graph](../Curvature/Einstein/State/Graph.lean)
uses the exact Fourier weights for a linear isometry and recovers
its input by the adjoint. The numerical size used in estimates counts
each multi-index only once. The distinction preserves the initial
factor in [the energy inequality](../Curvature/Einstein/State/Normalized.lean).
[Time integration](../Curvature/Einstein/State/Primitive.lean) commutes
with the physical inclusions and spatial jet evaluations. Only the
increment of the metric is integrated in the Sobolev spaces.

[The product calculus](../Curvature/Einstein/State/Calculus.lean)
separates bounded coefficient jets from square-integrable state jets.
The [commutator estimate](../Curvature/Einstein/State/Commutator.lean)
accounts for every differentiated factor and avoids any assumption on
the low norm of the new solution at order two. [The frozen step](../Curvature/Einstein/State/Linear.lean)
uses both time directions and recovers the spatial gradient by the
row equations and the same oriented primitive.

## The common time and the constrained slab

[Parameters](../Curvature/Einstein/State/Parameters.lean) fixes the time,
the low bound and each order constant from the metric region and the
initial order-two bound. [One step](../Curvature/Einstein/State/Step.lean)
uses the low bound to keep the metric in its region. The [distance
estimate](../Curvature/Einstein/State/Distance.lean) gives geometric
convergence in order zero. The [higher estimates](../Curvature/Einstein/State/Iteration.lean)
hold on the same interval for every iterate and order. The
[interpolation argument](../Curvature/Einstein/State/Limit/Convergence.lean)
takes the limit in the Banach space of continuous curves at each order.

In [the limiting equation](../Curvature/Einstein/State/Limit/Equation.lean)
fix a spatial point first. The metric, state and spatial derivatives
of the next state converge uniformly in time. Compactness of the
interval and continuity of the coefficient maps suffice for passing
the time integral to the limit. The [bootstrap](../Curvature/Einstein/State/Limit.lean)
then works at every Sobolev order. The [mixed derivatives](../Curvature/Einstein/State/MixedBounds.lean)
and the [sum norm](../Curvature/Einstein/State/Intersection/Space.lean)
enter [the uniform result](../Curvature/Einstein/State/Uniform.lean).

[Lemma 27.50](../Curvature/Einstein/CanonicalSlab.lean) chooses one
solution before the constrained open set. [The constraint identities](../Curvature/Einstein/CanonicalSlab/Constraints.lean)
give both initial gauge jets. [Propagation](../Curvature/Einstein/CanonicalSlab/Propagation.lean)
uses extended distance from the complement, including the case where
the constraint holds everywhere.

## Matching spacelike faces

[Proposition 27.26](../Curvature/Einstein/Cap.lean) uses the open cap
patches as label manifolds. [Relabelling](../Curvature/Einstein/Cap/Relabel.lean)
pulls the second metric and second form back by the specified
diffeomorphism. The [pointwise normal](../Curvature/Einstein/Cap/Spacelike.lean)
is smooth by normalization of the conormal with the common inward sign.
The [polynomial chart](../Curvature/Einstein/Cap/Normal.lean) fixes
the metric and its entire first jet. [Gauge uniqueness](../Curvature/Registration/GaugeUniqueness.lean)
gives the [local isometry](../Curvature/Einstein/Cap/Local.lean).
[Agreement of germs](../Curvature/Registration/SegmentJet.lean) allows
[gluing](../Curvature/Einstein/Cap/Gluing.lean) before the compact
inverse theorem. [Open subtypes](../Curvature/Einstein/Cap/Neighborhood.lean)
also give a diffeomorphism for the empty compact set, even if a total
ambient function in one direction does not exist. [Collars](../Curvature/Einstein/Cap/Collar.lean)
use a single width and the same open label set on the two sides.

## Flux through a graph

[The moving integral](../Curvature/Einstein/GraphFlux/Leibniz.lean)
is parametrized on the unit interval. The two derivatives arising
from the change of variables add up to an exact time derivative and
give the moving boundary term. [The compact flux identity](../Curvature/Einstein/GraphFlux.lean)
is then applied to a cutoff current. [The integrated estimate](../Curvature/Einstein/FluxEstimate.lean)
keeps the original slice bounds, lets the cutoff radius grow, and
only then uses the common norm bound to remove the cutoff.

## First-order state on the filled region

[The first-order system](../Curvature/Einstein/StateEquation.lean)
uses the Euclidean state of forty real components and the Hilbert sum
of its three spatial derivatives. Both equations hold on any open set
where the smooth metric has values in the filled region and satisfies
the reduced equation. The source is polarized before inversion of the
time block. The norm bound uses the suprema of the solved coefficients
over that same region. The [coercivity calculation](../Curvature/Einstein/StateEquation/Coefficients.lean)
gives the lower constant 1/(2Λ) for the time block.

## Waves on increasing annuli

[The end waves](../Curvature/Einstein/EndWaves.lean) use only the single
finite initial order m. The [truncation](../Curvature/Einstein/EndWaves/Truncation.lean)
keeps the order-zero metric deviation in its weighted space. A derivative
of the cutoff supplies the missing weight. [The common evolution](../Curvature/Einstein/EndWaves/Slab.lean)
uses the uniform order-(m+1) bound on the state, while compact support
gives qualitative finiteness at all orders for each fixed truncation.

The [graph estimate](../Curvature/Einstein/EndWaves/Flux.lean) applies
the flux inequality to each spatial jet with one slope bound and sums
the squared estimates. [Curvature derivatives](../Curvature/Einstein/EndWaves/Curvature.lean)
are bounded before evaluating along the graph. Every ambient direction
is retained, and the integral is against Lebesgue measure in the three
base coordinates. The [strip bounds](../Curvature/Einstein/EndWaves/Strip.lean)
use the canonical coefficient region for the Lorentz signature and the
first-jet bound for the time increment.

## Fixed wave collar

[The filled packet](../Curvature/Einstein/Filled.lean) selects the time
width and low coefficient before introducing the family. The
[table](../Curvature/Einstein/Filled/Low.lean) includes boundedness of
the five real sets of norms used in the suprema. This lets a caller
take an estimate at any single time in the closed interval. The
[higher arrays](../Curvature/Einstein/Filled/Ordered.lean) retain every
ordered spacetime word and all matrix entries. For the weighted end
estimate [select the purely spatial words](../Curvature/WaveAtlas/EndSize.lean)
by the injection sending each letter to its successor. At orders one
and two the squared spatial sum is bounded by the squared spacetime
sum. The zeroth component keeps the original metric deviation.

The [normal comparison](../Curvature/WaveAtlas/Transition.lean) uses the
harmonic time coordinate and the speed bound on the first metric only.
It treats both directions of time and includes the boundary of each
moving ball. [Local agreement](../Curvature/WaveAtlas/Local.lean) supplies
a width before choosing a common label in the overlap.
[The normal product](../Curvature/WaveAtlas/Product.lean) is the product
of the open interval subtype with the label manifold. Its time field
and the sign of the clock gradient give the required orientation.
The placement diffeomorphism identifies it with the corresponding
open subset in the ambient product.

[Construction.Plan](../Curvature/WaveAtlas/Construction/Plan.lean) fixes
the enlargement, the selection and the low parameters independently
of the family and higher caps. [The output](../Curvature/WaveAtlas/Construction.lean)
retains the larger normal products, the filled solutions and the
restricted wave charts. The extension includes points outside the
image of a shorter chart. All end translations use one end solution.
The [jet bounds](../Curvature/WaveAtlas/JetBounds.lean) use only higher
caps with indices 3 through p+1. For the first derivative this set
is empty. Repeated original charts count only once in the selection.

## Canonical development on the fixed cylinder

[The region](../Curvature/Einstein/FixedCylinder/Region.lean)
uses the open cone of radius 7/4 and the minimum of half the slab time
and the reciprocal of eight times the propagation speed. A lower bound
for the distance to the complement gives inclusion in the strict region
even at the origin. Both time caps are inside the open cone over the
ball of radius 5/4.

[Localized](../Curvature/Einstein/FixedCylinder/Evolution.lean) describes
the inputs obtained from the spatial cutoff. Its two
Sobolev inputs use the Frobenius norm. The order-two bound fixes a
common slab before the amplitude or higher bounds are chosen. On it
the scaled state estimate holds for every order without division by the
amplitude. [The mixed estimate](../Curvature/Einstein/FixedCylinder/Mixed.lean)
reads the last coordinate derivative as a state row. With j remaining
time derivatives and spatial degree i−1−j, point evaluation uses
two extra spatial orders. The initial bound index is exactly i+1.

For [order zero](../Curvature/Einstein/FixedCylinder/Value.lean),
the derivative of the path of metric entries is the velocity row.
The segment from zero to any time in the closed interval stays in it.
The mean-value bound uses the state estimate at orders (0,2) and
the input deviation at the point. The initial metric differs from the
flat matrix only in its spatial block. Its entry norm is exactly the
Frobenius length of the initial spatial deviation.

[The cutoff estimate](../Curvature/Einstein/FixedCylinder/Cutoff.lean)
takes the L² norm of the finite sum of absolute derivatives of the
fixed cutoff with their binomial coefficients. In each Leibniz term
the other factor is controlled by one Cartesian supremum. The gradient
requires order p+1 and the second form needs only p. The
[constraint transfer](../Curvature/Einstein/FixedCylinder/Germs.lean)
uses equality of germs on the open ball of radius 7/4. It does not impose
any constraint on the transition annulus. The
[canonical development](../Curvature/Einstein/FixedCylinder.lean)
chooses the positive time before all bounds except the order-three
one. The cost function agrees on any two input sequences equal
through max(3,m+2). The bound holds without dividing by the amplitude.
The [geometry](../Curvature/Einstein/FixedCylinder/Geometry.lean)
uses the signature of the filled region and the unit and orthogonality
identities of the actual initial slice.

[The moving preimage](../Curvature/Einstein/SpatialFibre.lean)
uses the augmented map preserving time. The image of the compact
cylinder outside an inverse chart is closed. This excludes additional
preimages near a singleton fibre, even at either endpoint. At a time
with two distinct preimages the two inverse branches remain distinct
nearby. Connectedness then propagates uniqueness from the initial
identity.
