# Initial graphs on the auxiliary strip

## One extension and one cutoff

The [annulus witness](../Curvature/Initial/Annulus/Theorem.lean)
uses the extension already selected by the low-order uniqueness
argument. There are ten multi-indices through order two in three
dimensions and four through order one. Cauchy–Schwarz therefore
costs at most √10 when converting the two square sums to sums.
The decay, shell and higher-order estimates use the same fields.

[The auxiliary estimates](../Curvature/Initial/Annulus/Auxiliary.lean)
use the cutoff specified by the input. [The data theorem](../Curvature/Initial/Annulus/Defects.lean)
keeps the physical and auxiliary fields in the same chart.
Its constants precede the choice of input. The [preparation](../Curvature/Initial/Annulus/Preparation.lean)
counts both orders of each mixed second derivative. This costs
at most √2 in the low norm. Its positive-size hypothesis matters
when passing to the angular assumptions.

## Orientation and the phase

The [graph calculation](../Curvature/Parabolic/Graph/Identities.lean)
uses the ordinary inverse phase. [Horizontal changes of basis](../Curvature/Initial/Continuity/Rotation.lean)
allow any orthogonal plane matrix. Completing it by the vertical
axis preserves the graph description. The [geometric sizes](../Curvature/Initial/Continuity/GeometricRotation.lean)
are invariant under ambient orthogonal changes. The estimates
therefore require no global smooth choice of a frame over the sphere.

The [maximal interval](../Curvature/Initial/Local/Maximal.lean)
uses an extended real upper endpoint. At a finite endpoint a
bounded sixth-order norm, a slope strictly below the threshold
and a uniform positive lower bound for the speed would give
a restart across the endpoint. On each attained prefix the
[extended graph](../Curvature/Initial/GraphExtension.lean)
is affine below the incoming face and continues above the last
leaf for a positive time. This gives actual derivatives at the
two caps.

## Prefix measures and continuation

The [graph measure identity](../Curvature/Initial/GraphMeasures.lean)
includes the boundary leaves. They have zero volume and the
pointwise area and inverse derivative estimates hold there.
In [the first-order estimate](../Curvature/Initial/FirstOrder.lean)
the constant depends on the tensor slots and the preparation.
Real and complex components have the same treatment after taking
the underlying real space. The incoming estimate does not need
a prior bulk integrability hypothesis.

The [product trace](../Curvature/Initial/ProductTrace.lean)
first identifies the spatial square-integrable representative
at every time from the increments. [Truncated quadratic forms](../Curvature/Initial/ProductTrace/Quadratic.lean)
give the half-order bound on every leaf. The
[continuity argument](../Curvature/Initial/ProductTrace/Continuity.lean)
uses the parallelogram identity. This also covers both endpoints
of the interval in [Part 8](../../part08.tex#L3909-L3985).

For [propagation](../Curvature/Initial/Propagation.lean) it would be
circular to use the improved lapse bounds to prove continuity of
the quantities entering the improvement. The [prefix identity](../Curvature/Initial/Propagation/Norms/Volume.lean)
uses positivity of the actual speed. The lapse times leaf area
density is the speed times the square root of the ambient determinant.
[Bulk integrals](../Curvature/Initial/Propagation/Norms/Bulk.lean)
use an integrable majorant, [plane suprema](../Curvature/Initial/Propagation/Norms/Sup.lean)
use uniform decay outside disks, and [running suprema](../Curvature/Initial/Propagation/Norms/Running.lean)
use continuity on compact intervals. The simultaneous improvement
applies on the connected interval of prefixes. Once the bounds
hold, [the graph tail estimates](../Curvature/Initial/GraphTail.lean)
apply with uniform constants. Propagation takes the quantified
improvement witness as a hypothesis.

## Angular definitions and chart compatibility

[The setting](../../part08.tex#L4386-L4842) separates the
[ambient data](../Curvature/Initial/ForcedStrip/Data.lean),
[inverse charts](../Curvature/Initial/ForcedStrip/Phase.lean),
[geometric operators](../Curvature/Initial/ForcedStrip/Geometry.lean)
and [analytic assumptions](../Curvature/Initial/ForcedStrip/Calculus.lean).
[Variations](../Curvature/Initial/ForcedStrip/Variation.lean) are
computed at a fixed physical point in the interior. Density
identifies any continuous extension to the boundary.
The [finiteness conditions](../Curvature/Initial/ForcedStrip/Finiteness.lean)
subtract constant vectors only in the horizontal component sizes.

The [joint inverse](../Curvature/Initial/Strip/Charts.lean)
uses a smooth family of orthogonal frames on an open parameter
domain. The inverse agrees with the physical root on the closed
strip and has positive vertical derivative equal to the reciprocal
speed. The extended inverse is smooth near each cap. The overlap
argument compares physical phases on the same region.

[The strip theorem](../Curvature/Initial/Strip.lean) fixes the
normalized-data constant, then the preparation constant and
improvement witness, then the input. [The case split](../Curvature/Initial/Strip/Uniform.lean)
uses the prescribed minimum threshold. At size zero,
[continuity](../Curvature/Initial/Strip/Data.lean) identifies the
fields pointwise. The affine graph is maximal on the entire
half-line and [its estimates](../Curvature/Initial/Strip/FlatBounds.lean)
use the actual cap of every prefix. At positive size the bootstrap
applies in every orthogonal frame. [The moving family](../Curvature/Initial/Strip/Frame.lean)
uses those same maximal solutions for the parameter estimates.
The theorem takes an improvement witness as input. Its construction
is a later obligation.

[The angular datum](../Curvature/Initial/ForcedStrip.lean) fixes
the finite tensor collection before the common constant. The leaf
calculus inequalities are hypotheses of this definition. In
particular [contraction](../Curvature/Initial/ForcedStrip/Leaf/Contraction.lean)
and [multiplication](../Curvature/Initial/ForcedStrip/Leaf/Multiplier.lean)
specify the actual dual actions on tests. Tangent divergence uses
the closure of the compact tangent tests and a separate estimate
on smooth arguments. The [cap derivatives](../Curvature/Initial/ForcedStrip/Cap.lean)
follow from the smooth local extensions of the phase and the
nonvanishing spatial differential. [Measurability](../Curvature/Initial/ForcedStrip/Measurable.lean)
includes infinite Sobolev sizes. The [strip volume formula](../Curvature/Initial/ForcedStrip/Volume.lean)
uses the lapse times the leaf measure and proves the comparison
with factor √2 under the specified smallness assumption.

## Regular levels

The open set in [the level data](../Curvature/Initial/LocalLevels.lean)
can be smaller than the ambient manifold. Every attained level has
the induced metric and the [positive unit normal](../Curvature/Initial/LevelData.lean).
All differentiations are local. The [trace splitting](../Curvature/Initial/LevelData/TraceSplit.lean)
retains the double normal term when deriving the scalar Hessian
formulas. [The projected gradient](../Curvature/Initial/Structure/Hessian.lean)
uses the ambient metric dual of the differential.

For [the Riccati calculation](../Curvature/Initial/Structure/Riccati.lean)
extend the first argument with values in the nearby tangent
planes. In [the normal commutator](../Curvature/Initial/Structure/Motion.lean)
the mixed curvature acts on the normal. Interchanging the last
two slots supplies the minus sign. The acceleration product
cancels against the corresponding term in
[the derivative of the acceleration](../Curvature/Initial/Structure/Acceleration.lean).
The [surface Ricci identity](../Curvature/Initial/Structure/Surface.lean)
uses the two-dimensional scalar curvature divided by two.
[Codazzi](../Curvature/Initial/Structure/Codazzi.lean) contracts
the derivative and first tensor slots. The [lapse equation](../Curvature/Initial/Structure.lean)
uses the phase relation only after deriving the traced evolution.

The [normal estimates](../Curvature/Initial/Structure/NormalDerivatives/Estimate.lean)
lower the output slot before differentiating. Compare the
difference of the two rank-three tensors in an orthonormal frame
to retain coefficient one on the derivative of the second form.
For [the combined source](../Curvature/Initial/Structure/Reduction.lean),
the [local scalar product rule](../Curvature/Initial/Structure/Reduction/Scalar.lean)
uses smoothness on the open set. [The expansion](../Curvature/Initial/Structure/Reduction/Expansion.lean)
includes both curvature actions. The bound 324 is absolute.
[The divergence calculation](../Curvature/Initial/Structure/Reduction/Dual.lean)
raises the restricted one-form with the leaf metric and allows
an arbitrary smooth ambient test field.

## Scalar commutators

The [calculation in Part 8](../../part08.tex#L9164-L9237) uses
the density in a moving chart. In Lean the same cancellation
follows from [the ambient divergence bracket](../Curvature/Initial/Structure/Commutator.lean).
For a tangent field X, the normal contribution to the ambient
trace is X(log a). This follows by differentiating its
orthogonality to N. Subtracting that contribution gives
[the induced divergence](../Curvature/Initial/Structure/Commutator/Divergence.lean).
The formula holds for every smooth leaf field whose inclusion
agrees locally with X.

Write Z for aN. Its ambient divergence is c + q and its action
on log a is q. The bracket applied to log a cancels the derivative
of q, leaving Xc. Take X to be the leaf gradient. The
[scalar calculation](../Curvature/Initial/Structure/Commutator/Scalar.lean)
uses differentiability of the leaf Laplacian as a function
of the ambient point. The [intrinsic flux](../Curvature/Initial/Structure/Commutator/Flux.lean)
is obtained by raising the restricted one-form and applying
the actual inclusion. The [restriction of B](../Curvature/Initial/Structure/Commutator/Restriction.lean)
has the expected covariant derivative because both normal slots
vanish. In the [lapse specialization](../Curvature/Initial/Structure/Commutator/Lapse.lean)
the two terms containing q times the leaf Laplacian of a cancel.
The two remaining contractions hold in any orthonormal leaf frame.

## Traces and the data map

The [hyperplane trace](../Curvature/Fourier/HyperplaneTrace.lean)
uses both ends of a line for the squared constant 1/2.
For [Borel graphs](../Curvature/Fourier/GraphTrace.lean), choose a
single representative with continuous vertical lines. Agreement
outside one null set of horizontal variables then holds at every
height. Smooth Lipschitz flattening acts on the same physical
classes with norm at most one plus the Lipschitz constant.

[The unitary normalization](../Curvature/Fourier/Normalization.lean)
applies the frequency dilation after the transform with the
2π phase. [The homogeneous isometry](../Curvature/FIO/Homogeneous.lean)
has range all of complex scalar L². The [position](../Curvature/Initial/Inversion.lean)
is an inverse integral plus a smooth compactly supported correction.
The first row uses this very position in the homogeneous space.
The second is a pointwise smooth function. [Its realization](../Curvature/Initial/Inversion/Operator.lean)
as a pair of L² classes uses the subspace on which it is square
integrable. [The first-order spaces](../Curvature/Initial/Inversion/Spaces.lean)
use the square sum over signs and the sum of the value and derivative
norms. [The earlier Hilbert spaces](../Curvature/FIO/Coupled.lean)
use the square sum for both operations.

## Closed prefix geometry

[The level chart](../Curvature/Initial/PrefixLevels/Chart.lean)
uses the horizontal projection globally on an attained leaf.
Its inverse inserts the graph height at that time. In these
coordinates [the metric coefficients](../Curvature/Initial/PrefixLevels/Metric.lean)
are exactly the pullback matrix. The coordinate formulas for
the Levi-Civita connection and for half the scalar curvature
then identify the connection and Gaussian curvature.

For the phase equation at a cap use
[uniqueness of the differential](../Curvature/Initial/PrefixLevels/Caps.lean)
on the closed image. The prefix has positive time length,
and the derivative of the graph map is onto at every point.
Two ambient smooth functions agreeing on the closed image therefore
have the same differential there. This uses no equation outside
the prefix. The [acceleration comparison](../Curvature/Initial/PrefixLevels/Acceleration.lean)
uses the pointwise lower lapse bound.

In the [normal lapse equation](../Curvature/Initial/Structure/NormalLapse.lean)
differentiate the source on the open domain. The divergence
of the restricted one-form changes sign when passing to H.
Differentiating the normal slot of J contributes the acceleration.
The remaining estimate for h₁ is recorded separately in the ledger.
