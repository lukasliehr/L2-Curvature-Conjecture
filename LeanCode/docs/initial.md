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
of the interval in [Part 8](../../Blueprint/part08.tex#L3909-L3985).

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

[The setting](../../Blueprint/part08.tex#L4386-L4842) separates the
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

The [calculation in Part 8](../../Blueprint/part08.tex#L9164-L9237) uses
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
The [pointwise estimate](../Curvature/Initial/Structure/NormalLapse/Estimate.lean)
uses the same source with numerical constant 700. It only uses the
lapse bounds at the point. In the [commutator estimate](../Curvature/Initial/Structure/NormalLapse/Commutator.lean)
the trace of the derivative of B uses an ambient frame, while the
leaf divergence uses the two included tangent vectors. The
[normal derivative of the acceleration](../Curvature/Initial/Structure/NormalLapse/Acceleration/Normal.lean)
has a normal component. The two tangential terms involving q cancel
before taking absolute values. All [three product terms](../Curvature/Initial/Structure/NormalLapse/Acceleration.lean)
in the derivative of k(α,N) remain. The [trace bounds](../Curvature/Initial/Structure/NormalLapse/Traces.lean)
apply to the full ambient covariant derivatives. The [tensor estimates](../Curvature/Geometry/TensorEvaluation.lean)
work in both the ambient and induced metrics.

## Angular variations on a fixed strip

The [level comparison](../Curvature/Initial/ForcedStrip/Levels.lean)
starts with the prescribed global Cartesian phase on the open interior.
At a cap take a smooth local extension. Its spatial differential agrees
with the within differential on the closed strip by uniqueness.
The [leaf chart](../Curvature/Initial/ForcedStrip/Levels/Chart.lean)
identifies the inverse germ with the horizontal graph. This gives
the endpoint connection and Hessian formulas without using the
phase equation outside the strip.

The [round variations](../Curvature/Initial/ForcedStrip/Angular/Round.lean)
differentiate along a great circle while holding the physical point
fixed. The [incoming values](../Curvature/Initial/ForcedStrip/Angular/Collar.lean)
follow from the open collar and continuity at its lower end. The
[operator variations](../Curvature/Initial/ForcedStrip/LapseVariation.lean)
keep a fixed scalar germ when defining the coefficient derivatives.
Applying the product rule to the moving lapse adds the terms with
the differentiated input. In the second variation the normal-normal
Hessian contributes the positive coefficient of Nq.

The [reciprocal powers](../Curvature/Initial/ForcedStrip/LapseMultipliers.lean)
act on the scalar horizontal Sobolev classes by duality against compact
tests. The same action applies to every Cartesian component. The
[thresholds](../Curvature/Initial/ForcedStrip/FirstThresholds.lean)
fix these bounds and the graph estimate before the datum. The
[first normal estimates](../Curvature/Initial/ForcedStrip/FirstNormal.lean)
use the larger threshold for the first derivatives and the smaller
joint threshold for the trace result. [Fatou's lemma](../Curvature/Initial/ForcedStrip/FirstNormal/Gradient/Fatou.lean)
upgrades the essential bounds to bounds at all times. In the
[projected Riccati variation](../Curvature/Initial/ForcedStrip/FirstTheta/Riccati/Variation.lean)
the terms containing r times the second form cancel. The
[full derivative](../Curvature/Initial/ForcedStrip/FirstTheta/Slots.lean)
also uses the two normal rows, including the double normal slot.
The [first variation estimate](../Curvature/Initial/ForcedStrip/FirstTheta.lean)
uses the zero incoming trace to control the undifferentiated tensor.

## Tangential estimate for an ambient vector

The [graph estimate](../Curvature/Initial/ForcedStrip/VectorTrace.lean)
uses the [fields and norms](../Curvature/Initial/ForcedStrip/VectorTrace/Basic.lean)
from Proposition 49.20. The derivative identity for the vector is
assumed only on tangent arguments. The constant vector is subtracted
only in the horizontal components and the final Euclidean supremum.
The [transferred norms](../Curvature/Initial/ForcedStrip/VectorTrace/Transfer.lean)
use the lapse times the area density to pass between the strip and
the planar product measure in both directions.

The [same second derivative array](../Curvature/Initial/ForcedStrip/VectorTrace/Geometry.lean)
can be computed in coordinates, by differentiating the tangent
identity, or by subtracting the intrinsic connection. The horizontal
projection of the derivative of a graph column vanishes. Recover
that vertical vector from its normal component, then project the
ambient covariant derivative to control the leaf connection. The
[error estimates](../Curvature/Initial/ForcedStrip/VectorTrace/Errors.lean)
use the derivatives of both the ambient connection and the
endomorphism. In the [elliptic estimate](../Curvature/Initial/ForcedStrip/VectorTrace/Elliptic.lean)
symmetry of the ordered second partials controls the antisymmetric
part of the tangential array. The [planar calculation](../Curvature/Initial/ForcedStrip/VectorTrace/Plane.lean)
identifies the Fourier derivatives with the classical ones.

For [time regularity](../Curvature/Initial/ForcedStrip/VectorTrace/Time.lean)
apply the trace assumption directly to each scalar entry of the
connection evaluated on the normal. Its full derivative is controlled
by the spatial derivative of the connection and the two fourth-power
bounds. The [incoming trace](../Curvature/Initial/ForcedStrip/VectorTrace/Incoming.lean)
holds for every time, including the two endpoints. The strong paths
supply finiteness before [absorption](../Curvature/Initial/ForcedStrip/VectorTrace/Absorb.lean).
The argument uses no division by the data norm.

## Spectral spaces and the signed operators

The [operator conventions](../Curvature/Analysis/Operator.lean)
use the first-linear pairing and the inherited norm on the range.
The [homogeneous spectral pair](../Curvature/FIO/Spectral/Spaces.lean)
stores both components after multiplication by the radius, with the
unweighted representative set to zero at the null origin. The
[core approximation](../Curvature/FIO/Spectral.lean) approximates
the sum of the value and radius coordinates by punctured tests.
Dividing by one plus the radius gives a single sequence converging
in both norms. The first-order graph and the homogeneous energy
target use the existing realizations.

The [phase operators](../Curvature/Initial/Bounds.lean) use arbitrary
frequency balls, including low frequencies. On annular inputs they
agree with the original inversion operators. The [graph data](../Curvature/Initial/Bounds/Graphs.lean)
have no prescribed affine exterior. For the [scalar assembly](../Curvature/Initial/ScalarAssembly.lean)
the metric has a flat exterior, while the affine phase exterior is
a separate comparison hypothesis. [Radial integration](../Curvature/Initial/ScalarAssembly/Rays.lean)
has one exceptional set of directions independent of the spatial
point and amplitude. The [radial Plancherel theorem](../Curvature/Initial/RadialPlancherel.lean)
adds the exceptional set for the second radial integral and uses the
same null-set convention for all real values of the line parameter.

## Joint angular forcing

For [the first source](../Curvature/Initial/ForcedStrip/Forcing/First.lean)
the bound in order zero holds at the first threshold. In particular
it uses no graph estimate for second derivatives of W. The two
[commutator formulas](../Curvature/Initial/ForcedStrip/Forcing/Cancellation/Caps.lean)
hold through the caps. The terms containing the product of r and
the leaf Laplacian of a cancel before estimating the normal derivative.

The [normal derivative of J](../Curvature/Initial/ForcedStrip/Forcing/Joint.lean)
contains three divergences and the two separate differentiated
constraint defects. The flux from the joint identity uses the
tangential projection of the metric dual. The [velocity derivative](../Curvature/Initial/ForcedStrip/Forcing/Velocity/Identity.lean)
cancels the two products of r and the tangential gradient of a.
Its [remainder](../Curvature/Initial/ForcedStrip/Forcing/Velocity/Bulk.lean)
is controlled in the second mixed norm. The [derivative of P](../Curvature/Initial/ForcedStrip/Forcing/Products/Identity.lean)
keeps the multiplicity two of both weak products from the last slot of k.
In the [weak estimates](../Curvature/Initial/ForcedStrip/Forcing/Weak/Lapse.lean),
apply the reciprocal lapse multiplier to the input of order one half
before forming the product of order minus three halves.

The [joint bound](../Curvature/Initial/ForcedStrip/Forcing.lean)
combines both forcing terms already at the first threshold. For the
half-order bound on the varied mean curvature, write H₁ as −v + 2k(N,W)
and contract k with N and then W. The two derivatives of the compact
defects in the normal source are included. The [first angular theorem](../Curvature/Initial/ForcedStrip/First.lean)
uses a finite comparison size before absorption. Its threshold and
constant are selected before the datum. The proof uses the coarser
metric factor 2 and closes the comparison size at 4.

For the [second lapse](../Curvature/Initial/ForcedStrip/SecondLapse.lean),
multiply the negative half-order source Nq by W twice. The
[acceleration identity](../Curvature/Initial/ForcedStrip/SecondNormal/Acceleration/Identity.lean)
places a in front of δα. Differentiate that identity once before dividing
by a, so the lapse derivative pairs with δα in fourth norms.
The [second normal](../Curvature/Initial/ForcedStrip/SecondNormal.lean)
uses the same graph estimate with flat value −ω. The [second angular
theorem](../Curvature/Initial/ForcedStrip/Second.lean) applies the lapse
bound at a finite size depending on the total second variation. Both
ordinary endpoint traces survive the absorption.

## Exterior cap data and spatial coarea

For [both normalized metrics](../Curvature/Initial/Cap.lean) the ordered
derivative estimate holds at every real scale at least one. Its
dyadic specialization uses one envelope for all derivative orders.
The [exterior derivative arrays](../Curvature/Initial/Cap/Outer.lean)
use the scale equal to the spatial radius off the transition shell.
Every spatial derivative of the metric and even the undifferentiated
second form gain a factor of the reciprocal radius. This gives
the square-integrable majorant Cη/(1+|x|²) both in space and after
pullback to the graph plane in either orientation. The [round norm](../Curvature/Initial/Cap/Outer/Frame.lean)
is independent of the chosen tangent frame. The [physical transfer](../Curvature/Initial/PhysicalTransfer.lean)
keeps the physical inverse distinct from the auxiliary metric.

[Regular level sets](../Curvature/Measure/Coarea/Regular.lean)
carry the induced metric area. The spatial formula uses the positive
inverse gradient length on the open domain and applies to Borel
nonnegative functions and integrable complex functions. Empty levels
give zero. The smooth manifold theorem and the finite regularity
of the cap hypotheses have different assumptions.

## Scalar branch and removal of the cutoff

[The branch](../Curvature/FIO/Branch.lean) uses one compact set and
radial cutoff for both signs. The top scale denotes no cutoff.
The finite scales are positive integers. The mixed derivative bounds
are uniform in both orders of differentiation. The [oscillation
estimate](../Curvature/FIO/Oscillation.lean) supplies power-seven
decay for the Gram kernel and for each compact test.

For [translated cubes](../Curvature/FIO/Cubes.lean) use one measurable
representative of the global input and identify each restriction
almost everywhere. The [averaging proof](../Curvature/FIO/CubeAverage.lean)
integrates over centres first, using their exact overlap volume.
The loss uses the first moment of the kernel majorant. Choose the side
length first and the cutoff second, retaining 7/16 as a squared lower
bound on the dense subspace.

For the [finite inverse](../Curvature/FIO/CutoffInverse.lean) a
nonsurjective bounded-below operator would yield arbitrarily large
orthonormal families contradicting the kernel square-sum estimate.
In the [limit](../Curvature/FIO/Removal.lean), test the cutoff error
against a fixed compact smooth function uniformly on the spectral
unit ball. Only after passing to the limit approximate the orthogonal
vector by these tests. The inverse norm 2/√3 uses the original
uncut lower bound. The inverses converge strongly on each fixed input.

## Trial estimates and the selected strip

The [branch energy estimate](../Curvature/Initial/BranchEnergy.lean)
starts with a common graph-coordinate path for each member of the
source array. The source formula, product rule and endpoint trace
use the same path. The [parabolic estimate](../Curvature/Initial/StripParabolic.lean)
retains the ordinary time supremum at all three orders. The
[incoming estimates](../Curvature/Initial/IncomingAll.lean) bound
the coefficient derivatives and give the small multiplier bounds
for both the inverse metric perturbation and the horizontal drift.

The [normal lapse estimate](../Curvature/Initial/NormalLapseEstimate.lean)
uses the actual scalar and momentum constraint defects of the
auxiliary pair. [Differentiating the flux](../Curvature/Initial/FluxDerivative.lean)
uses that a graph-coordinate vector has fixed horizontal projection.
Its ordinary derivative is vertical and the coefficient follows from
differentiating orthogonality to the unit normal. The phase equation
extends into the flat collar and above the final leaf, so an open
lapse interval contains both caps. The [heat estimate](../Curvature/Initial/HeatRecovery.lean)
and [spatial improvement](../Curvature/Initial/SpatialImprovement.lean)
use the same rotated pair and the fixed annular defect bound.

For [trial curvature](../Curvature/Initial/TrialCurvature.lean), take
the plane trace of the resolved graph second form. One derivative
leaves only the inverse metric perturbation times the third derivatives
of the height at top order. Hodge on the two curl-free Hessian
columns gives the exact second-norm identity. Weighted jets first
ensure finiteness. The threshold 1/(16 A₀) absorbs this term before
recovering the all-tangent components of the derivative of the second
form. The normal differentiating slot uses the Riccati formula in
terms of Gauss and Ricci curvature. [Part 8](../../Blueprint/part08.tex#L10424-L10532)
contains this calculation. The [geometry bound](../Curvature/Initial/PrefixGeometry.lean)
uses the vertical component of the unit conormal to control W and
then integrates the speed error.

[Horizontal calculus](../Curvature/Initial/HorizontalCalculus.lean)
uses only one direction at a time. The [completed first-order
graph](../Curvature/Initial/HorizontalCompletion.lean) uses common
compact smooth approximants for every slot and both derivative
columns. The smooth estimates make the two norms control each other.
At the limit the order-zero inclusion identifies each physical
component with the given measurable field. This retains the same
two comparison constants in the completed graph.

[Selection](../Curvature/Initial/StripSelection.lean) identifies
the physical inverse in any horizontal frame. Smooth local frames
are needed for angular differentiation. A global system of chosen
bases need not depend continuously on the direction. The [angular
jets](../Curvature/Initial/AngularDecay.lean) and [finiteness proof](../Curvature/Initial/AngularFiniteness.lean)
use local bounds for membership. The quantitative constants in
[the input theorem](../Curvature/Initial/StripInputs.lean) are
chosen before the input. [Tensor traces](../Curvature/Initial/StripTraces.lean)
use exact rotation of the covariant derivative and its length, and
a finite change of Cartesian components in the horizontal norm.
The [normal packet](../Curvature/Initial/NormalPacket.lean) also
treats zero size, with the original cap derivatives.

For [two angular derivatives](../Curvature/Initial/SelectedAngular.lean)
differentiate in angle at a fixed physical point. Integrate the
spatial differentials along each fixed horizontal coordinate from
time −3/2, in either time direction. The second lapse variation
enters through an integrable vertical bound from the area supremum
and the half-integer trace. The round Hessian bound follows by
polarization. The separate spatial cutoff costs only its first
derivative supremum, after fixing the strip constants.

## Synthesis over spectral caps

[The synthesis](../Curvature/Aggregation/Synthesis.lean) of an amplitude on the spectral annulus is stated for
covariant tensors of any rank and for [sections of the tensor bundles](../Curvature/Aggregation/SynthesisBundles.lean).
The spectral density is a Borel function which vanishes off the annulus. [Cap families](../Curvature/Aggregation/CapOperators.lean)
are finite families of pieces of the sphere with a bound N for the number of pieces over each direction,
and the square sum over the pieces costs the factor N. [The transport](../Curvature/Aggregation/NormalTransport.lean) along the normal
lines uses the same families.
