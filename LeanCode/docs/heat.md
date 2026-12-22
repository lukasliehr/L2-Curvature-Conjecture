# Closed forms and connection energy

## Pairings and the operator

[The analytic conventions](../Curvature/Heat/Background.lean) write the
pairing linear in the first variable as `inner 𝕜 v u`. The real continuous
calculus for a [positive contraction](../Curvature/Heat/Calculus.lean)
restricts the symbol to its real spectrum in the closed unit interval.
The order bound uses the supremum of the signed symbol. An empty
spectrum forces the identity operator to vanish.

A [closed form](../Curvature/Heat/ClosedForm.lean) has a second Hilbert
space and an injective dense linear contraction into the ambient space.
The difference of the two inner products gives the energy. The adjoint
of the inclusion gives the [resolvent into the form domain](../Curvature/Heat/Resolvent/Bounded.lean).
Composing with the inclusion gives the positive contraction on the
ambient space. The [generator](../Curvature/Heat/Resolvent/Generator.lean)
is a `LinearPMap` on its exact range. Equality with its Hilbert adjoint
includes domain equality.

## Plane and general manifold

[Plane bundles](../Curvature/Heat/Plane/Bundle.lean) have an actual real
smooth vector bundle, metric and compatible connection. Complexify each
fibre. A single Borel isometry represents all the section classes, also
at exponent infinity. The inverse metric determines an orthonormal
coframe for the derivative target. The [scalar case](../Curvature/Heat/PlaneScalar.lean)
uses the trivial line and the ordinary differential.

The [completion](../Curvature/Heat/ClosedForm/Gradient.lean) is the
closure of the test graph in the Hilbert sum of the section and form
spaces. Test density and integration by parts make its first projection
injective. To identify a [weak gradient](../Curvature/Heat/WeakGradient.lean),
pair with compact smooth sections and invert the coordinate weight in
the adjoint test. Each localized coefficient then has a scalar weak
derivative. Smooth approximation of that coefficient times a compact
test section converges in the graph norm. Cutoffs on increasing balls
recover the pair on the plane. The argument works when the section
vanishes, with no bound on the connection coefficients at infinity.

On [general manifolds](../Curvature/Heat/Hermitian.lean) the underlying
real metric supplies the measurable orthonormal frame. The complex
scalar action descends to the same almost-everywhere quotient. One-forms
are sections of the hom bundle. The sum of their fibre pairings on an
orthonormal tangent frame is independent of that frame. Integration by
parts uses a compactly supported scalar current with the connection
metric rule. The complexification construction also provides this
connection for a real input bundle, including rank zero.

The [trace on the lower cut](../Curvature/Atoms/WeakRegular.lean)
uses the range of the fourth root of the resolvent and the norm of
its unique preimage. This gives the zero trace space on the empty cut.
Both null regularity tests retain the same constant.

## Fractional orders and spectral bands

[Quadratic interpolation](../Curvature/Interpolation/Quadratic.lean)
starts with injections into a common algebraic space. A cost
is taken only over actual decompositions. Integration on the
positive half-line gives an extended seminorm with a linear
finite domain. For a contractive inclusion the [lower bound](../Curvature/Interpolation/Lower.lean)
uses the same [scalar integral](../Curvature/Interpolation/Constant.lean)
as the exact resolvent calculation.

For a positive injective contraction R, represent the order-a space
by the image of R raised to the power a/2 with its preimage norm.
[Completing the square](../Curvature/Heat/Scale/Minimum.lean) in the
preimage variable gives the minimum at each positive parameter.
The bounded calculus commutes with the [truncated integrals](../Curvature/Heat/Scale/Truncated.lean).
At zero the scalar error need not tend to zero. Multiplication by
the spectral coordinate controls it uniformly, and density of the
range of R gives [strong convergence](../Curvature/Heat/Scale/Strong.lean).
In the reverse direction, finite cost makes the approximate
preimages Cauchy. The [range identification](../Curvature/Heat/Scale/Range.lean)
and [operator estimate](../Curvature/Heat/Scale/Operators.lean)
retain the exact normalization.

[Form interpolation](../Curvature/Heat/FormInterpolation.lean)
identifies the fixed spaces of conjugation for the real result.
The [heat bands](../Curvature/Heat/Bands.lean) use one cutoff for
both sections and covectors. The real and complex half-order
comparisons use the same normalized cost.

## Plane and frame comparison

[The plane resolution](../Curvature/Sharp/Resolution.lean) gives
the same Fourier representative for both input classes. The
[square sum](../Curvature/Sharp/SquareSum.lean) keeps extended
values and constants uniform in the target dimension. The
[single block estimate](../Curvature/Sharp/SingleBlock.lean)
recovers the stationary case by constant extension over a unit
interval. The [fractional multiplier](../Curvature/Sharp/Fractional.lean)
uses the same weight for both scalar norms.

For [frame components](../Curvature/Sharp/Frame.lean) the slab norm
uses coordinate time and Lebesgue measure. The leaf norm uses
metric volume and contracts the new derivative slot with the
inverse metric. [Compact tests](../Curvature/Sharp/Frame/Endpoint.lean)
are dense in both order-one spaces. The extensions agree in the
order-zero space, which identifies both inverses. The [weak
gradient](../Curvature/Sharp/Frame/Characterization.lean) is tested
by the real pairing with compact covectors. The formal adjoint
retains the connection on the old tensor slots.

## Common heat profiles

Start with a [normalized bump](../Curvature/Heat/Profile/Existence.lean).
Adding the derivative of the time variable times the profile,
divided by the nonzero integer k, multiplies moment j by
1 − j/k. This kills the chosen moment and preserves the mass
and all earlier zeros. [Integration by parts](../Curvature/Heat/Profile/Laurent.lean)
takes place inside the positive half-line, including for negative
powers. The [operator integrals](../Curvature/Heat/Profile.lean)
use continuity for positive times and contraction. Evaluation
gives the corresponding integral on each vector.

The [common choice](../Curvature/Initial/Dyadic.lean) fixes
order 64, one profile and one cutoff before the leaf parameter.
The [leaf construction](../Curvature/Initial/TensorLeaf.lean)
uses the metric frame on a comparable plane without a global
integrability assumption on its derivative. The
[tensor blocks](../Curvature/Initial/TensorBlocks.lean) use
the same profile in every rank. Their restriction to real
sections commutes with the integral, and each block is the
difference of the two adjacent low operators.

## Frame hypotheses and varying planes

The [framed plane](../Curvature/Sharp/Frame/Basic.lean) accepts an
extended bound on the fourth norm of the frame derivative. Its default
is the original sharp trace bound. Only the purely geometric maps,
the real Hilbert spaces and the compact test formulas use the extra
generality. The sharp trace comparison still uses its finite bound.
Taking the extended bound to be infinity permits a smooth orthonormal
frame in the measurable calculus without assuming global integrability
of its derivative.

[Profile operators](../Curvature/Heat/ProfileOperators.lean) are
Bochner integrals on each bundle, including the fixed real subspace.
The [inhomogeneous resolution](../Curvature/Heat/Resolutions.lean)
uses the low operator at index −1 for the zero block. Strong summation
holds over arbitrary finite subsets even for profiles changing sign.
The [comparison matrices](../Curvature/Heat/Matrices.lean) use the
least admissible window and the same cutoff for every leaf. The
reverse comparison factors the spectral band through the finite
sum of heat operators on that window.

For [measurability in time](../Curvature/Heat/Parameter.lean) fix one
compact smooth input list. The [trial energy](../Curvature/Heat/Parameter/Energy.lean)
uses only the pivot error and the squared gradient norm of the trial.
Its difference from the minimum equals the squared form distance
to the [variational solution](../Curvature/Heat/Parameter/Frame.lean).
The union of the open strict epigraphs of the continuous energies
has a [countable subcover](../Curvature/Heat/Parameter/Selection.lean)
in time × ℝ. Choosing the first test within 2⁻ⁿ of the minimum
gives measurable lists converging at every time. The countable set
may depend on the input. Density in the fixed real space and
simple approximation then give the [family theorem](../Curvature/Heat/Parameter/Family.lean).
All comparison constants can depend on time.

The [three-frequency product](../Curvature/Sharp/ProductEnvelope/Localized.lean)
uses the stationary multiplier estimate twice. Each smooth localized
factor can serve as multiplier, with its size bounded by twice the
band constant times its frequency and second norm. The geometric
mean gives both decay factors without dividing by the input norms.
The [sequence bound](../Curvature/Sharp/EnvelopeSum.lean) uses the
exact mass 3 + 2√2 of the half-exponential weight on the integers.

## Time representatives and the trace estimates

The [energy envelope](../Curvature/Sharp/EnergyEnvelope.lean)
controls the sequence of trace sizes by 35 times the energy norm.
For continuity in the half-order space, the squared weighted
block increments are dominated by four times the squared
trace sizes. This works at the initial and terminal times.
The [differentiated product](../Curvature/Sharp/DerivativeEnvelope.lean)
uses the time product rule on a pair of Hilbert-space paths.
Each projection of the [primitive](../Curvature/Sharp/IntegratedDerivative.lean)
is identified in the common distribution space before summing
in the continuous path norm. This preserves the ray integral at
every time.

In the [field interface](../Curvature/Sharp/Interface.lean) the
joint input has a Borel representative. The exceptional set for
finite area norm is measurable, and on it the input is set to zero.
Two such choices yield the same list at almost every time by
Tonelli. A prescribed list used for an ordinary supremum retains
all its time values.

## Parallel frames on the plane

[The planar geometry](../Curvature/Optical/Planar/Basic.lean)
requires the uniform metric and mixed frame bounds. A bound on the
spatial derivative of the volume density enters separately in
[the sharp setting](../Curvature/Optical/Planar/Setting.lean).
The [transition formulas](../Curvature/Optical/Planar/Transition.lean)
give the derivatives of the basis and its dual within the time
interval. The first variation of the tensor action on arbitrary
powers follows by applying the [matrix derivative formula](../Curvature/Optical/Planar/Matrix.lean)
to affine paths with the given first jets. Thus products and
contractions of mixed tensors can be differentiated in the
[parallel basis](../Curvature/Optical/Planar/Parallel.lean) right
up to the endpoints.

[Weak derivatives](../Curvature/Optical/Planar/Weak.lean) use compact
tests in the open slab. The [continuous time trace](../Curvature/Optical/Planar/Trace.lean)
has values in the fixed real list space. At zero its inverse image
under the frame map is the input to the initial area interpolation
norm. The [extended energy](../Curvature/Optical/Planar/Energy.lean)
is infinite if the three finite slab terms cannot be realized.
For smooth fields it agrees, including infinite values, with
[the sharp trace energy](../Curvature/Sharp/Planar/Basic.lean).
The [scalarization estimates](../Curvature/Optical/Planar/Scalarization.lean)
use unweighted Lebesgue measure on the orthonormal components of
the gradient, keeping its extra covariant index first.
