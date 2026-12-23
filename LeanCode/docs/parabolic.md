# Parabolic estimates on the plane

## Orders, products and substitution

[The Fourier conventions](../Curvature/Parabolic/Fourier.lean)
keep the real subspace of each complex order and the full
Euclidean length of each list. The [product bounds](../Curvature/Sobolev/Product.lean)
use the squared one-letter identity for the Sobolev norm.
The identity letter differentiates neither factor and occurs
once. The coarse recurrence gives a factor of two at each
step. Keeping the undifferentiated first factor in the supremum
norm gives the successive coefficients 1, 3, 7 and 15 on the
remaining terms. This is the proof in [Part 1](../../Blueprint/part01.tex#L6122-L6158).

[The mixed seminorm](../Curvature/Parabolic/Composition/Gamma.lean)
counts multi-indices once and bounds every ordered derivative
word. In the [compact estimates](../Curvature/Parabolic/Composition/Compact.lean)
the value needs four derivatives and the difference needs five.
For large spatial argument subtract the fixed exterior value
before taking an inhomogeneous norm. [Completion](../Curvature/Parabolic/Composition/Static.lean)
and bounded evaluation identify the limit at every spatial
point. For [smoothness](../Curvature/Parabolic/Composition/Derivative.lean)
the candidate differential has continuous rows in the Sobolev
norm. Integrating along a segment and evaluating pointwise
identifies this differential in the Banach space. The
[coefficient bounds](../Curvature/Parabolic/Coefficients.lean)
omit any restriction with a zero denominator when choosing
the contraction time.

## Time and order compatibility

An [energy triple](../Curvature/Parabolic/EnergySpace/Basic.lean)
has a continuous path of order s+1 on the closed interval.
The order-s+2 lift and order-s velocity are Bochner classes
on the open interval. The lift agrees with the path almost
everywhere at the lower order. The primitive identity holds
at every time. [Translation](../Curvature/Parabolic/Translation.lean)
acts on all three fields by the same spatial shift. Smoothness
in the shift requires the corresponding extra spatial orders.

[The projection model](../Curvature/Parabolic/HeatInverse/Model.lean)
uses the negative Laplacian for the unshifted heat equation.
Its two norm identities separate the trace estimate from the
lift estimate. The bounded projected equation can use a continuous
primitive of the forcing even when the latter has no continuous
representative. The required inverse bound is 9 on the duration
range of [Corollary 20.6](../../Blueprint/part04.tex#L5364-L5491).

## The zero-trace inverse

[Completeness](../Curvature/Parabolic/EnergySpace/Complete.lean)
is proved for the full energy space and its zero-trace subspace.
For a convergent sequence of triples take an almost-everywhere
convergent subsequence of the lifts. Uniform convergence of the
paths gives the compatibility identity for the limit. The bounded
primitive operator passes the other identity to the limit at every
time. Evaluation at zero is continuous.

[The band equation](../Curvature/Parabolic/HeatInverse/Volterra.lean)
uses a continuous primitive of the projected forcing. For any
energy triple project its identity onto a bounded band and apply
[the quadratic rule](../Curvature/Parabolic/HeatInverse/Quadratic.lean)
to the underlying real space. The estimate for the actual triple
follows by strong convergence. For a duration at most four, the
trace path costs three, the lift five and the velocity one.
The [heat operator](../Curvature/Parabolic/HeatInverse/Inverse.lean)
therefore has closed range. Its range contains every projection
of each forcing term. Density proves surjectivity and the same
estimate proves uniqueness. [Both scalar fields](../Curvature/Parabolic/HeatInverse.lean)
have the bound 9, with a separate zero-trace bound on every
positive interval.

## One solution at every order

[Time jets](../Curvature/Parabolic/SmoothGraph/Steps.lean) record
smooth maps of the parameters into spaces of continuous paths.
Differentiate the increment between arbitrary times to commute
the parameter and time derivatives. The chain rule for
[the seven path entries](../Curvature/Parabolic/SmoothGraph/Arguments.lean)
keeps the four ordered second derivatives separate. Only the
original point of the substituted path is constrained to the open
set. The displacement identity passes to successive time jets
by bounded evaluation and uniqueness on a nondegenerate interval.
[The spatial lift](../Curvature/Parabolic/SmoothGraph/Spatial.lean)
uses powers of the shifted Laplacian in the displacement variable,
then inverts their symbols. Equality in the common order-zero
space lifts the time increments to every spatial order.
[Pointwise regularity](../Curvature/Parabolic/Pointwise.lean)
gives joint smoothness on the closed strip. Suprema over the whole
plane use bounded spatial evaluation at a sufficiently high order
and compactness in parameters and time.

The [smooth fixed point](../Curvature/Parabolic/Graph/Solve.lean)
is selected directly in the closed energy unit ball as in
[Part 4](../../Blueprint/part04.tex#L6563-L6681). The bound 1/2 puts the
point in the open ball. The Lipschitz bound 1/4 there gives
the inverse of the unknown derivative by a Neumann series.
Continuity keeps each local implicit solution in the ball, so
uniqueness identifies it with the original choice. The
[forcing](../Curvature/Parabolic/Graph/FamilyForcing.lean)
uses the enlarged disk for joint smoothness and the shifted
original disk for the estimates. The exterior value at zero
slope vanishes on both. [Translation](../Curvature/Parabolic/Graph/Translate/Forcing.lean)
preserves the equation almost everywhere and its fixed point
at every time. The [primitive](../Curvature/Parabolic/Graph/Primitive.lean)
uses the square-integrable lift for the Hessian and the continuous
path for the slope. The [family result](../Curvature/Parabolic/Graph/Restart.lean)
and the [individual result](../Curvature/Parabolic/Graph/Individual.lean)
use the same duration, including parameter dimension zero.

## Continuation and comparison

[Ordered derivatives](../Curvature/Parabolic/Continuation/Ordered.lean)
carry the full Hilbert sum over the coordinate word. The
[adjacent inequalities](../Curvature/Parabolic/Continuation/GN.lean)
use the derivative of the radial power map at zero as well as
at nonzero inputs. Logarithmic convexity includes both zero
endpoints. In [the differentiated forcing](../Curvature/Parabolic/Continuation/ForcingFive.lean)
every highest-weight term either retains a small leading matrix
or has at least two positive-order factors. Lower-order terms
can depend on the input bounds. The [numerical threshold](../Curvature/Parabolic/Continuation/Threshold.lean)
uses only the first group. The [sixth-order estimate](../Curvature/Parabolic/Continuation/Sixth.lean)
applies on every attained prefix before taking the supremum
on the half-open interval.

The [maximum test](../Curvature/Parabolic/Continuation/Maximum.lean)
uses the same line argument as graph tangency at regularity two.
The matrix square root provides a sum of directional tests on
the plane. [The barrier](../Curvature/Parabolic/Continuation/Barrier.lean)
works with either sign, unbounded exterior domains and zero
data. This supplies [interval uniqueness](../Curvature/Parabolic/Continuation/Uniqueness.lean).
The [weighted estimates](../Curvature/Parabolic/Continuation/Weighted.lean)
and [overlapping windows](../Curvature/Parabolic/Continuation/Windows.lean)
retain actual endpoint derivatives. The windows are chosen from
a single central parameter and successive open neighbourhoods
shrink only finitely many times. Agreement on the extensions
comes from uniqueness, including beyond the original last time.

## Interior estimates

The [next derivative bound](../Curvature/Parabolic/Interior.lean)
and [its manuscript proof](../../Blueprint/part04.tex#L7988-L8076) use a
maximum of the cutoff times the squared gradient divided by the
positive auxiliary function. If the maximum is M, subtract M
times that auxiliary function from the numerator. The difference
has a zero maximum at the same point. Differentiating this
difference avoids derivatives of the reciprocal. Reserve half the
negative squared Hessian term to absorb the cutoff cross term.
The [quartic estimate](../Curvature/Parabolic/Interior/Quantitative.lean)
uses the smallness threshold only when the flag is one. The
[cutoff](../Curvature/Parabolic/Interior/Cutoff.lean) excludes
the bottom and sides, leaving the upper face to a one-sided test.

[Mixed derivatives](../Curvature/Parabolic/Interior/Mixed.lean)
use the zero flag at every order. A spatial derivative costs
one input order and a time derivative costs two.
[The overlapping cylinders](../../Blueprint/part10.tex#L6830-L6919) use
the nonzero flag at orders two and three. Their common smallness
threshold can still be chosen before the requested higher order.
