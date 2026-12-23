# Mixed tensors and coordinate changes

The files under [Tensor](../Curvature/Tensor/) implement
[10.11–10.12](../../Blueprint/part02.tex#L7258-L7414) and the slot operations of
[10.15](../../Blueprint/part02.tex#L7640-L7686). Fibre algebra works over a real module
with no chosen norm. Geometric applications use the actual tangent space at
the base point. All slot indices start at zero.

## Representation and tests

* [Basic](../Curvature/Tensor/Basic.lean) groups the upper and lower factors
  as two indexed tensor powers joined by `TensorProduct`. Mathlib supplies
  their product bases and the dual pairing. `components` is a linear
  equivalence with arrays, and `components_eq_evaluate` identifies the array
  entries with evaluation on dual basis elements and vectors. The empty
  tensor powers give the scalar field. A positive-rank tensor on a
  zero-dimensional vector space vanishes.
* A purely covariant field can be evaluated directly as a multilinear
  form by `covariantEquiv`. For a continuous multilinear map first use
  `toMultilinearMap`, then the inverse equivalence. There is no implicit
  conversion of the tensor power to a normed or inner product space.
* [Operations](../Curvature/Tensor/Operations.lean) and
  [Components](../Curvature/Tensor/Components.lean) verify products and
  contraction of any two slots, preserving the order of every remaining
  slot. `splitPower` moves the chosen slot to a separate tensor factor.
  `contract` evaluates the two exposed factors. The linear map exists
  before choosing a chart. The coordinates of the result use the same
  summed index in the two selected positions.
* [ChangeBasis](../Curvature/Tensor/ChangeBasis.lean) and
  [Field](../Curvature/Tensor/Field.lean) verify the Jacobian rule in every
  compatible chart of an identity-model manifold. The map `transition b c`
  sends column coordinates in the basis `b` to coordinates in `c`. It acts
  on upper slots, with the reverse change acting on lower slots. The
  componentwise `RegularOn` test is imposed on the chart target intersected
  with the inverse image of the field domain.
* [Metric](../Curvature/Tensor/Metric.lean), [Bilinear](../Curvature/Tensor/Bilinear.lean)
  and [MetricField](../Curvature/Tensor/MetricField.lean) identify the
  inverse bilinear form with a genuine tensor of type (2,0) and prove smooth
  lowering and raising for arbitrary slot positions. The two operations
  are inverses of one linear equivalence. They do not require positivity.

The metric pairings are in [MetricDefinitions/Pairing](../Curvature/Geometry/MetricDefinitions/Pairing.lean).
On a positive metric the orthonormal component norm is the square root of the
sum of all squared entries. On spacetime use the positive observer metric
to measure the ambient curvature jets, even when the base point lies on a
three-dimensional leaf. See [the chart and cap notes](geometry.md).

## Derivative tests

[Derivative](../Curvature/Tensor/Derivative.lean) assembles the geometric
derivative, the one-form rule and the scalar Hessian. For any basis of the
model, `covariantDerivative b hg F` places the direction first in the group
of lower slots. Insert a vector with `insert 0`. The two-insertion formula
`covariantDerivative_twice` includes the derivative of the inner direction.

The proof of chart independence uses [the derivative of the Jacobian](../Curvature/Tensor/Derivative/Charts.lean)
and the two variances of the tensor action. To differentiate a product in a
fixed direction, [Moving](../Curvature/Tensor/Derivative/Moving.lean) changes
the frame by the inverse of `1 + t Γ` near zero, where Γ is the connection
matrix in that direction at the base point. All fields are evaluated in the
same frame. This gives the product and contraction rules, and the parallelism
of both the metric and its inverse. [Commutation](../Curvature/Tensor/Commutation.lean)
proves the signed commutator on every slot in an arbitrary basis.

[Corollary 135.9](../Curvature/DivCurl/Assembly.lean) tests these choices
together. The current is the contraction of the twice-raised second form
with its derivative. Its divergence is computed with the product rule and
the two negative curvature actions. The proof uses the actual tensors from
the embedded maximal hypersurface, even at an ambient face. The compact
estimate is available without a global finiteness hypothesis. The global
estimate uses the cutoff sequence and the finite initial L² class of the
second form. It passes to the limit in extended norms.

## Derivatives of bundle-valued forms

[Definition 8.7](../Curvature/Sequence/Bundle.lean) treats the output
bundle using mathlib's covariant derivative and one multilinear map
on each tangent fibre. [Regularity](../Curvature/Sequence/Bundle/Basic.lean)
is tested on smooth local fields on all smaller open sets.
[The component criterion](../Curvature/Sequence/Bundle/Components.lean)
proves that this agrees with regularity in every smooth chart and
trivialization.

The [tensoriality calculation](../Curvature/Sequence/Bundle/Tensorial.lean)
cancels the derivative of a multiplying scalar in each old slot. It
allows [a linear lift](../Curvature/Sequence/Bundle/AtPoint.lean)
of a vector to a constant-component field in the preferred chart.
[The derivative](../Curvature/Sequence/Bundle/Derivative.lean)
is independent of the lift. The value outside the open set is zero
by convention. On intersections use `derivative_congr` for the
equality of representatives. Iterating `jets` differentiates the
newest slot on the next step too.

[Pairings and traces](../Curvature/Sequence/Bundle/Norm.lean) sum over
all ordered tuples of an orthonormal basis. The formula is independent
of the basis. Use [the controlled cover](../Curvature/Sequence/ControlledCover.lean)
with the continuous derivative of a C¹ section, and
[the global bounds](../Curvature/Sequence/GlobalSobolev.lean) for the
completed norms. [Weighted contractions](../Curvature/Tensor/WeightedContractions.lean)
encode disjoint pairs and the order of the free slots by one permutation.
The intrinsic interpretation uses [the initial data jets](../Curvature/Introduction/Size.lean).

## Maximal leaves and local chart bounds

[The curvature estimate](../Curvature/DivCurl/CurvatureByData.lean)
uses the same adapted frame throughout. The
[Kronecker calculation](../Curvature/DivCurl/SpatialBounds.lean)
gives squared length twelve for the difference of the two products.
Together with the scalar constraint this yields the pointwise
coefficients 12, 4 and 4 and the final constant 19. The L² estimate
allows infinite norms. [The restricted ambient jets](../Curvature/DivCurl/AmbientJets.lean)
retain every ambient slot. Their zeroth length agrees with the
div–curl convention.

[The two chart estimates](../Curvature/Sequence/ChartSobolev.lean)
use a single constant independent of rank and connection. The
[positive regularization](../Curvature/Sequence/ChartSobolev/Regularized.lean)
keeps the derivative estimate valid at zeros. Its additive error is
measured on the fixed Euclidean disk and tends to zero there.
[The density bounds](../Curvature/Sequence/ChartDensity.lean)
supply the powers of the physical scale separately for each side.
The [final limit](../Curvature/Sequence/ChartSobolev.lean) uses
extended nonnegative values throughout.

## Intrinsic recovery

[Theorem 135.13](../../Blueprint/part20.tex#L3059-L3248) is proved as
[`MaximalVacuum.intrinsic_bounds`](../Curvature/DivCurl/Recovery.lean).
[The zeroth-order bound](../Curvature/DivCurl/Recovery/Gauss.lean)
uses the spatial projection of the observer array. Its norm is
bounded by the ambient length, and the two products of the second
form each cost its squared pointwise length. Integration uses
the completed measure.

[The scalar cutoff estimate](../Curvature/DivCurl/Recovery/Absorption.lean)
uses X for the sum of the weighted derivative norms. For X at least
one, square the quadratic inequality, use the fourth-power estimate
and cancel X³. This gives a polynomial bound even when the data vanish.
The argument only needs eventual bounds, so there is no reindexing
when discarding the initial part of a cutoff sequence. The proof
passes directly to lower limits of extended norms. The two geometric applications
below supply the required sixth-norm and quadratic estimates.

[Spatial restrictions](../Curvature/DivCurl/Recovery/Slots.lean)
enumerate the spatial positions in increasing order. The empty
tuple contributes one scalar entry. The [insertion formula](../Curvature/DivCurl/Recovery/Insertion/Derivative.lean)
uses a straightened extension in which the normal and the spatial
inclusion are constant on the slice. The two negative correction
terms come from the normal part of the tangential derivative and
the tangential derivative of the normal. The construction is valid
when the image touches a face. In [the iterated formula](../Curvature/DivCurl/Recovery/Restrict/Equation.lean)
the zero labels identify the normal positions. Keep the two indices
of the inverse metric distinct until every derivative has been taken.

[The tensor Sobolev estimates](../Curvature/DivCurl/Recovery/Sobolev.lean)
use the trivial real line on the controlled cover. The regularized
length of a tensor of length f is √(f² + t²) − t for t positive.
This is smooth, lies between zero and f and costs at most the length
of the covariant derivative in the differential estimate. The
subtraction keeps the bound integrable whenever the input length
is integrable, even at infinite volume. The [finite cutoff argument](../Curvature/DivCurl/Recovery/TensorCutoff.lean)
allows different ranks. [The ambient application](../Curvature/DivCurl/Recovery/AmbientCutoff.lean)
uses second norms of successive jets and the fourth norm of k.

[Ordered differentiation](../Curvature/DivCurl/Recovery/Commute/Ordered.lean)
uses a moving basis parallel to first order at the base point.
Equality at order zero for all bases implies equality for all ordered
derivatives. This gives the [adjacent exchange](../Curvature/DivCurl/Recovery/Commute/Exchange.lean)
on all original and derivative slots. The [recovery current](../Curvature/DivCurl/Recovery/Current.lean)
takes any distinguished covariant slot. Its divergence is the full
squared derivative length minus half the squared alternating length,
minus the squared trace length, plus the paired commutator. For
the (n+1)-st derivative of k choose slot n+1 in zero-based indexing.
The other derivative slots remain in order. Compact testing and
absorption require a bound on the field, curvature and both sources
in L². The next derivative is only known integrable after cutoff
until the limit is taken.

[The quantitative induction](../Curvature/DivCurl/Recovery.lean)
keeps the two indices of uJet separate. They count ambient derivatives
before restriction and intrinsic derivatives afterwards. At stage n,
[the recurrence](../Curvature/DivCurl/Recovery/Restrict/Bounds.lean)
bounds the L² sizes up to total order n+1 and the L⁴ sizes through n.
For a product in the first estimate use two fourth norms. In the
second estimate every derivative falling on k has order below n,
so its pointwise bound is available. The [curvature estimates](../Curvature/DivCurl/Recovery/CurvatureEstimates.lean)
at n = 0 pair the zeroth restricted jet with k and use the sixth
norm for the cubic term. The first pointwise bound on k follows
only after this step. The final Ricci trace uses the differentiated
Gauss equation, including at the first positive order.

[The complete leaf](../Curvature/DivCurl/LeafRecovery.lean) uses the
finite second norm of k for the initial div–curl bound. The radius
of its cover depends only on the two low tests. The explicit bound
at order zero is 11K. [Pointwise application in time](../Curvature/Introduction/Development/LeafEstimates.lean)
uses the same function of the bounds at every included time. The
time set may be arbitrary, in particular a singleton.

## Derivative slots through a boundary

[Local representatives](../Curvature/Cartan/CurvatureSign/Local.lean)
are smooth extensions in a compatible chart at a point. Comparing any
two through the centred chart permits repeated derivatives on an open
subset, including full transverse derivatives at a face. On a field
smooth everywhere, `Cap.localDerivative_global` identifies this operation
with `Cap.derivative`. [The Hessian calculation](../Curvature/Cartan/CurvatureSign/Hessian.lean)
accounts for the inserted inner direction before antisymmetrization.
The manifold bracket is computed within the model range.

In [the Cartan convention](../Curvature/Cartan/CurvatureSign/Raising.lean),
raising slot three of the curvature gives the endomorphism. Raising
slot four gives its negative. [The Ricci identity](../Curvature/Cartan/Ricci.lean)
acts on every lower slot with the latter sign and includes the empty
sum on scalars. [Complex observer norms](../Curvature/Cartan/Conventions/Observer.lean)
split into the two real ordered square sums, each independent of the
adapted frame. The [two-form symmetry space](../Curvature/Cartan/Conventions/Slots.lean)
imposes the two skew relations first. Pair exchange, the cyclic sum
and zero trace are additional properties.

The [screen calculus](../Curvature/Geometry/Optical.lean) extends a
screen tensor by projecting each input. Differentiating a different
extension can change the derivative restricted to the screen.
[The correction](../Curvature/Geometry/Optical/Derivative.lean)
has one term for each slot, with the complementary projection of the
differentiated vector in that slot.

## Connection identities and terminal arrays

The [Cartan formula](../Curvature/Connection/Cartan.lean) computes
the derivative of each moving-frame coefficient including the
bracket term. The [contracted identity](../Curvature/Connection/Identities.lean)
identifies the momentum residual with the negative mixed Ricci
component before imposing vacuum. The temporal and spatial frame
indices have the same signature conventions in this calculation
and in the [Cartan wave decomposition](../Curvature/Cartan/Decomposition.lean).

[Terminal arrays](../Curvature/Terminal/Setting.lean) use scalar
multi-index norms summed over components. The metric difference
and second form have nine entries each. The four-index curvature
array uses coordinate spatial vectors and the future normal, and
its observer jet size still measures all ambient slots.
[Terminal bounds](../Curvature/Terminal/Bounds.lean) keep one
majorant sequence and one family of coefficients on the signed
assignment. The positive member supplies the intrinsic sharp data,
while the reversed terminal member supplies the coefficients and
phases. Every producing cap must satisfy the same inequalities.

## Initial jets and spatial products

[The slot formulas](../Curvature/Terminal/Slots.lean) allow an
arbitrary smooth unit timelike normal along the embedding. The
[order-zero calculation](../Curvature/Terminal/Slots/OrderZero.lean)
only needs the Ricci equation at the point. In positive orders use
vacuum on the manifold and the one-sided derivatives through its
boundary. Each spatial derivative differentiates the contraction
list and corrects each old argument for the change of frame. An
exchange of two ambient derivatives adds products of lower orders.
When all derivatives are normal, use the differentiated Bianchi or
divergence identity before moving a spatial derivative to the front.

[The initial hierarchy](../Curvature/Sequence/InitialHierarchy.lean)
uses a paired current on the complete spatial slice. The adjacent
bound for smooth covariant fields also applies to an arbitrary
two-tensor. Logarithmic interpolation is used after accounting for
zeros. [Products](../Curvature/Terminal/InitialProducts.lean) choose
one Ricci jet, one derivative of the second form or two copies of
the undifferentiated second form as the square-integrable factor.
For the remaining factors the scalar length regularization gives
the supremum bound. A metric entry in an orthonormal frame has
absolute value at most one and spends no derivative order.

[The contraction estimate](../Curvature/Terminal/InitialJets/Contractions.lean)
uses a basis chosen at one point. The majorant depends only on
continuous tensor lengths and the coefficients of the universal
expressions. Its integral uses the completed spatial volume. The
[ambient jet bound](../Curvature/Terminal/InitialJets.lean) includes
normal positions among both the curvature and derivative indices.
Its constant is fixed by the order, low bound and volume test.
