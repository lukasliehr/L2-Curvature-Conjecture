# Estimates in normal coordinates

Use the [family](../Curvature/ClassicalLapse/Family.lean) for
one fixed atlas with a distinguished end chart. A time chart
has scalar entries in real coordinates and derivatives within
the actual interval, including one-sided derivatives at its
endpoints. The atlas norm sums over charts and multi-indices
while using the Euclidean norm for the full array at a point.
[Spaces](../Curvature/ClassicalLapse/Family/Spaces.lean) realizes
the weak derivatives by a closed graph in a finite sum of L²
spaces. The [measure identity](../Curvature/ClassicalLapse/Measure.lean)
applies to the Borel measure and its completion. It uses zero
trace throughout the interval.

## Covariant derivatives

[Commuted](../Curvature/Hilbert/Commuted.lean) works in the
newest-slot-first convention. At order m and index i less than m,
the contraction takes the curvature tensor of rank 4+i and the
derivative of rank m−i. Lists of operations record the actual
permutations, contractions and repetitions. The finite cost at
each index bounds the operator for arbitrary input tensors.
At order zero both the sum and the cost are zero.

[Covariant products](../Curvature/Hilbert/CovariantProducts.lean)
keep the ordered subsequences selected by each subset of the
differentiation slots. The tensor factors determine the pairing
permutations before any derivative is taken. Each resulting
cross-contraction has norm at most one. Counting the subsets of
fixed cardinality produces the binomial coefficient for the norm
estimate, also for the full pairing and products of scalars.

For [Ricci control](../Curvature/Hilbert/RicciTrace.lean), fix
the derivative slots and take the first-third trace of the
remaining curvature array. In dimension three the complementary
pair matrix is half the trace times the identity minus the
transpose of that Ricci array. The squared sum over all four
indices is four times the Ricci squared sum minus the squared
trace. The stronger constant two implies the stated constant nine.
The [intrinsic estimates](../Curvature/Hilbert/NFIntrinsic.lean)
retain nine for the downstream bounds.

## Rough energy and lapse

The [cutoffs](../Curvature/Hilbert/EndCutoffs.lean) use only the
controlled ends. The construction also covers an empty end list.
[Rough energy](../Curvature/Hilbert/RoughEnergy.lean) tests
the current of a tensor and its derivative by the squared
cutoff. Compact support gives the integration by parts before
global derivative integrability is known. The limit uses Fatou.
The [tensor estimates](../Curvature/Hilbert/NFTensorBounds.lean)
transport the reference Sobolev inequality and apply it to
regularized lengths. The pointwise estimate uses the optimized
level inequality with both zero cases retained.

[The lapse bounds](../Curvature/Hilbert/NFLapse.lean) use one
positive order at a time. The potential derivatives use the
full pairing of the second form with itself. In the commutator
all lapse factors have positive order and the highest lapse jet
on the right is already under control. The zeroth lapse factor
in the source uses its pointwise bound. The proof does not
require square integrability of the lapse itself on the end.

## Spatial and exterior estimates

[Transfer](../Curvature/Hilbert/NFAtlas/Transfer.lean) bounds
the chart components of the intrinsic jets both pointwise and in
L² on the original smaller domains. The [pointwise induction](../Curvature/Hilbert/NFAtlas/Induction.lean)
uses the evolution of the metric in those same labels. In a
coordinate derivative of a tensor, the sum of the orders of the
positive metric derivatives plus the order of the remaining
covariant derivative is fixed. This permits induction in the
spatial order before taking the L² estimate.

[WeightedExterior](../Curvature/Restart/WeightedExterior.lean)
uses a compact multiplier on the exterior. The constant is
independent of its support radius. It controls the weighted
lapse Hessian by the two differentiated data arrays and a
constant. [WeightedTransport](../Curvature/Restart/WeightedTransport.lean)
preserves every index in the differentiated metric, second form,
gauge and divergence equations. At time zero use the right
derivative. The evolution assumptions are on the half-open
interval. The terminal slice has separate regularity assumptions.

For [the energy comparison](../Curvature/Restart/WeightedData/Comparison.lean),
apply the two-sided bounds to Kronecker products of the inverse
matrix, leaving the differentiation label fixed. This gives
the factors with exponents two and three on their respective
arrays. The [cutoff multipliers](../Curvature/Restart/WeightedData/Continuity/Multiplier.lean)
retain a uniform derivative bound as the outer radius grows.
The [tail argument](../Curvature/Restart/WeightedData/Continuity/Strong.lean)
separates strong convergence on compact shells from uniform
smallness of the remaining exterior integral.

## Weighted continuity and the terminal face

[The flux identity](../Curvature/Restart/WeightedData/Flux.lean)
combines the two leading wave terms in one divergence. Moving
the other derivative onto the second form permits the use of
the differentiated momentum constraint. Both divergences integrate
to zero before the cutoff is removed. The [energy estimate](../Curvature/Restart/WeightedData/Estimate.lean)
bounds the derivative by a constant times one plus the energy,
independently of both radii. Apply the mean value estimate to the
logarithm of one plus the energy on each compact prefix. This
gives a common bound and a common modulus for the truncated
energies. [Weighted continuity](../Curvature/Restart/WeightedData/Continuity.lean)
follows for the original Hilbert classes. In the closed case
smooth convergence on fixed shells identifies the terminal fields.

[Initial charts](../Curvature/ClassicalLapse/InitialCharts.lean)
are fixed before the choice of development. The
[kinetic estimate](../Curvature/ClassicalLapse/KineticBound.lean)
uses the momentum equation with compact support before passing
to the limit. The [uniform chart bounds](../Curvature/Restart/NormalBounds.lean)
use the original normal labels on every compact prefix of
the half-open interval. No uniform estimate at the possible
terminal face is assumed. The continuous path there gives
admissibility and one weighted end atlas on the closed interval.
