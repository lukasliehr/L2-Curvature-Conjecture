# Ordered graphs and intrinsic recovery

The [collar](einstein.md#fixed-wave-collar) and
[shifted scalar inverse](weighted.md#one-atlas-for-the-scalar-inverse)
share the enlarged atlas. The weak equation is in the sum norm on
the time coordinate and the correction. The first coordinate of
the solution in a chart is always the value of the global continuous
representative plus the clock parameter.

## Coefficients and the weaker rectangle

[Ambient estimates](../Curvature/Graph/Ambient.lean) allow any
continuous path with the specified displacement. They control the
time maximum before integration in the spatial label. The actual
[wave arrays](../Curvature/Graph/Strip.lean) have continuous maxima
on the closed strip. [Envelopes](../Curvature/Graph/Envelopes.lean)
include the square of the first jet. Its weighted second norm
uses the sixth norm against the third norm. This distinction
matters on the noncompact chart.

[SpatialFlow](../Curvature/Graph/SpatialFlow.lean) differentiates
the spatial flow twice and then normalizes by the inverse first
derivative. The terms linear in the second spatial derivative cancel.
The remaining time derivative has a second jet or two first jets.
[CoefficientFormula](../Curvature/Graph/CoefficientFormula.lean)
retains the untraced second form as well as the two coefficients
of the scalar equation. The normal is future for the same product
time at every point.

[JetBound](../Curvature/Graph/JetBound) controls each fixed finite
order on a family of samples. Composition uses positive derivatives
of the inner path. Its position on the end can be unbounded.
[Mixed partials](../Curvature/Graph/Coefficients/Mixed.lean) move
one time letter to the inside. With D equal to H plus the first
jet, D squared costs at most a constant times H. Every derivative
of the time derivative of the lower coefficient is therefore
controlled by H at the required order. A pure slope derivative
can still cost a single first jet. The cap comparison lemmas compare
two sequences agreeing up to the stated order, including when a
family of samples is empty.

[Substitution](../Curvature/Graph/SmoothMap/Differentiation.lean)
acts on a fixed linear factor. The three factors are the weak
Hessian, the height variation and the slope variation. For the
last, combine the weighted sixth and ordinary third norms for
the weighted second norm. Use the fourth and supremum norms for
the fourth norm. The pointwise Taylor estimates hold on the whole
segment with a common majorant. The operator remainder is quadratic
in the increment. Differentiating the row promotes the next
coefficient to the appropriate operator space. This proves all
finite orders on the same rectangle.

[Overlap](../Curvature/Graph/SmoothMap/Overlap.lean) transports
the Hessian with its inhomogeneous first-derivative correction.
A quadratic polynomial realizes the symmetric jet at a point.
The immersion formula then identifies the two scalar values.
Assemble that scalar first, then differentiate the bounded linear
selection. The [initial derivative](../Curvature/Graph/SmoothMap/Field.lean)
uses the initial Jacobi identity in every working chart.

## Joint regularity and common choices

[Heights](../Curvature/Graph/Heights.lean) uses local translations
that are the identity off a compact subset of a coordinate ball.
The transformed equation is the original operator plus an extended
local residual. The weak chain rule and symmetry of the Hessian
identify the pulled solution. Joint convergence in the actual
correction norm places this solution inside the implicit uniqueness
neighbourhood. Evaluating at the centre gives joint smoothness in
the original variables. This argument requires only continuity of
the given branch and invertibility of its vertical derivative.

[Parameters](../Curvature/Graph/Ordered/Uniform.lean) selects the
atlas and shift from the low caps before any individual member.
For n greater than 4 divided by the shift, equality of caps from
3 through n+3 preserves the remaining constants with that choice
fixed. The [solution](../Curvature/Graph/Ordered/Solution.lean)
uses the same inverse for its contraction and the strictly positive
initial margin. The scoped instances in `Ordered.Banach` reuse the
submodule instances of the mixed spaces. Opening that scope can
save expensive typeclass searches when using the branch.

[Ordered](../Curvature/Graph/Ordered.lean) gives one weight,
a unique small branch, the derivative and ordering bounds, the
joint representative and the clock on its image. The classical
trace vanishes pointwise by continuity on each working chart.
There is no choice of new branches between these assertions.

## From the graph to the closed slab

[Geometry](../Curvature/Graph/Intrinsic/Geometry.lean) uses
comparison of lengths and the extended distance for completeness.
The compactly supported smooth cutoffs follow from completeness
with differential bound 3/(m+1) at index m. The
volume lower bound uses the uniform ball in an extended label
domain, with the density of the induced metric. The
[coordinate estimates](../Curvature/Graph/Intrinsic/Bounds.lean)
retain every ambient derivative slot. The norm of the second
form needs the weak Hessian estimate only at order two.

[Graph products](../Curvature/Restart/GraphProduct.lean) use the
same underlying spatial coordinates for the parameterized graph
and the original collar. [The causal estimates](../Curvature/Restart/GraphBounds.lean)
derive the lapse from the clock square. On the nonzero causal cone
the spatial tilt is at most half the absolute time component.
The two future tests agree, including for null vectors.
[Normalization](../Curvature/Restart/Selected.lean) uses the
original end and the variable graph height in the wave metric.
The exceptional compact set is transported to the entire fibre.

[The Cauchy criterion](../Curvature/WaveAtlas/GluedCauchy.lean)
uses the time parameter on the whole clock image, preserving the
one-sided limit tests. The length bound adds across a subdivision.
The projection in the complete spatial metric is Lipschitz, so
its two endpoint filters have limits. The closed product embedding
gives limits in spacetime, forcing both ends of an inextendible
curve to be attained. The boundary test determines their clock
values. Reversal gives the past-directed conclusion.

[The closed slab](../Curvature/Restart/GraphSlab.lean) uses
the clock preimage in the open graph product with the time-cut
atlas. Its embedding is the original graph map after forgetting
the cut proof. The differential is invertible as a map of full
tangent spaces even at the boundary. The pullback equality,
normal, lapse and vacuum equations hold there as well.

[Intrinsic recovery](../Curvature/Graph/Intrinsic/Recovery.lean)
uses the second-form estimate to prove finiteness. The actual
size bound uses the observer norms and the volume lower bound.
Consequently the finite cap comparison for the size does not
require a further quantitative bound for the correction. The
higher-order argument uses the order max(1,q) and keeps the
same solution for all q.

## Common development on the fixed atlas

[The assembly](../Curvature/Restart/Assemble.lean) fixes the wave plan
and the graph parameters before it receives a family. The time a is
half the width of the ordered solution. The closed development ends
at a/2. For each q the [finite dependence argument](../Curvature/Restart/Assemble/Time.lean)
exhibits an initial segment of the cap sequence determining both
a and the order-q bound. The parameters themselves use only the
second and third entries of that sequence.

For each family member the full level is identified with the
original label manifold. Pulling back its metric and second form
transfers the intrinsic estimates to the same normal product at
every time. [The exterior argument](normal.md#weighted-continuity-and-the-terminal-face)
then supplies admissibility and a single end atlas through the
closed cap. This last step may use individual qualitative bounds.
The family time and all quantitative size estimates are already fixed.
