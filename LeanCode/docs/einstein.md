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
