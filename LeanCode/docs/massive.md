# The massive operators

[Part 11](../../part11.tex#L4103) uses components in a moving
orthonormal frame. The [slice](../Curvature/Optical/Massive/Setting.lean)
carries the geometric bounds. A small slice also supplies the density
comparison with Lebesgue measure. Use the [positive frame and block
definitions](../Curvature/Optical/Massive/Blocks.lean) for identities that
hold without smallness. Area inner products use Lean's convention of
linearity in the second argument.

[Lists](../Curvature/Optical/Massive/Lists.lean) use orthogonal projections
preserved by the connection. Closing the restricted graph and identifying
the adjoint on that subspace let the full heat estimates pass to the
constrained lists. The [Sobolev comparison](../Curvature/Optical/Massive/Sobolev.lean)
keeps the inverse frame map on the same subspace at both endpoints
and at intermediate orders. The [array estimate](../Curvature/Optical/Massive/Arrays.lean)
sums the individual bounds on the Fourier blocks after taking the time
norm. The resulting constant at positive order s is
`14^s / (1 - 2^(-s))`, independent of the duration and list length.

The [rows](../Curvature/Optical/Massive/Rows.lean) satisfy the Clifford
relations for each block and with the additional covector. For a flat
shift these give an inverse matrix at every frequency. In
[Flat](../Curvature/Optical/Massive/Flat.lean) the resulting map is a
surjective isometry from Fourier order a+1 to order a at every real a.
Its action on tests fixes the signs of both shifts. In the perturbed
case the two orders a = 0 and a = −1/2 share one smallness condition.
[Neumann inversion](../Curvature/Optical/Massive/Graph/Neumann.lean)
bounds the inverse by two when the perturbation has norm at most one
half. The [area pivot](../Curvature/Optical/Massive/Graph/Pivot.lean)
keeps the same representatives for local testing.
[The abstract argument](../Curvature/Optical/Massive/Graph/Abstract.lean)
requires surjectivity of both shifts of the closure. The separate
identification of the adjoint with the weak equation is essential for
the assertion about all distributional solutions.
