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

## Closed and maximal domains

[The shifted models](../Curvature/Optical/Massive/Graph/Model.lean)
give inverse estimates in each chart space. Compact approximation
places their order-one outputs in the graph closure. Both shifts of
the closure are onto, which identifies the adjoint. For an arbitrary
weak solution the [compact area pairing](../Curvature/Optical/Massive/Graph/Pairing.lean)
uses the density times the conjugate components of the test. This
functional is continuous on chart distributions. The formal adjoint
identity therefore extends by density in the input L² norm. This is
the step that puts every weak L² pair into the adjoint graph.
[Uniqueness](../Curvature/Optical/Massive/Graph/Uniqueness.lean) also
applies at negative order by subtracting the Fourier solution.

## Curvature and the differentiated inverse

[The Hessian identity](../Curvature/Optical/Massive/Hessian.lean)
holds for locally integrable inputs by density and the continuity
of the differential expressions on vector distributions. For the
[scalar product](../Curvature/Optical/Massive/Slice/Scalar.lean),
transpose multiplication on the positive half space. To identify
the result on a test, transpose multiplication by the test first.
The resulting compactly supported curvature is square integrable.
This proves agreement with the ordinary product, even when the
unlocalized curvature is only controlled in negative order.

[Localization](../Curvature/Optical/Massive/Slice/Localized.lean)
first gives membership for the localized covariant derivative.
The [Morrey estimates](../Curvature/Optical/Massive/Slice/Morrey.lean)
then give a finite local supremum. The second application of
the inverse uses the uniform curvature bound. Only after absorption
does the [global estimate](../Curvature/Optical/Massive/Slice/Uniform.lean)
take a countable cover. In particular there is no division by the
size of the input. [The bulk estimate](../Curvature/Optical/Massive/Besov.lean)
uses opposite half orders on the two sides of the frequency diagonal.

## Energy on faces

In a massive family the fourth norm of the connection is bounded at
each time. The planar geometry used for some earlier estimates asks
for a bound on the fourth norm of its time supremum. For this reason
the [smooth spatial tests](../Curvature/Optical/Massive/FaceTraces/Inputs/Smooth.lean)
are proved using just the Hodge metric and frame. The component
energy record keeps a continuous trace on the closed interval
separate from its almost everywhere defined order-one representative.
