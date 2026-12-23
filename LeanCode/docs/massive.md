# The massive operators

[Part 11](../../Blueprint/part11.tex#L4103) uses components in a moving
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

The [weighted energy space](../Curvature/Optical/Massive/EnergySpace.lean)
uses just the slice hypotheses. The test transformation identifies
the weak gradient with the coordinate derivatives plus the connection
on each old slot. The norm on the constrained L² classes uses the
three unweighted bulk norms and the restricted initial area graph.
This construction accepts finite real sums, including doubled
indices for complex lists.

## The corrected time derivative

Use [the face theorem](../Curvature/Optical/Massive/FaceTraces.lean)
with the constant map [Λ](../Curvature/Optical/Massive/Correction/Lambda.lean).
The ordinary component product rule estimates the two tensor products
using the fourth norm of the spatial derivatives of the solution.
For time increments, apply the scalar interval formula to fixed
values and spatial derivatives of the input. Integrating the squares
gives the [fixed-input estimate](../Curvature/Optical/Massive/Correction/Increment.lean).
The same increment argument gives weak derivatives for the solution
and the corrected gradient. Their primitives are strongly differentiable
almost everywhere. Subtract the term containing the difference
quotient of the solution and identify the remaining derivative on
each compact set. This yields the [mixed error](../Curvature/Optical/Massive/Correction/Mixed.lean).

[The final identity](../Curvature/Optical/Massive/Correction.lean)
uses the same energy records for the two derivatives. The ordinary
bulk operator and the corrected inverse may use different comparison
constants. [Agreement on the fixed domain](../Curvature/Optical/Massive/Correction/Resolution.lean)
permits these two choices. Only the mixed error needs an input
Fourier sum bound.

## Degenerate prefixes and the incoming list

At zero duration the cap heat norms are literal spatial norms and
the ray norms vanish. On a positive interval at size zero, promote
the allowed energy bound to one for frame selection. This retains
the branch, direction, level and initial frame. Vanishing of the
expansion holds on every level, so slice surjectivity makes the
ambient expansion identically zero. Its derivative within the
closed cylinder vanishes, including in the incoming direction used
to define the mass.

For the incoming list, the [path argument](../Curvature/Optical/Bootstrap/GraphSource/Paths.lean)
uses dominated convergence on a fixed L² vector and the uniform
multiplier bound on the varying difference. The [trace proof](../Curvature/Optical/Bootstrap/GraphSource/Trace.lean)
inserts both incoming covector components in the first complex
block. The [bulk calculation](../Curvature/Optical/Bootstrap/GraphSource/Bulk.lean)
removes the lapse and area weights before reading the frame lengths.

For the torsion source Q use the expansion of the weighted Codazzi
identity and the signed beta equation on every cut. This keeps both
caps in the formula. Its quadratic term is a sum of products of
two continuous L⁴ paths. The Bianchi error uses a different product,
L⁴ times L² into L^(4/3). The [product estimate](../Curvature/Optical/Bootstrap/GraphSource/Product.lean)
puts the lapse on the L² input first. The resulting bound is quadratic
in the data size and requires only the integrated curvature flux.
In [the explicit remainder](../Curvature/Optical/Bootstrap/GraphSource/Geometry.lean)
the incoming torsion is minus the barred kappa and the star acts by
sending (x,y) to (y,−x).

[The first-block expression](../Curvature/Optical/Bootstrap/GraphSource/Expression.lean)
has zero scalar pair on the datum. In the covector pair, the
two derivatives hitting the lapse cancel the two extra terms
in the remainder. [The cap proof](../Curvature/Optical/Bootstrap/GraphSource/Caps.lean)
uses equality of continuous derivatives on the open strip and density
in the closed strip. [The interior proof](../Curvature/Optical/Bootstrap/GraphSource.lean)
uses the restriction of the original orientation and the chart
derivative on all four curvature slots. For the scalar differentials,
compose the spatial chart with the fixed-time leaf embedding. A
parallel column supplies the connection correction in the time
derivative. The derivative then agrees with the signed Bianchi
equation and extends by continuity to the two caps.

## Scalar potentials and moving tests

[The scalar pair](../Curvature/Optical/Bootstrap/GraphPair.lean)
uses the inverse at order zero on the incoming list and at negative
half order on the velocity correction. Agreement of the two inverses
keeps one continuous path for both the flux and all-time bounds.
[The variation](../Curvature/Optical/Bootstrap/GraphPair/Variation.lean)
uses the uniform fourth norm of K and the integrated second norm of Q.
Only continuity of the operator on a fixed face needs a qualitative
bound on Q at every time.

For a fixed base time t the residual at s is λ(s) minus the shift
at s applied to the potential at t. Its pairing with an order-one
test has a derivative with two terms. The first is the transposed
positive shift applied to the velocity. The second comes from the
area density derivative and tends to zero because the residual does.
[The increment estimate](../Curvature/Optical/Bootstrap/GraphPair/Increment.lean)
subtracts the linear function of time given by the endpoint pairing.
The mean value inequality first applies to compact smooth inputs
and tests. The estimate then passes by density to the actual input
and all tests, keeping both values of the pairing. Testing with the
opposite inverse gives the strong derivative right up to each cap.
[Joint representatives](../Curvature/Optical/Bootstrap/GraphPair/Borel.lean)
realize the real paths at each time and give the weak equation in
the form used by the acceleration potential.

## Continuous heat blocks

[The moving form](../Curvature/Optical/Bootstrap/Blocks/Continuity/Form.lean)
has a fixed order-one domain. Its residual controls the distance to
the resolvent solution, giving strong continuity. Polynomial
approximation passes this to each heat block. Multiplication by the
square root of the density realizes the area norm in a fixed space.
[The series proof](../Curvature/Optical/Bootstrap/Blocks/Continuity/Series.lean)
uses the summable uniform majorant to obtain continuity in ℓ¹ of L².

## The two real summands

[The resolvent](../Curvature/Optical/Bootstrap/Resolvent.lean) first
works on the real Euclidean component energies. The [norm comparisons](../Curvature/Optical/Bootstrap/Resolvent/Comparison.lean)
identify these with the area graph energies of full lists, scalar
pairs and constrained lists. On the trace-free subspace the tensor
entries keep their original square sum. The output inclusion in the
second complex block contains the factor √2. The projection preserves
the first derivative slot.

On a fixed face the [real operator](../Curvature/Optical/Bootstrap/Resolvent/Bulk/Operator.lean)
is chosen before the fields. Use the same restriction isometry on the
input and output of the bulk inverse. The product identity gives a
square-integrable shifted expression, so the [slice recovery](../Curvature/Optical/Bootstrap/Resolvent/Recovery.lean)
does not need a separate gradient assumption. The corrected inverse
acts on the derivative of the potential. Its error and the response
to the known input have a mixed bound independent of the last datum.

## Every ray

[The weak ray argument](../Curvature/Optical/Bootstrap/WeakRay.lean)
uses a compact bump translated to a chosen label. The terminal
integral is the lapse times the squared length of the localized
field, integrated over time. Differentiating gives a test column
with the square of the bump. The remaining two terms involve the
lapse differential and one derivative of the bump. This avoids
multiplying the weak equation by a cutoff. Multiplication by the
bump or its first derivative has a uniform energy bound, including
the half-order cap. After the fixed-plane estimate the mixed ray
norm is finite for the localized field, so cancellation in the
positive case is legitimate. Continuity of the ray norms gives the
bound at the chosen label.

## The joint estimate

The [two transport equations](../Curvature/Optical/Bootstrap/Joint/Substitution.lean)
use the weak derivatives of the same primitives as the real gradient
decompositions. Keep the coefficients of the trace gradient and mass
separate from the known sources. The linear map on the two bulk
classes has a bound for all inputs in the product L² norm. Its mixed
bound is needed only for finite Fourier sums. At the chosen threshold
the two bounds are at most one half, accounting for the difference
between the product maximum norm and the sum of the two Fourier sizes.

[Iteration](../Curvature/Optical/Bootstrap/Joint/Iteration.lean)
starts at zero and converges to the given solution in bulk. Lower
semicontinuity of the mixed sum follows from continuity of each
Fourier block on the product classes. Apply the integral equation
once more to obtain the stronger bounds with time suprema.
[The path comparison](../Curvature/Optical/Bootstrap/Joint/Fixed.lean)
uses one set of good rays for all upper times.

For [the final comparison](../Curvature/Optical/Bootstrap/Sharp/Comparison.lean),
invert the parallel frame within the closed strip and extend the
resulting coordinates by zero. The weak product rule with each
smooth inverse-frame coefficient recovers the planar derivatives
directly from the component equations. The initial value comes from
the continuous time trace. The area blocks in [the window sums](../Curvature/Optical/Bootstrap/Sharp/Windows.lean)
are those of the original face, also on the diagonal.

## The split of the shear and its incoming trace

[The split](../Curvature/Optical/MassiveShear/Split.lean) applies the inverse of the shifted second block to the
source on every cut. The two summands are real tensors whose components form the unique solution in
the domain of the closed block. The inverse is bounded from area `L²` to `H¹`, uniformly over the cuts. [The incoming trace](../Curvature/Optical/MassiveShear/Incoming.lean) is bounded on every section by
the energy of the components. The constant depends on the comparison constant alone, and
the smallness needed for the area density is part of the face bounds.

## Coefficients in the optical chart

[The coefficients](../Curvature/Optical/MassiveShear/Coefficients/Statement.lean) of the block in the chart
`(u,d_ωu)` are formed before the pullback, where each spatial derivative gains one power of the
radius. A symbol of order s keeps its order under all mixed derivatives in the labels. The
rectangle of angles is the compact set of a patch, and a patch exists around every angle. The bounds are uniform in time, but there
is no bound on time derivatives.

[The localized fields](../Curvature/Optical/MassiveShear/LocalizedFields.lean) are the split fields of the full family on the
slab of the buffer. The buffer has the same phase and size, so its estimates apply without a transfer.

## The split on every cut

The representative of [the differentiated split](../Curvature/Optical/MassiveShear/Differentiation/Statement.lean) is smooth, and all later
estimates use it on every cut, not for almost every time. [The endpoint bound](../Curvature/Optical/MassiveShear/Endpoint.lean) gives
the supremum of U. [The normal derivative](../Curvature/Optical/MassiveShear/Transverse.lean) is tested with the resolvent, and the
supremum of U replaces the plane product estimate in the curvature term. The real field Z = iV
carries the component V. [The angular equations](../Curvature/Optical/MassiveShear/Residual/Statement.lean) are real tensor identities.

[The localized shear estimates](../Curvature/Optical/MassiveShear/Prefix/Massive.lean) have one constant, chosen before the slab, the sizes and the
prefix. [The angular assembly](../Curvature/Optical/Buffer/Assembly/Main.lean) forms the records of the increasing phases u₋(t,x,ω) and −u₊(t,x,−ω)
with the same constants.
