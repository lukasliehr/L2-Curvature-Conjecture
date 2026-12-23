# The two-point kernel and the parametrix

These notes describe [Dispersive/TwoPoint](../Curvature/Dispersive/TwoPoint/Basic.lean)
and [Strichartz/Parametrix](../Curvature/Strichartz/Parametrix/Setting.lean).

## Alignment and sublevels

[`Aligned h K δ`](../Curvature/Dispersive/TwoPoint/Basic.lean) says that at every
point with time in `K` one linear isometry of ℝ³ onto the tangent space
of the slice approximates all normals and their angular differentials
up to `δ`. The isometry may depend on the point in any way, so nothing
has to be proved about its regularity. `TwoPoint h` contains two times
with flow charts between them and a point of the earlier slice.

The phase difference enters the sublevel estimate only through
[`Sublevel.Bound`](../Curvature/Dispersive/TwoPoint/Sublevel.lean), a condition on a
function of the sphere and its gradient. The area bound
`min (4π) (15π r / ℓ)` is proved for all such functions, without a slab.

## Phases of either sign

`Phase I g t σ u` contains smoothness in the point and the angle, the
null equation, the positive slope and the sign. The unit normal is
`N = b∇u`, the generator is `T + σN`. Statements about levels use the
function `-σu`, for which the results of Part 5 apply. The pieces of
the data are `Annular` functions, that is L² functions with support in
an annulus. All moments of such a function are integrable, so the
integrals over the frequency may be differentiated any number of times.

## Operators and derivatives

[`phaseIntegral`](../Curvature/Strichartz/Parametrix/Operators.lean) takes an
amplitude that depends on the point and the angle. A derivative in a
direction of the slab acts on the phase and the amplitude, and
[`Derivatives`](../Curvature/Strichartz/Parametrix/Derivatives.lean) records the
result in the frame of the slab. The amplitudes are the arrays
`q_α = e_α u` and `H_ik = e_i(e_k u)` of
[`Joint`](../Curvature/Strichartz/Parametrix/Joint.lean).

[The hypotheses](../Curvature/Strichartz/Parametrix/Hypotheses.lean) (I1)–(E2)
are separate predicates with their constants. A lemma lists the ones
that it uses. Constants are nonnegative real numbers and suprema over
time are stated for every time.

[The composition kernel](../Curvature/Strichartz/Parametrix/Kernel.lean) treats
a function on a leaf as a function on the slab together with the image
of the leaf measure. The adjoint, the composition formula and the
dispersive bound hold for every σ-finite measure on the slab.

## The Hessian of the phase

[`leafHessian`](../Curvature/Strichartz/Parametrix/Hessian.lean) extends the frame
entries of the Hessian on the leaves to spatial vectors of the slab.
`leafHessian_level` identifies it with the Hessian of the induced
metric. The second form `θ`, the null form `χ` and the screen forms use
the connection of the slab, so the statements hold at the caps without
an extension. The equation for `ℓ(b)` follows from the symmetry of the
spacetime Hessian of the phase, which annihilates the generator.

## The abstract estimate and the slab energy

[The abstract setting](../Curvature/Strichartz/Abstract/Setting.lean) takes time in an order-connected
set of reals with a slice measure for every time and one product measure. The operators
have values in the class space of their own slice, and a jointly measurable function represents
the values at all times. [A positive density](../Curvature/Strichartz/Abstract/FixedDensity.lean) over
a fixed measure gives such data. [The adjoint bound](../Curvature/Strichartz/Abstract/Bound.lean) is
proved for finite-range tests, and [the estimate](../Curvature/Strichartz/Abstract/Estimate.lean) follows by duality
with simple approximants, so no interchange of a supremum with an integral is used.
[The interpolation](../Curvature/Strichartz/Abstract/Interpolation.lean) between `L¹ → L^∞` and `L² → L²` at the
midpoint needs no σ-finiteness.

[The fourth-power bound](../Curvature/Strichartz/Parametrix/Energy/Fourth.lean) of the parametrix uses the slab
as the common space, with the images of the leaf measures.

[The remainder of the parametrix](../Curvature/Strichartz/Parametrix/Remainder/Hessian.lean) uses the disintegration of the slab
[over the levels of the phase](../Curvature/Strichartz/Parametrix/Remainder/Levels.lean) at a fixed angle. The same argument on one leaf gives
the bound at a fixed time. [Slices of weak derivatives](../Curvature/Optical/Planar/LeafSlices.lean) are found by approximation in the graph
norm, simultaneously for every frame of the leaf.

[The annular derivatives](../Curvature/Strichartz/Parametrix/Annular/Result.lean) take the energy inputs at one time and on one annulus. The general
inputs are converted by two lemmas. [The sources of a fixed-face wave](../Curvature/Strichartz/FixedFace/Sources.lean) are paths in the two forcing
spaces of the common chart, and the density of the chart is a function in every norm.
