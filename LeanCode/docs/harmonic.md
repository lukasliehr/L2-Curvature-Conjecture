# Harmonic charts and their limits

The [weak equations](../Curvature/Harmonic/WeakMetric.lean) use real
three-by-three matrices with the Frobenius norm. The gradient direction
precedes the matrix indices. The Hessian has its outer derivative first.
Use `letI := InteriorHessian.frobeniusInner 3` locally to apply a result
requiring an inner product on this matrix type. The underlying norm and
Borel measure do not change.

## Interior regularity

[Proposition 17.24](../Curvature/Harmonic/FixedChart.lean) constructs its
weak limit independently of the [smoothness argument](../Curvature/Harmonic/RicciFlatSmooth.lean).
The latter starts with a continuous metric and a single pair of weak
derivative arrays. `LocalRegular (n+2) g x` uses one open neighbourhood
for all nine entries at the chosen order. The neighbourhood may shrink
in the induction.

* [Localization](../Curvature/Harmonic/Localization.lean) differentiates
  compact products globally. Restriction and uniqueness identify the
  global jets on the region of agreement.
* [Finite differences](../Curvature/Harmonic/Difference.lean) use
  positive steps tending to zero. A `Controlled` family includes finite
  membership and an eventual bound. The factor for `Uniform` is one.
  For each fixed step, [translated equalities](../Curvature/Harmonic/DifferenceProducts/Leibniz.lean)
  use finitely many translates of null sets.
* The [Fourier symbol](../Curvature/Harmonic/DifferenceFourier/Symbol.lean)
  is proved for arbitrary L² representatives by density. Its derivative
  uses the factor $2πi$. The [frozen estimate](../Curvature/Harmonic/Frozen.lean)
  first sums the squared norms of all ordered Hessian entries. The
  [variable coefficient argument](../Curvature/Harmonic/Variable.lean)
  absorbs the Frobenius error at most $1/(2Λ)$ on the cutoff support.
* The [first step](../Curvature/Harmonic/FirstControl.lean) puts the
  cutoff on the unshifted difference. Sum over the nine equations before
  absorbing the square root of the total Hessian size. At [higher orders](../Curvature/Harmonic/HigherControl.lean)
  the graded product estimates use L², L⁴ and L∞. The [regularity step](../Curvature/Harmonic/RegularityStep.lean)
  handles the terms where a derivative hits the cutoff in both cases.
* The [converse criterion](../Curvature/Harmonic/DifferenceFourier.lean)
  needs just the diagonal Hessian in the direction of each difference.
  Fatou gives the three pure powers of the frequency. Their sum and
  the L² term control the entire Sobolev weight. The continuous representative
  agrees everywhere with each local embedding, so `WeakHarmonicRicciFlat.smooth`
  gives the gauge and both coordinate and geometric Ricci vanishing
  for the original metric.

## Limits on one ball

[The fixed chart hypotheses](../Curvature/Harmonic/FixedChart.lean) use
the sum of the L² sizes of the field and the two derivative arrays.
`bounded_of_smooth` supplies the weak data from an upper bound and
smoothness on the larger ball. The [interior estimate](../Curvature/Harmonic/InteriorHessian.lean)
has a constant independent of the number of components.

[Compactness](../Curvature/Harmonic/FixedChart/Compact.lean) uses one
subsequence for all smaller rational radii. Interpolation gives Cauchy
gradients in L² and L⁴. [Products](../Curvature/Harmonic/FixedChart/Products.lean)
use the Ricci polynomial's bidegree on the indicated Lᵖ classes. Comparing
two smooth equations gives the [principal contraction estimate](../Curvature/Harmonic/FixedChart/Equation.lean)
before either Hessian has a limit. The resulting limits agree on smaller
balls by test separation. The [weak equations](../Curvature/Harmonic/FixedChart/Passage.lean)
use uniqueness in L² to identify the L⁴ gradient limit with the chosen jet.

## Sample labels and the metric development

[Selection](../Curvature/Harmonic/SelectSamples.lean) uses level n in Lean
for the positive level n+1 of the text. Only the last generation of each
finite tree needs a label. A point within one step of the previous radial
level is found by cutting a nearly shortest curve at a distance level.
Each label gets a fixed chart at each index on its defining tail.
[Restriction](../Curvature/Harmonic/Subsamples.lean) keeps the labels
and changes the thresholds to their least retained indices. The
[metric limits](../Curvature/Harmonic/MetricLimits.lean) select one
subsequence across labels and apply the interior estimates on that
subsequence, giving convergence in both H² norm conventions.

[The Euclidean criterion](../Curvature/Harmonic/Flat.lean) is independent
of smooth geometry. Local isometries on convex domains are 1-Lipschitz
by continuous induction on a segment. Charts on a compact ball have a
common recentering radius, allowing extension by gluing overlapping balls.
Lifting chains works from every starting lift. A nontrivial deck
transformation would generate more disjoint equal-radius balls than fit
inside the available Euclidean volume. Thus the development is injective
and the inverse is the required pointed isometry.

## Euclidean approximation and glued coordinates

* [Distance realization](../Curvature/Harmonic/Realization.lean) uses
  the separation quotient of the disjoint union of the open balls.
  Its pair errors concern the actual tail of each label pair. The
  [open cover](../Curvature/Harmonic/OpenCover.lean) uses compact images
  to pass the coordinate buffer to the limit. The strict two-link
  splitting property in [LimitChains](../Curvature/Harmonic/LimitChains.lean)
  yields chains with any requested mesh. [LimitGrowth](../Curvature/Harmonic/LimitGrowth.lean)
  chooses a finite separated family in the limit before using the
  lower volume bound at that integer.
* [Flat coordinates](../Curvature/Harmonic/Flatten.lean) stay on the
  original Euclidean domain. The [radial transport](../Curvature/Harmonic/Flatten/Parallel.lean)
  uses ODE uniqueness after rescaling time. For a constant direction v
  and radial vector field P, the derivative Z of the transported field
  in direction v satisfies $∇_P Z=-Z$. Along a ray, $tZ$ solves the
  homogeneous system with zero initial data. This includes the centre
  without division by t. Compare distances after composing the sample
  chart with this flattening, restricting to a quarter of its target
  radius for the exact lower bound.
* [Transitions](../Curvature/Harmonic/Transition.lean) take the larger
  of the two first available indices. The difference equation has
  forcing $(A-A_j):D^2T$. The [two gains](../Curvature/Harmonic/Transition/Gain.lean)
  localize the ordered first and second partials before absorption.
  Each step gives uniform convergence on its plateau. [Mixed convergence](../Curvature/Harmonic/Mixed/Norms.lean)
  is equivalent to convergence in both the C² sum and H³ square-sum
  norms. The [cutoff argument](../Curvature/Harmonic/LimitCutoffs.lean)
  uses this on each overlap and uniform separation off the support.
* [Compactness](../Curvature/Harmonic/Compactness.lean) first restricts
  the chart distances, then the metrics. The lower volume bound is
  transported separately for each integer. The chart family in
  [EuclideanData](../Curvature/Harmonic/Approximation.lean) is finite
  with index n referring to the original manifold at start + n. Its
  coordinate maps have a common domain and all cutoff tests use that
  same sequence. Outside the connected case, the distance finiteness
  clause is explicit.
* [Gluing](../Curvature/Harmonic/Gluing.lean) uses the fixed limit
  denominator and recentres at the actual pointed base. The
  [local inversion](../Curvature/Harmonic/LocalGluing.lean) and
  [pointed image](../Curvature/Harmonic/PointedImage/Eventual.lean)
  preserve the radius-eight source and the radius-seven target.
  The [metric change](../Curvature/Harmonic/MetricChange.lean) estimates
  the norm after applying an arbitrary restricted diffeomorphism,
  with constants chosen before the domain. In the [glued metric](../Curvature/Harmonic/GluedMetric.lean)
  sum the estimates over the finite cover of the radius-four ball.

## Uniform radius

[Theorem 17.64](../Curvature/Harmonic/RadiusTheorem.lean) uses one
positive function of the volume parameter and the tolerance. The proof
retains the compact closed ball alternative and first proves the Ricci
norm finite before using its real value.

* [The energy solution](../Curvature/Elliptic/WindowEnergy.lean) is
  identified by tests. [The chart correction](../Curvature/Harmonic/Finish/Chart.lean)
  applies it column by column. The all-orders estimates give smooth
  representatives. Smallness controls their gradients, which allows the
  change of coordinates on the prescribed inner ball.
* [Point selection](../Curvature/Harmonic/Blowup.lean) produces one
  sequence of rescaled spaces from failure of the normalized estimate.
  [Compactness](../Curvature/Harmonic/Compactness.lean) and
  [flat improvement](../Curvature/Harmonic/FlatImprovement.lean)
  contradict its upper radius bound.
* [The numerical choice](../Curvature/Harmonic/RadiusTheorem/Constant.lean)
  uses the first successful reciprocal bound over small carriers.
  [Second countability and separation](../Curvature/Harmonic/SmallCarrier/Basic.lean)
  encode points by subsets of the naturals. The transported charts,
  balls, volume and Ricci norm give the identical bound in every
  universe. [Scaling back](../Curvature/Harmonic/RadiusTheorem/Estimate.lean)
  uses the original radius and Ricci size.

## Metric and two-tensor estimates

[The buffered estimates](../Curvature/Harmonic/Buffered.lean)
use one harmonic chart on its whole prescribed source. The metric
estimate uses the half-radius ball for two derivatives and the
quarter-radius ball for the first derivative in L⁶. The tensor
estimates use the latter ball. [Coordinate components](../Curvature/Harmonic/Buffered/Coordinates.lean)
place the derivative first. [Raising a Christoffel index](../Curvature/Harmonic/Buffered/Contractions.lean)
uses the operator bound on each vector, while the two connection
corrections use the sum of squares over all three free indices.
[The volume comparison](../Curvature/Harmonic/Buffered/Volume.lean)
keeps the factors from the density and tensor rank distinct.

## Uniform charts, covers and the logarithmic lapse

[The physical radius](../Curvature/Harmonic/PhysicalRadius.lean)
uses half the global lower bound at the unit ball. The resulting
chart is available before rescaling and without attainment of the
harmonic radius. [Small rescaled data](../Curvature/Harmonic/SmallBalls.lean)
follow by dilating in this chart. The derivative norms of the
metric acquire a factor √r and the fourth norm of the second form
a factor r to the power 1/4. The [controlled cover](../Curvature/Sequence/IntrinsicCover.lean)
uses tolerance 1/20 and coordinate radius 24, with the same constants
for the Borel and completed versions of the low tests.

[The logarithmic lapse](../Curvature/Green/LogLapse.lean) uses this
physical radius at tolerance ε₁. The [pointwise Bochner argument](../Curvature/Green/LogLapse/Bochner.lean)
keeps the Hessian and the fourth power of the logarithmic gradient.
After the outer cutoff estimate, [the Green inverse](../Curvature/Green/LogLapse/Local/Point.lean)
is tested with the inner cutoff times the square root of one plus the
gradient square. A normalized indicator on any nonempty strict superlevel
set would contradict the uniform bound on these integrals. This gives
the pointwise inequality. [Physical low bounds](../Curvature/Introduction/Development/PhysicalLow.lean)
use the actual lapse equation on the leaf and its normalization, with
no positive lower bound uniform in the datum.
