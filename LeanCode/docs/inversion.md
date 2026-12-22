# Scalar estimates and the Cauchy data map

For the preparation of a phase, see the [initial graph notes](initial.md).
The two signs share one compact set and radial cutoff. The normalized
packet operator and the double-divergence cap tests use different
Fourier prefactors. Keep the prefactor on the synthesized factor when
moving between them.

## Cap measures and rectangular multipliers

[The cap pair](../Curvature/Initial/DiagonalCaps.lean) only needs a C²
metric and C⁴ phase. Its [area construction](../Curvature/Initial/DiagonalCaps/Area.lean)
uses compatible graph densities on level sets. For a smooth packet the
[area identity](../Curvature/Initial/PacketInput/Area.lean) compares
these measures with the given graph areas. The empty level has zero
measure. The [Cartesian Sobolev estimates](../Curvature/Initial/PacketSobolev.lean)
use the real isometric inclusion into the unitary Fourier space.

The [rectangular estimate](../Curvature/Initial/Rectangular.lean)
works for measurable coordinates without an injectivity requirement.
The joining step is [finite summation and Fatou](../Curvature/Initial/RectangularLimit.lean).
The sum of the coefficient bounds also dominates every rounded
multiplier. At fixed x this gives an integrable majorant independent
of the rounding level. In [one narrow cap](../Curvature/Initial/NarrowCap.lean)
subtract the affine part at the spatial point before estimating
the phase. The centre map still uses the original phase.

## Two integrations by parts

[Rows.Input](../Curvature/Initial/Rows/Basic.lean) holds one ordered
phase pair, the common central phase, a positive separation and the two
amplitudes. The right amplitude is conjugated when inserting the smooth
cap data. The [polynomial](../Curvature/Initial/Rows/Directions.lean)
is a function over the whole family of inputs. This ensures that
[the expansion](../Curvature/Initial/Rows/Expansion.lean) selects
one finite list before choosing the cap pair.

The [component classes](../Curvature/Initial/Rows/Fields.lean)
record the two symbol multiplicities as a pair of natural numbers.
Powers in a row of grade (1,1) are at most one. A product of two
first fields from opposite sides retains one separation factor per
normal. The [single-side derivative](../Curvature/Initial/Rows/Intrinsic.lean)
uses a smaller list of generators to exclude opposite-side terms.
Projected differentials use their covector components. Metric and
inverse-metric entries are available to raise and lower indices.
Differentiate contractions with the metric connection before taking
components. This removes spurious derivatives of the metric from
the direction polynomials.

## Normalization and assembly

[PacketInput](../Curvature/Initial/PacketInput.lean) shares the actual
metric and phase between the graph, scalar and diagonal tests.
[The smooth profile theorem](../Curvature/Initial/SmoothProfile.lean)
includes both sums with one constant. In [normalizing the symbol](../Curvature/Initial/ProfileNormalization.lean),
divide both background and remainder by the same positive size.
The angular Fourier classes supply actual weak gradient representatives
in the metric test. The uniform constant can be enlarged before any
choice of input because the two indices give either 1 or ε.

The [global Gram estimate](../Curvature/Initial/GlobalGram.lean)
includes J = 0 without a separated-pair test. At a fixed group of
six differences each row and column has at most six partners. Counting
both gives the one-order bound with factor 12, including arbitrary
finite subsets. The [band comparison](../Curvature/Initial/BandIsometry.lean)
retains the separate near, far and opposite contributions.
[The two-sided annular argument](../Curvature/FIO/Coercivity.lean)
uses bounded direction cosines before multiplying by the output
radius. In [the two operator domains](../Curvature/FIO/Weights.lean)
the transferred inverse carries first-order data to first-order
inputs before the derivative comparison is used.

## Energy space

Store the two weighted coefficients in [CauchyRows.X](../Curvature/Initial/CauchyRows/Coefficients.lean)
with the sum of their L² norms. The order-two coordinate uses the
Hilbert pair norm. Both representations set the unweighted value to
zero at the null origin. The [base identification](../Curvature/Initial/EnergyMap/Base.lean)
sends (v,w) to (|D|v,iw), with the opposite phase on the inverse.
Its [order-two space](../Curvature/Initial/EnergyMap/Graph.lean)
stores energy and two gradient classes in the sum norm. It is complete
by the equivalence with the first-order Hilbert pair.

[The metric comparison](../Curvature/Initial/EnergyComparison.lean)
allows infinite derivative norms and proves the converse membership
from the weak metric Hessian. [The resulting Cauchy bijections](../Curvature/Initial/EnergyMap.lean)
agree at both orders, and the same sequence of smooth annular tests
converges in the Cartesian and physical norms. For
[bounded frequencies including zero](../Curvature/Initial/CauchyOrigin.lean)
the inverse radius is square integrable on each ball in dimension
three. This gives absolute integrability of the unweighted coefficients
without any unweighted L² hypothesis.
