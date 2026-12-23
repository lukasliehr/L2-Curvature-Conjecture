# Exterior geometry

## Fields and scales

The [input](../Curvature/Exterior/Input.lean) uses a symmetric matrix
field and a scalar lapse in four Euclidean coordinates. At each time
the first spatial form is the matrix value. The second uses the time
derivative within the actual slab, with factor −1/(2n). Its entries
are smooth in space and satisfy the weak derivative identities also
at the two time caps. The spatial L² norms use the density √det g and
the positive square root of the inverse metric in every slot. The
prefix keeps the normal derivative of the lapse in the same energy
sum as the second form. One envelope and one sequence of Hölder
bounds cover all orders. [Enlargement](../Curvature/Exterior/Envelope.lean)
proves the counting ℓ² estimate from bounds on finite initial sums.

The [comparison map](../Curvature/Exterior/Comparison.lean) has a
differential on the closed source cylinder. Its injectivity follows
from the metric identity and the nondegeneracy of the source. It need
only give a local isometry. The [sum norm](../Curvature/Exterior/ModelNorm.lean)
is bounded by the maximum in Lemma 27.60 times (q+1)⁴, since each
spacetime multiplicity is at most q. This counts the time derivative
as well. The [scale choice](../Curvature/Exterior/ModelScales.lean)
precedes the data and places the full rescaled initial ball in the
annulus of the selected radius.

The [rescaling](../Curvature/Exterior/Rescale.lean) includes the
within-derivatives of the connection and the traced curvature. Both
boundary faces belong to the same scaled domain. The local
[graph inverse](../Curvature/Exterior/GraphInverse.lean) uses a closed
ball of radius 7/16 to retain all possible preimages in the open
half ball. The joint inverse extends at either endpoint by the
time-preserving local inverse.

## Hamiltonian and angular variables

[Inverse jets](../Curvature/Exterior/InverseJets.lean) use independently
labelled derivative slots. Only the value of the inverse needs an
operator bound. Higher derivatives use Frobenius lengths, with the
factor for each direction retained in the product. The
[inverse defect](../Curvature/Exterior/PhaseInverse.lean) keeps one
factor of the original defect, also at order zero.

[The scaled phase](../Curvature/Exterior/ScaledPhase/Basic.lean)
uses the increasing eikonal sign. Its space and momentum variables
have a joint Euclidean norm. The velocity is the negative momentum
gradient of the Hamiltonian. Its [speed estimate](../Curvature/Exterior/ScaledPhase/Coefficients.lean)
applies to all nonzero momenta, before any control of the momentum
shell. [The affine normal](../Curvature/Exterior/Star.lean) evaluates
the same normalization at a unit covector. The
[round charts](../Curvature/Exterior/RoundJets/Charts.lean) use
the six ordered hemispheres of the initial graph construction.
Their smaller disks have radius √3/2 and the closed disks lie in
the smooth domain of the larger charts.

## The phase on an individual shell

[The round derivative estimate](../Curvature/Exterior/RoundJets.lean)
uses the degree-zero extension from the earlier angular calculus. It
measures the angular slots in a round frame and the target with its
Euclidean length. The constant precedes the choice of output dimension.

[Physical rays](../Curvature/Exterior/PhysicalRays.lean) solve the
equation with terminal spatial position and prescribed initial
momentum. The speed bound applies throughout the full interval.
[The momentum estimate](../Curvature/Exterior/RayBounds.lean) starts
from the unit covector. Whenever the desired closed bound holds the
momentum lies strictly inside the open shell, so one further short
increment is available. [The proof](../../Blueprint/part10.tex#L3966-L3985)
uses continuous induction, including zero forcing.

In [the differentiated equations](../Curvature/Exterior/Momentum/Equation.lean)
the highest derivative comes from the one-block term. The spatial
derivative of velocity has the small coefficient of the momentum
derivative of the force by equality of the two mixed derivatives of
the scalar symbol. The factor 4L in the [two-endpoint estimate](../Curvature/Exterior/Momentum/Increment.lean)
permits absorption. The [phase value](../Curvature/Exterior/PhaseValue.lean)
is integrated at a fixed physical position. The
[normalized fields](../Curvature/Exterior/Normalized.lean) retain a
factor of 1/R in the difference between the two normals.

For the [wave formula](../Curvature/Exterior/WaveFormula.lean) write
r = Tu. The null identity implies that the negative time-time Hessian
is the mixed Hessian on N and T. This contributes Nr − r k(N,N).
The spatial Laplacian contributes −Nr − r div N. Maximality removes
the mean curvature term, leaving the signed expression in Lemma 70.33.
Interior limits give the two cap values. The [wave jets](../Curvature/Exterior/WaveJets.lean)
use one extra derivative of the metric and of the normal deviation.

## The rescaled graph

[The initial constraints](../Curvature/Einstein/BottomConstraints.lean)
follow from the two fundamental forms in any smooth metric extension.
Ricci vanishes by continuity. The signed second form uses the spatial
derivative of the normal along the inclusion. In the
[rescaling](../Curvature/Exterior/ScaledFields.lean) the same rule applies
at both caps. The acceleration is the spatial logarithmic lapse gradient.
Its [integrated bound](../Curvature/Exterior/ScaledEstimates.lean)
uses the length scale times the actual rescaled interval length.

The [observer comparison](../Curvature/Exterior/Velocity/Observer.lean)
reflects the second vector across the unit normal before applying
Cauchy–Schwarz. This gives bounds in both directions. The
[velocity estimate](../Curvature/Exterior/Velocity.lean) charges the
acceleration on the whole line and the connection on the current
segment. The [graph theorem](../Curvature/Exterior/GraphDomain.lean)
uses the inverse of the projected comparison map. Both the metric and
the second form are evaluated along that inverse. Their pullback
identities give maximality on each spatial graph, including both caps.

## The local Poisson estimate

The [global Cartesian chart](../Curvature/Exterior/GreenLapse/Metric.lean)
identifies the exact metric measure and the differential length. The
[Sobolev comparison](../Curvature/Exterior/GreenLapse/Sobolev.lean)
uses Λ to the powers 1/4 and 5/4 for the scalar and covector terms.
[One sequence of compact tests](../Curvature/Exterior/GreenLapse/Identify.lean)
approximates both the value and the differential. The energy equation
then identifies the smooth representative with the inverse.

In [the separated-source estimate](../Curvature/Exterior/GreenLapse/Abstract/Separated.lean),
normalize the far source when its mass is positive. Two cross tests
and two tests with the square cutoff give a single expression. The
[two squares](../Curvature/Exterior/GreenLapse/Abstract/Squares.lean)
give an upper bound involving only the local second moments. Restore
the mass by linearity and treat mass zero separately. The
[pointwise conclusion](../Curvature/Exterior/GreenLapse.lean) uses
normalized indicators of small finite-volume neighbourhoods. It
requires no bound on the total volume. The [lapse estimate](../Curvature/Exterior/LapseSize.lean)
uses the resulting inequality at radius R/64. A bound on the compact
core is needed only for qualitative integrability of the source.

## Higher derivatives on the graph

The [interior estimate](../Curvature/Exterior/Interior.lean) uses the
exact Calderón–Zygmund thresholds at six and twelve. The cutoff is
squared on the Hessian and appears once on the gradient. Integration
by parts and Hölder absorb the first derivative before the Morrey
estimate is applied on the inner ball. In the [graph induction](../Curvature/Exterior/GraphJets.lean)
the first differentiated source contains a quadratic Hessian term.
The twelfth norm controls its sixth norm. At every higher order only
one factor needs the highest derivative in L⁶. The operator jets are
converted back to the full sum of Cartesian Hölder norms.

The [induced fields](../Curvature/Exterior/GraphFields.lean) have
order m bounds from the model through m+2. The physical second form at
the centre uses a separate order-zero choice. For [curvature](../Curvature/Exterior/Curvature.lean)
the frame is orthonormal in the physical observer form. Each slot is
transported by the comparison differential, including the derivative
slots at the caps. The scale of the order m curvature length is the
inverse length scale to the power m+2.

The [lapse induction](../Curvature/Exterior/GraphLapse.lean) uses
the scale η²/R throughout. [The trajectory](../Curvature/Exterior/Trajectory.lean)
keeps the increment proportional to elapsed time. The
[return to the labels](../Curvature/Exterior/Pullback/Estimate.lean)
uses one extra derivative of the trajectory in the two form pullbacks.
The metric and second form use model bounds through m+5, the scalar
lapse only through m+4.

## Comparison on the full cylinder

The [column construction](../Curvature/Exterior/Column.lean) starts
with one canonical development. A [smooth positive extension](../Curvature/Exterior/Column/Ambient/Extension.lean)
of the physical metric and lapse supplies the ambient temporal
product. On the closed slab prescribe the given pair. Off it the
permitted values form a convex cone. This selection requires no
uniform collar at infinity. Vacuum is used on the actual slab only.

The [time cut](../Curvature/Exterior/Column/Physical.lean) has
complete Euclidean labels and a uniform speed bound. After reversal
the physical normal and second form acquire a minus sign. The
[reflected metric](../Curvature/Exterior/Column/Reflected.lean)
has exactly that second form at the matching cap. The
[immersion on the whole core](../Curvature/Exterior/Column/Reversed.lean)
includes every vertical segment with label in the unit ball.
[Returning to the physical chart](../Curvature/Exterior/Column/Unscale.lean)
undoes the time reflection and both dilations. Agreement of
[first jets](../Curvature/Exterior/Column/Agreement.lean) propagates
in both directions along short vertical segments, including at the
two time faces. The [glued map](../Curvature/Exterior/Column/Glue.lean)
has the differential of each local representative in its domain.

## Uniform estimates and physical angular slots

The [comparison tail](../Curvature/Exterior/Coefficients/Tail.lean)
keeps the graph and comparison thresholds fixed over every sequence
agreeing through the third order. The [coefficient theorem](../Curvature/Exterior/Coefficients.lean)
uses a common dyadic cutoff and a single bound per order, including
the two curvature estimates. The cap for the model constants through
m+5 needs spatial input only through m+7.

In [the phase theorem](../Curvature/Exterior/Phase.lean), the threshold
uses the coefficient at order two. Its value is fixed by spatial
input through order twelve. At order m at least one, the estimates
use that coefficient and the one at m+1. The sixth constant is
enlarged to include the wave through order four and the difference
of the normals through angular order one. All five physical fields
are independent of the radius. The [change of variables](../Curvature/Exterior/Phase/Scaling.lean)
scales each spatial derivative without affecting the angular frame.
