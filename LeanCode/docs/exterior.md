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
