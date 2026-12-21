# Initial graphs on the auxiliary strip

## One extension and one cutoff

The [annulus witness](../Curvature/Initial/Annulus/Theorem.lean)
uses the extension already selected by the low-order uniqueness
argument. There are ten multi-indices through order two in three
dimensions and four through order one. Cauchy–Schwarz therefore
costs at most √10 when converting the two square sums to sums.
The decay, shell and higher-order estimates use the same fields.

[The auxiliary estimates](../Curvature/Initial/Annulus/Auxiliary.lean)
use the cutoff specified by the input. [The data theorem](../Curvature/Initial/Annulus/Defects.lean)
keeps the physical and auxiliary fields in the same chart.
Its constants precede the choice of input. The [preparation](../Curvature/Initial/Annulus/Preparation.lean)
counts both orders of each mixed second derivative. This costs
at most √2 in the low norm. Its positive-size hypothesis matters
when passing to the angular assumptions.

## Orientation and the phase

The [graph calculation](../Curvature/Parabolic/Graph/Identities.lean)
uses the ordinary inverse phase. [Horizontal changes of basis](../Curvature/Initial/Continuity/Rotation.lean)
allow any orthogonal plane matrix. Completing it by the vertical
axis preserves the graph description. The [geometric sizes](../Curvature/Initial/Continuity/GeometricRotation.lean)
are invariant under ambient orthogonal changes. The estimates
therefore require no global smooth choice of a frame over the sphere.

The [maximal interval](../Curvature/Initial/Local/Maximal.lean)
uses an extended real upper endpoint. At a finite endpoint a
bounded sixth-order norm, a slope strictly below the threshold
and a uniform positive lower bound for the speed would give
a restart across the endpoint. On each attained prefix the
[extended graph](../Curvature/Initial/GraphExtension.lean)
is affine below the incoming face and continues above the last
leaf for a positive time. This gives actual derivatives at the
two caps.

## Prefix measures and continuation

The [graph measure identity](../Curvature/Initial/GraphMeasures.lean)
includes the boundary leaves. They have zero volume and the
pointwise area and inverse derivative estimates hold there.
In [the first-order estimate](../Curvature/Initial/FirstOrder.lean)
the constant depends on the tensor slots and the preparation.
Real and complex components have the same treatment after taking
the underlying real space. The incoming estimate does not need
a prior bulk integrability hypothesis.

The [product trace](../Curvature/Initial/ProductTrace.lean)
first identifies the spatial square-integrable representative
at every time from the increments. [Truncated quadratic forms](../Curvature/Initial/ProductTrace/Quadratic.lean)
give the half-order bound on every leaf. The
[continuity argument](../Curvature/Initial/ProductTrace/Continuity.lean)
uses the parallelogram identity. This also covers both endpoints
of the interval in [Part 8](../../part08.tex#L3909-L3985).

For [propagation](../Curvature/Initial/Propagation.lean) it would be
circular to use the improved lapse bounds to prove continuity of
the quantities entering the improvement. The [prefix identity](../Curvature/Initial/Propagation/Norms/Volume.lean)
uses positivity of the actual speed. The lapse times leaf area
density is the speed times the square root of the ambient determinant.
[Bulk integrals](../Curvature/Initial/Propagation/Norms/Bulk.lean)
use an integrable majorant, [plane suprema](../Curvature/Initial/Propagation/Norms/Sup.lean)
use uniform decay outside disks, and [running suprema](../Curvature/Initial/Propagation/Norms/Running.lean)
use continuity on compact intervals. The simultaneous improvement
applies on the connected interval of prefixes. Once the bounds
hold, [the graph tail estimates](../Curvature/Initial/GraphTail.lean)
apply with uniform constants. Propagation takes the quantified
improvement witness as a hypothesis.

## Angular definitions and chart compatibility

[The setting](../../part08.tex#L4386-L4842) separates the
[ambient data](../Curvature/Initial/ForcedStrip/Data.lean),
[inverse charts](../Curvature/Initial/ForcedStrip/Phase.lean),
[geometric operators](../Curvature/Initial/ForcedStrip/Geometry.lean)
and [analytic assumptions](../Curvature/Initial/ForcedStrip/Calculus.lean).
[Variations](../Curvature/Initial/ForcedStrip/Variation.lean) are
computed at a fixed physical point in the interior. Density
identifies any continuous extension to the boundary.
The [finiteness conditions](../Curvature/Initial/ForcedStrip/Finiteness.lean)
subtract constant vectors only in the horizontal component sizes.

The [joint inverse](../Curvature/Initial/Strip/Charts.lean)
uses a smooth family of orthogonal frames on an open parameter
domain. The inverse agrees with the physical root on the closed
strip and has positive vertical derivative equal to the reciprocal
speed. The extended inverse is smooth near each cap. The overlap
argument compares physical phases on the same region.
