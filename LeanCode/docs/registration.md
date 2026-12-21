# Registration on a physical slab

## Transport

[Proposition 32.4](../Curvature/Registration/Scalar.lean) prescribes
data on the terminal leaf. The [clock frame](../Curvature/Registration/Scalar/Frame.lean)
has time vector equal to the lapse times the future unit normal.
[Connection coefficients](../Curvature/Registration/Scalar/Connection.lean)
come from a smooth extension of the pulled metric. Their restrictions
to the slab agree independently of that choice, even on a face.

[The closed flow](../Curvature/Calculus/ClosedFlow.lean) gives joint
smoothness in time and parameters through the endpoints. For
[ambient extensions](../Curvature/Registration/Scalar/Flow/Germ.lean)
one may now start at the face itself with its smooth dependence on
the spatial label. [Overlap uniqueness](../Curvature/Registration/Scalar/Glue.lean)
identifies the linear maps before proving smoothness across charts.
The [intrinsic equations](../Curvature/Registration/Scalar/Line.lean)
test any smooth field along the line. The proof of
[uniqueness](../Curvature/Registration/Scalar/Uniqueness.lean) uses
only those equations, including for the linear equation with fixed
position. For a singleton subsegment, equality at the endpoint already
gives equality on the whole segment.

## Reference chart and geometric comparison

[The inputs](../Curvature/Registration/Setting/Basic.lean) retain the
two fundamental forms, the terminal embedding on its open patch,
the nested compact sets and both cutoff functions. A
[relative cutoff](../Curvature/Registration/Setting/Cutoffs.lean) can
be extended by zero. The [reference normal](../Curvature/Registration/Reference/Normal.lean)
is the future unit normal to the coordinate levels. The
[choice of the velocity cutoff](../Curvature/Registration/Terminal.lean)
uses a common lower bound for the observer norm, including the empty
compact set. The choice precedes the [registered pair](../Curvature/Registration/Setting.lean).
The differential agrees with the auxiliary linear map at the terminal
cut. [Identification on another segment](../Curvature/Registration/Identification.lean)
requires the isometry hypothesis on its interior.
[The initial comparison](../Curvature/Registration/Setting/Cap.lean)
takes the actual geometric map and composes it with the reference chart.

## The lower cap

[The graph identities](../Curvature/Registration/Graph.lean) hold on
arbitrary open interior domains. [Containment](../Curvature/Registration/Crossing/Containment.lean)
uses the speed of the registered coordinates along the normal flow.
[Closed tensor identities](../Curvature/Registration/Crossing/Closure.lean)
and [inversion](../Curvature/Registration/Crossing/Inversion.lean) give
the limiting values and strict negativity on the entire closed ball.
The relative inverse near the extended graph is asserted on the
strict spatial domain.

At positive lower time, [one common inverse](../Curvature/Registration/Crossing/Common.lean)
is chosen inside the prescribed neighbourhood of the whole lifted cap.
[Both pullback metrics](../Curvature/Registration/Crossing/Metrics.lean)
are vacuum there. The second uses only negative reference times.
[Gauge comparison](../Curvature/Registration/Crossing/Compare.lean)
and [strict margins](../Curvature/Registration/Crossing/Margins.lean)
supply the hypotheses of [transport in the lower layer](../Curvature/Registration/Crossing/Identify.lean).
The bound on the normal speed there follows by continuity. Only after
identifying the maps on that open layer do we infer equality of their
differentials. [Proposition 32.10](../Curvature/Registration/Crossing.lean)
preserves the original radius function throughout the extension.
