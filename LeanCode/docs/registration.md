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

## The small graph problem

[Lemma 1.23](../../Blueprint/part01.tex#L2273-L2530) is
[formalized here](../Curvature/Registration/SmallGraph/Theorem.lean).
The physical slab uses the standard four-dimensional half-space
model. No compactness of the entire terminal leaf is required.
[The constants](../Curvature/Registration/SmallGraph/Constants.lean)
are fixed before the input slab. The rate is 3A + 48B.
The terminal diffeomorphism is written as a maximal-atlas chart
onto the open ball of radius five. Inserting time zero gives the
map into the reference. Only the lower spatial block bound is needed.

[The identity chart](../Curvature/Registration/SmallGraph/Reference.lean)
of the open cylinder preserves the coefficient field and its derivative
on the cylinder. Values of its total representatives elsewhere are
irrelevant. [Both cutoffs](../Curvature/Registration/SmallGraph/Cylinders.lean)
use compact plateaux, with the terminal one constructed directly on
the leaf. The compact set for matching lies inside this plateau.
The [physical normal](../Curvature/Registration/SmallGraph/PhysicalFace.lean)
points outwards at the upper face because the clock has a maximum
there and its normal derivative is positive.

On the reference side [negate all four coordinates](../Curvature/Registration/SmallGraph/Past.lean)
to use the standard inward half-space model. This sends the physical
past side of the zero level to the nonnegative first coordinate.
[The normal and its covariant derivative](../Curvature/Registration/SmallGraph/PastNormal.lean)
are transported by the inclusion. [The labels](../Curvature/Registration/SmallGraph/PastLabels.lean)
are reflected too. This yields a [one-sided face](../Curvature/Registration/SmallGraph/PastFace.lean)
with the prescribed first and second forms. The
[cap comparison](../Curvature/Registration/SmallGraph/Comparison.lean)
therefore applies with common labels. Restrict its isometry to
the preimage of the inner cylinder before identifying the registration
field. [The compact cap](../Curvature/Registration/SmallGraph/Start.lean)
then yields a single starting branch with strict margins.

[The entry estimate](../Curvature/Registration/SmallGraph/LineEstimates.lean)
bounds the Christoffel contribution using the full ordered array of
first derivatives. [The acceleration identity](../Curvature/Registration/SmallGraph/Acceleration.lean)
uses the physical connection on a normal line, with time derivatives
through the terminal face. [The pointwise estimates](../Curvature/Registration/SmallGraph/Bounds.lean)
give the speed, tilt, spatial slope and lower bound for its denominator.
[Control.propagate](../Curvature/Registration/SmallGraph.lean)
improves the normal and height estimates on every branch. Continuity
passes both estimates to the entire closed rim. The
[infimum argument](../Curvature/Registration/SmallGraph/Continuation.lean)
then returns a lift through time zero.

[Restricting to radius three](../Curvature/Registration/SmallGraph/Strip.lean)
gives strict vertical monotonicity, spacetime injectivity and the
transport bound for the inner ball. The
[slice charts](../Curvature/Registration/SmallGraph/Charts.lean)
and [height bounds](../Curvature/Registration/SmallGraph/Height.lean)
include both faces. The [conclusion](../Curvature/Registration/SmallGraph/Assembly.lean)
uses the entire preimage of the open set in each leaf and records
the exact terminal domain and map.

[The graph formula](../Curvature/Graph/ExactH.lean) treats weak
Hessians and the [intrinsic comparison](../Curvature/Graph/ExactH/Intrinsic.lean)
computes the actual second-form trace. The proof of
[maximal tangency](../Curvature/Graph/MaximalTangency.lean)
uses a Lipschitz bound in the lower jets while keeping one Hessian
fixed. The exponential comparison attains an ambient local minimum
even if a minimizer lies on the outer sphere. This avoids taking
a boundary derivative there.

## Comparing developments on their common strip

[The wave model](../Curvature/Einstein/EndWaves.lean) is chosen on a
truncated annulus and then [translated to the given centre](../Curvature/Registration/EndModel.lean).
The reversed terminal leaf has the original metric and the negative
of the original second form. [The prefix construction](../Curvature/Registration/ReversedPrefix.lean)
compares both developments with one model. It transports the normal
acceleration through the inclusion of the cut, including its upper face.

[The two segments](../Curvature/Registration/WaveHit.lean) are contained
in the two domains of a single local isometry. A compact substrip of
coordinate radius 5/2 gives continuity of the inverse. Inverting local
extensions supplies smoothness even on the initial face. In the compact
part use [cap matching](../Curvature/Registration/CoreMatch.lean)
and [product neighbourhoods](../Curvature/Registration/CoreRegion/Tube.lean)
on both sides. The target neighbourhood contains each preceding normal
segment. The target clock increases at least as fast as source proper
time by [the unit-vector estimate](../Curvature/Registration/CoreRegion/Speed.lean).
[Integrated lapse](../Curvature/Registration/IntegratedLapse.lean) uses
pointwise normalization at infinity. The [paired registration](../Curvature/Registration/Pair.lean)
fixes one width for every label and both orders of comparison.

A [source hit](../Curvature/Registration/HitHeight.lean) only requires
the source segment. Isometry uniqueness from the initial first jet
makes the height independent of the witness. At a positive maximum
the [two graph equations](../Curvature/Registration/HitTangency/Chart.lean)
hold in one interior chart. [Tangency](../Curvature/Registration/HitTangency.lean)
and noncompactness give the upper bound. Only now use the second
segment to reverse the hit and get equality. [Normal-orbit uniqueness](../Curvature/Registration/HitLabels.lean)
identifies the spatial labels throughout the preceding segment.
[Local comparison](../Curvature/Registration/LocalAgreement.lean)
extends the metric and lapse equality to the closed prefix.

[Restart data](../Curvature/Registration/RestartData.lean) put both
forms back on the common original label manifold. Either side can
supply the finite first order. [Restart comparison](../Curvature/Registration/Restart.lean)
uses translated half-space cuts for both developments. Thus the
original model spaces and carrier universes can be independent.
[Complete-strip matching](../Curvature/Registration/CommonStrip.lean)
uses continuous induction up to each included time separately. At a
positive restart time the within-derivative of the metric from earlier
times identifies the second form. At zero the two initial pullbacks
supply the identity. No one-sided finiteness test is imposed at a
last common point. The map on the two cuts is exactly the first
normal product composed with the inverse of the second.

## Signed cap data and tilted graphs

The [matched data](../Curvature/Registration/MatchedData.lean) keep
both carriers, their clocks, the full initial fibres and the partial
isometry between open subsets of those fibres. All the metric and
second-form tests use the given identification. The [terminal metric
extension](../Curvature/Registration/ReferenceExtension.lean) is a
separate open spacetime. The vacuum requirement on the extension
only concerns the original strict past.

For the reference second form, [project both arguments](../Curvature/Registration/TiltedK/Regular/Field.lean)
before taking the full covariant derivative. Extendibility in local
charts gives regularity even at the boundary. The observer length
of the form agrees with its intrinsic leaf length by the
[frame calculation](../Curvature/Registration/BoostDerivatives/Matched.lean).
In the product rule for the Lorentzian squared contraction, the
undifferentiated factor vanishes in normal slots. Thus the product
equals the ordered observer contraction even though the derivative
may have nonzero normal entries. [Differentiating its square](../Curvature/Registration/TiltedK/Derivative.lean)
proves the fourth-power estimate, including at a zero of the form.
[The graph estimate](../Curvature/Registration/TiltedK.lean) needs
only a Borel height with the prescribed range. Integrating each
time column first allows the use of full fixed-time slice bounds.

## Terminal continuation and matching

[The cap atlas](../Curvature/Registration/MatchedData/Reference.lean)
includes ambient germs for the chart and its inverse. The
[terminal start](../Curvature/Registration/TerminalStart.lean) uses
the standard four-dimensional half-space models for the same-side
vacuum matching. The physical inputs can have other manifold models.
[Cutting the original development](../Curvature/Registration/StripData/Window.lean)
gives the half-space atlas on the closed interval. The two forms and
the original transport are identified on the full leaves in
[the physical comparison](../Curvature/Registration/StripData/Physical.lean).

The [ball bound](../Curvature/Registration/BallSup.lean) and
[uniform improvement](../Curvature/Registration/BoostImprovement.lean)
hold before taking the [infimum](../Curvature/Registration/TerminalInfimum.lean)
over branch times. The closed branch supplies the two face values.
For the [terminal margin](../Curvature/Registration/TerminalMargin.lean)
use strict monotonicity on each time column together with the spatial
coordinates. Compactness gives a continuous inverse on the closed
region. Restrict its local smooth germs to the permitted side at
each end, including at the spatial rim.

## Registered families

The [general family](../Curvature/Registration/Family.lean) keeps the
constants in Definition 125.5 independent. The
[existence proof](../Curvature/Registration/Family/Windows.lean) makes
specific choices and returns a witness with a radius for every
permitted triple of physical bounds and size. It quantifies over
every physical window and every signed input at that size.
The reference carrier and its source label type have separate
universes, independent of the physical spacetime.

* [The harmonic cap](../Curvature/Terminal/Cap.lean) uses the smaller
  scale λ = r/4 when constructing a family. The ordered weak norms
  bound the multi-index square sums. Passing to the sum of the nine
  scalar Sobolev norms costs a factor of three.
* [The matching map](../Curvature/Registration/Family/Matching.lean)
  divides chart coordinates by four. Pulling back both covariant
  slots contributes 1/16. The sharp second form contributes the
  additional factor four. This gives the two original physical
  forms at the registration scale r.
* The [cover](../Curvature/Registration/Family/Cover.lean) selects
  centres after choosing the charts. Its multiplicity estimate
  controls the outer patches, the larger harmonic patches and the
  transported patches. [The strip](../Curvature/Registration/Strip.lean)
  uses the terminal member of the same selected pair throughout.
* The [reference cylinder](../Curvature/Registration/Family/Cylinder.lean)
  and its full faces retain the original normal product, frame and
  coefficient budget. The [scalar energy estimate](../Curvature/Registration/Family/Energy.lean)
  is uniform in the finite array dimension. The connection error,
  acceleration and wave source use the same physical time cuts.

## Uniform low estimates

[One member](../Curvature/Registration/Family/Member/Energy.lean)
contributes its entire unlapsed face flux and its terminal curvature
integral. The [window bound](../Curvature/Registration/Family/WindowEnergy.lean)
sums these inequalities over the countable original index, using
the inner cover and the outer multiplicity. The factor r cancels
in the physical curvature comparison.

For the [distance estimate](../Curvature/Registration/Global/Coarse.lean)
extend the local comparison by induction over distances at most
n times half a step. An approximate segment from the second point
gives a shorter pair and one local step. The slack in the path length
is absorbed by the given coefficient of the elapsed time. The
[volume proof](../Curvature/Registration/Global/Volume.lean) splits at
twice this displacement. The [continuation argument](../Curvature/Registration/Global/Apriori.lean)
uses continuous induction on each included prefix.

[Preparation](../Curvature/Main/Preparation.lean) stores one extension,
one normalized input and all its terminal bounds. The low scales and
higher parameters use the same witness and radius function.
[The low record](../Curvature/Main/LowRecord.lean) computes the time
and size constants before seeing the datum. The
[a priori estimate](../Curvature/Main/Apriori.lean) takes the
preparation as an input. It applies to a given smooth admissible
development over either endpoint convention and needs only the
zeroth initial order. Existence of the preparation and the two final
theorems are separate obligations.

## Higher estimates and propagation

[The physical prefix](../Curvature/Registration/Prefix/Physical.lean)
stores an actual development on the closed interval. The
[choice of parameters](../Curvature/Registration/Prefix/Parameters.lean)
precedes the physical bounds. Its radius and the low comparison
radius use the same registration witness at different inputs.

The [induction](../Curvature/Registration/Prefix/Induction.lean) uses a
nondecreasing common constant for all earlier orders and a decreasing
positive width. [At one step](../Curvature/Registration/Prefix/Induction/Step.lean)
first absorb the energy of each member, known to be finite. For
products of two lower orders, a single diagonal of the double sum
of nonnegative squares is bounded by the whole sum. The additive
reference offset always multiplies a physical factor. The terminal
patch estimate then gives a finite real endpoint inequality. This
allows the second absorption without subtracting any time supremum.
The propagation cost is a power with exponent the ceiling of the
fixed time bound divided by the chosen step length.

[The schedule](../Curvature/Registration/Prefix/Induction/Schedule.lean)
keeps the estimates for arbitrary family index types as well as the
indices of centres chosen on the terminal leaf. The constants are
defined independently of both types. The harmonic scale, initial
sizes and observer sums use one physical input at every earlier
order. Returning to the original metric costs exactly r⁻ʲ at
order j.

[The higher choice](../Curvature/Main/Higher.lean) has a guarantee
conditional on finiteness at each included leaf at the chosen order.
[The prefix theorem](../Curvature/Main/Prefix.lean) constructs such a
choice from the same low record. [Propagation](../Curvature/Introduction/Propagation.lean)
removes the leafwise premise on a prescribed closed interval. An
initial interval of finiteness follows from the
[exterior graph argument](../Curvature/Introduction/Propagation/Local.lean)
and compact core. On each closed prefix, pass through its actual
half-space atlas and transport the estimates back to the original
model. A singleton application of intrinsic recovery provides the
finite input for a restart strictly before the endpoint. The lower
limit at the endpoint uses the [integrals on fixed labels](../Curvature/Introduction/Propagation/Integrals.lean).
Only the requested intrinsic order is used. Neither this argument
nor the low estimate constructs a development.
