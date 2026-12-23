# The small slab and its connection arrays

[Definition 36.2](../../Blueprint/part07.tex#L2359-L2657) fixes the slab, the frame and
all norms for Parts 7 and 15 to 19. The Lean version starts in
[Strategy/Slab](../Curvature/Strategy/Slab.lean).

## The slab

`Strategy.Slab` holds a maximal vacuum slab with clock in `[0, τ]`, its
leaf charts and one smooth orthonormal frame with `e₀ = T`. All other
fields of the definition are derived. The product structure `[0, τ] × Σ₀`
comes from the flow of `nT` and is a theorem.

Arrays are indexed by frame slots. Lengths are Euclidean square sums and
mixed norms are suprema or integrals in time of `eLpNorm` on the leaves,
with values in the extended nonnegative reals. A schematic product is
any combination with coefficients bounded by one fixed constant, and
`schematic_le` is the only estimate that later statements need for it.

## The smallness hypothesis

`Strategy.Small` contains the inequalities of the definition. The potential of
the frame near the initial leaf is asked for on some prefix `[0, s]`
with `s > 0`. This is the weakest reading of "near the cap" and is
stable under restriction to a shorter slab.

`Small.restrict` proves that every hypothesis survives restriction with
the same constants. The proof transports each field through the
inclusion of the shorter slab, using that weak derivatives, initial data
and the leafwise inverse are natural under isometries. `Extension`
records a longer small slab together with the isometry onto its prefix.
The bootstrap argument needs these two facts and no further property of
the hypothesis.

## Source lists for the connection equations

The differentiated equations of [Section 37](../../Blueprint/part07.tex#L5001) need
finite lists of source terms chosen before the setting. [The frame algebra](../Curvature/Connection/Equations/Frame.lean)
contains the commutation rules of an adapted frame over any commutative
algebra. The identities are proved there once. The lists are read off in
a [universal vacuum frame](../Curvature/Connection/Classes/Uniform.lean)
with formal entries, and every setting is an image of it. This gives the
order of quantifiers of the TeX without bounding the length of the
lists by hand. For the potential A₀ the lists are counted, since the
statement gives the number 810.

## Slabs with a phase

`PhaseSlab.Setting` and `Buffer.BufferSlab` extend the slabs with a
positive phase from [AngularGeometry](../Curvature/Optical/AngularGeometry/Phase.lean).
Tensors on the screen are multilinear maps on the slice vectors that
vanish on the normal. The connection of the screen is the projection of
the ambient one, and [the projection lemma](../Curvature/Optical/AngularGeometry/OpticalCutConnection.lean)
identifies it with the Levi-Civita connection of each cut, including the
cuts in the time caps.

## The bootstrap quantities

[Definition 36.4](../Curvature/Strategy/Bootstrap/Assumptions.lean) lists the labels
(B1)–(B13) together with (B8′) and (B13′). `Slab.quantity` assigns to each label an extended
nonnegative number, so an infinite norm needs no convention. The flux,
the angular derivative and the energies enter through a record `Tests`
of suprema over faces and leaf test functions. The two conventions of
the TeX are the two instances: `broadTests` runs over all weakly regular
null faces, `fixedTests` over the levels of a fixed family of signed
phases. A `Convention` gives such a record for each prefix, and the
assumptions compare the quantity of the restricted slab with the bound.
`Φ_b1` to `Φ_b11` express these values by norms on the full slab over
the open interval `(0,s)`, which is the form used by the continuity
argument. Dual norms are suprema over a countable dense set of tests,
hence lower semicontinuous in time.

## Framed normal products

[`Lapse.Framed`](../Curvature/Optical/Lapse/Framed.lean) is a smooth metric
`-n²dt² + g` on `[0,s] × ℝ³` with an adapted orthonormal frame and no
bounds. The leaf formulas of [Lapse/Leaf](../Curvature/Optical/Lapse/Leaf/Entries.lean)
hold for each such product. The provisional data of 1,473 add their
bounds to it. `Framed.LeafBound` contains exactly the input of the leaf
estimates, namely comparability and three norms on one leaf.

[Lapse/Labels](../Curvature/Optical/Lapse/Labels/Frame.lean) pulls the metric,
frame and connection of a slab with a global normal product back to
these coordinates. The differential `push` of the product map carries
the coordinate connection to the connection of the slab at all points,
including the caps. It is stated with the derivative within the closed
slab, so no extension of the slab is needed.

[`ProductSlab.Framed`](../Curvature/ProductSlab/Basic.lean) is the version for Part 16
with a phase for each sign and direction. It has no completeness
hypothesis and is therefore not a `MaximalSlab`. Windows are restricted
by pullback, so all arrays are the original functions.

## Framed data of the small slab

[`NormalData s m`](../Curvature/Strategy/Framed/Basic.lean) is a framed product on
`[0,s] × ℝ³`, `s ≤ 1`, with a maximal vacuum metric, a Coulomb frame and
the bounds of the curvature and the connection arrays by `m`. [`Slab.framed`](../Curvature/Strategy/Framed/Slab.lean)
gives it for a slab with a global normal product. Every estimate after
1,773 is stated for `NormalData`, so it applies to the slab of the
bootstrap and to its restrictions without a change of coordinates in the
proof. `Bootstrap.normalData` and `Corrected.normalData` are the two uses.

[`SlabMetric`](../Curvature/Geometry/SlabMetric/Basic.lean) contains the calculus of
the metrics `-n²dt² + h` on `J × ℝ³` for a general time domain, in
particular the connection setting and the curvature.

[The lapse estimates](../Curvature/Strategy/Framed/Estimates/Critical.lean) of
1,811–1,933 fix their constants before the data. `NormBound` collects the
rules for sums and products of functions with real norm bounds, and
`vacuum_budget` gives the bounds of the Ricci tensor, the second form
and the connection on every leaf. The final estimate also contains the
mixed norms on all shorter intervals `[0,r]`.

## Normal graphs

[Strategy/NormalGraph](../Curvature/Strategy/NormalGraph/Geometry.lean) treats the
leaves of a maximal slab as images of the labels. `label_level` says that
the label map at a fixed time is a level of the connection setting.
[The distortion](../Curvature/Strategy/NormalGraph/Distortion.lean) of the metric in
the labels is the integral of the second form over time, and
`metric_comparison` gives the bounds for the metric. The second form and
its Levi-Civita derivative in the labels are exact pullbacks of the leaf
fields. `derivative_le` bounds the derivative by the connection array and
its square, and `low_norms` gives the `L²` and `L⁶` bounds. The metric
comparison enters only through the Sobolev factor.

[The graph on a prefix](../Curvature/Strategy/NormalGraph/Prefix.lean) starts
with an admissible pair below the extension threshold. The structure
`Setup` of [the extension choices](../Curvature/Extension/SelectedData.lean)
contains the strict bound for the seed, so the seed lies in the open ball
of the selection. A [collar cover](../Curvature/Strategy/NormalGraph/Collars.lean)
only gives the finiteness of the supremum of the metric derivatives. No
quantitative bound depends on it.

## Signed families and reference slabs

[`SignedFamily`](../Curvature/Strategy/SignedFamily/Basic.lean) is a family of phases
of either sign over a slab, each with a time of birth. A phase born at
r is only defined on the closed strip from r to the end. Faces, sections
and flux norms are those of the restricted strip. They are pushed forward
to the full slab. If the strip is a single leaf, the bulk measure of the
face is zero and only the section remains.

[The fixed family](../Curvature/Strategy/SignedFamily/Fixed.lean) consists of the
two phases of a small slab with births in `{0} ∪ (0,τ)`. `restrict_face`
identifies the faces of a prefix with the restriction of the face measure,
so the quantities `𝔉_s` and `𝔈_s` do not depend on whether the prefix or the
full slab is used.

[`ReferenceSlab`](../Curvature/Strategy/Reference/Setting.lean) adds an initial pair,
either the joined reference pair or the physical and auxiliary pairs of a
small cap. [The reference bootstrap](../Curvature/Strategy/Reference/Bootstrap.lean)
replaces one label by the least constant of the scalar premise and adds the
source quantity. The latter is the norm of `∂(□B)` for the smooth potential
`B` and is infinite if there is no such potential.

[The exterior of a reference slab](../Curvature/Strategy/Framed/ReferenceExterior.lean)
uses the dilated annuli of [the joined data](../Curvature/Extension/Reference/Dilated.lean).
The square sum over the annuli is stated for all finite partial sums.
[The lapse path](../Curvature/Geometry/NormalLapse/EnergyPath.lean) is lifted
from the path of its gradient in `L²`, since the gradient is a closed
embedding of the energy space.

## Provisional prefixes

[The provisional data](../Curvature/Strategy/Provisional/Data.lean) of a cap preparation use the normal product
of the development and the phases of both signs. The size of the input and the graph threshold are the
ones of the preparation. The distortion bound is a parameter of the structure and can be enlarged.
[The inputs](../Curvature/Strategy/Provisional/Inputs.lean) add the joint exterior data, which may come from any
transported pair. [A comparison](../Curvature/Strategy/Provisional/Normal.lean) of the metric with the identity makes the product
a uniform normal product. Then [its restriction](../Curvature/Strategy/Framed/Maximal/Restriction.lean) to every closed time
interval is a framed maximal slab, with complete leaves and the initial slice as a Cauchy surface.

[The broad bounds](../Curvature/Strategy/Provisional/Broad.lean) use the intrinsic norms of a face over an
initial interval. [The labels](../Curvature/Strategy/Provisional/Labels.lean) are the full graph and angular charts of
every sign and angle. Diffeomorphisms at time zero determine them at all times, and
[the transition](../Curvature/Strategy/Provisional/Transition.lean) between the two does not depend on time.
[The cap bounds](../Curvature/Strategy/Provisional/CapBounds.lean) concern an initial section with its graph metric and
its heat norms. [The transfer](../Curvature/Strategy/Provisional/CapTransfer.lean) from the prepared cap identifies the
sections of the slab with the ones of the auxiliary pair, and the constants are chosen after the
preparation and the profiles only. [The angular cap](../Curvature/Strategy/Provisional/CapAngular.lean) and
[the projections of the level sets](../Curvature/Strategy/Provisional/CapProjections.lean) have the same witnesses for every
transported datum. [The flux row](../Curvature/Strategy/Provisional/Ordinary/Flux.lean) needs no labels.

## Selected data

[`Datum`](../Curvature/Strategy/Selected/Data.lean) joins the signed cap input, the development of the normalized pair, the
reference slab with its bootstrap and the collars. The seeds of both phases are the reflected prepared seed.
[The restriction](../Curvature/Strategy/Selected/Restriction.lean) to a shorter interval is again a datum, and
[the normal graph](../Curvature/Strategy/Selected/Normal.lean) gives the uniform normal product.
[The exterior bounds](../Curvature/Strategy/Selected/Exterior.lean) come from the reference exterior with thresholds
that depend on the fixed choices only.

[The scalar inequality](../Curvature/Strategy/Selected/Scalar.lean) of the selected data follows from the bootstrap of the reference
slab, because the prefix faces are parts of its faces.

## Ordinary and sharp bounds

[The angular record](../Curvature/Strategy/Provisional/AngularData.lean) contains the optical charts of both signs with one comparison
number. It gives the signed faces of the uniform product.
[The graph labels](../Curvature/Strategy/Provisional/GraphLabels.lean) exist for every record, with a comparison constant that is chosen
before the inputs. [The ordinary bounds](../Curvature/Strategy/Provisional/Ordinary/OrdinaryBounds.lean) are a predicate of the labels and a real size.
[The sharp bounds](../Curvature/Strategy/Provisional/Ordinary/SharpBounds.lean) use a planar setting on every full graph face. Its time
derivative is fixed by `γ(D_tZ_i,Z_j) = nχ(Z_i,Z_j)` on the coordinate fields. The identity on all screen fields is
[`time_connection`](../Curvature/Strategy/Provisional/Frame.lean).

[The qualitative tails](../Curvature/Strategy/Provisional/Tails.lean) have one constant for each datum, uniform in time, sign, angle and
level. [The angular charts](../Curvature/Strategy/Provisional/AngularCharts.lean) come from the closed interval theorem for normalized
phases, so no continuation is needed. [The face records](../Curvature/Strategy/FaceRecords/Basic.lean) collect all constants of one prefix
in a structure that is fixed before the input. [The traces of a record](../Curvature/Strategy/FaceRecords/Traces.lean) follow by comparing its
face data with [the signed faces](../Curvature/Optical/SignedFaces/OpticalTraces.lean) of the uniform product.

[The comparison of the labels](../Curvature/Strategy/FaceRecords/Comparison.lean) needs only the metric at the initial time and the near
identity of the cap. The threshold depends on the constants of the record and not on the input.

[The choice of the improved records](../Curvature/Strategy/FaceRecords/Inputs.lean) is one theorem with all constants before the prefix. For the broad
estimates [the slab part](../Curvature/Strategy/FaceRecords/Broad/Slab.lean) of the inputs is taken from the record, with the size of the face in place
of the angle. [The ordinary face data](../Curvature/Strategy/Provisional/Ordinary/FaceData.lean) need 16m ≤ a only.

[The sharp prefix](../Curvature/Strategy/Provisional/Sharp.lean) is a definition, because the prefix carries its charts and frames. Every planar setting
in the graph labels has the same [parallel frame](../Curvature/Strategy/Provisional/Frame.lean), whatever its constant is.

[The broad records](../Curvature/Strategy/FaceRecords/Broad.lean) and [the first angular estimates](../Curvature/Strategy/FaceRecords/FirstAngular.lean)
have one threshold each, which depends on the constants of the records only.

[The inputs of a prefix](../Curvature/Strategy/PrefixInputs/Result.lean) are constructed from the selected datum and the exterior data. The proof first
bounds the flux and the second fundamental form, then restricts all records to a common prefix. [The reflected
records](../Curvature/Strategy/PrefixInputs/Reflection.lean) turn a decreasing phase at θ into an increasing phase at −θ.

[The rows of two data agree](../Curvature/Strategy/RowAgreement/Result.lean) on a common prefix. On the initial cap this needs the metric, the second
fundamental form and the phases, but not the lapse.

[The wave source](../Curvature/Strategy/WaveSource/Source.lean) compares the wave operator in the labels with the one of the slab once. The same
comparison gives the residual on the improvement prefix.

[The optical prefix theorem](../Curvature/Strategy/PrefixWaves/Main.lean) fixes its constants after the preparation and K₀ only. They serve every selected
datum and all later numbers. The [optical numbers](../Curvature/Strategy/PrefixWaves/Implication.lean) of the low choices are these same constants.

[The signed estimate](../Curvature/Aggregation/SignedEstimate/Theorem.lean) has one constant for both signs, both branches, all powers and every Borel
representative. [The passage to the physical input](../Curvature/Aggregation/PreparedPrefix/Buffer.lean) separates the data of a prefix from the
[angular tests](../Curvature/Aggregation/PreparedPrefix/Angular.lean), so one complete object serves every physical statement.

[The level estimate](../Curvature/Aggregation/LevelEstimate/Theorem.lean) assumes nothing about the tests outside the time interval. The
[smoothing lemma](../Curvature/Aggregation/ScalarSmoothing/Result.lean) works on one time slice and integrates afterwards.
