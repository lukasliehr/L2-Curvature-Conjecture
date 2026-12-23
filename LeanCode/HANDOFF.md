# Formalization handoff

For an account switch, use the [session prompt](RESUME.md) and
[coordinator instructions](../AGENTS.md#continuing-the-lean-4-formalization).
The new account uses its own weekly meter. On Xeonhetzner open
`/home/lukas/L2C-Lean-Astra-V2` and use the [Worldstream build commands](WORLDSTREAM.md).
Worldstream retains the compiled imports and kernel replay cache.

The integrated Worldstream build covers 11,990 modules and 232,555
indexed declarations. The ledger records all 2,533 labels as
complete (100%), none partial and none open. The full kernel replay
of all modules and both showcase files passed on 23 December 2026.
Both theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
Concurrent named module builds can share a Worldstream upload and Lake
process. See the [batching notes](WORLDSTREAM.md#work-from-leancode-on-xeonhetzner).
Both main theorems are proved. [main_theorem](Curvature/Final/Continuation/MainResult.lean) in the namespace
`Curvature.Final` is `thm:main`, [given_development](Curvature/Final/Continuation/GivenResult.lean) is
`thm:given-development`. The second module imports neither the assembly
nor the first theorem. See [the build instructions](README.md) for
reproduction. All paths below are relative to `LeanCode/` unless stated otherwise.

## First builds on the next account

The [Worldstream wrapper](scripts/worldstream.py) already uses the faster
path. No setup, cache refresh or root rebuild is needed. From `LeanCode/`
run the startup checks below, then build each changed module by name.
Use `python3 scripts/worldstream.py timings` locally to see recent waits,
sync costs and slow Lean modules. [The measurements](WORLDSTREAM.md#build-turnaround)
show about 1.6× faster scratch elaboration turnaround and 2.0× faster
cached builds with a warm connection. Measure progress per allowance
separately using the verified count and the active account's weekly meter.

The formalization is complete. All scheduled entries are verified, both statements
for readers are proved from the library and checked, and the full kernel replay has passed.

* **Statement.** [Showcase.lean](Showcase.lean) imports only mathlib and states both theorems with all
  definitions that mathlib does not have. The proofs are `sorry` there. See [the notes](docs/showcase.md).
  [Statement.lean](Curvature/Showcase/Statement.lean) has the same definitions in the namespace
  `Curvature.Showcase` and must agree with it literally.
* **Bridge.** [Interface.lean](Curvature/Showcase/Interface.lean) says when a development of the showcase and a development
  of the library have the same fields. The directories in `Curvature/Showcase/` compare
  the coordinate formulas, the initial data, the curvature of the spacetime,
  the leaves, the causal curves and the ends, construct a development of the
  library from the fields and derive the two statements.
* **Proofs.** [Showcase_WithProofs.lean](Showcase_WithProofs.lean) has the same text as `Showcase.lean` with the proofs
  from the library. [Compare.lean](scripts/Compare.lean) compares the two files and collects the axioms.
* **Checks.** The statement was compared with the published theorem and with the text
  several times, twice by an independent reviewer (Astra 6.3, Max). [The example](Curvature/Showcase/Example.lean) computes the definitions
  in flat space. `python3 scripts/formulas.py` tests the coordinate formulas outside Lean.
* **Replay.** `python3 scripts/worldstream.py check` repeats the full kernel replay, which includes
  both showcase files. Run it again after every change of a Lean file.

The completed parts and their entry points are the following. The last ones come first.

* The [common preparation](Curvature/Preparation/Common/Result.lean) is 2,523. Its choices are 2,513–2,515 and 2,517–2,521 in
  `Curvature/Preparation/`. The [recovery up to the closed time](Curvature/Final/Continuation/Result.lean) is 2,527, the
  [assembly](Curvature/Final/Continuation/MainResult.lean) 2,528.
* The [terminal theorem](Curvature/Terminal/UnitBounds/Result.lean) is 2,512. It uses the [Cartan bounds of an export](Curvature/LowReference/ExportTransfer/Result.lean)
  2,509, the [labels](Curvature/LowReference/LabelTransport/Result.lean) 2,510 and the [geometry](Curvature/LowReference/ExportGeometry/Result.lean) 2,511, the
  [remainder on a window](Curvature/Cartan/Remainder/Window.lean) 2,507 and the [unit system](Curvature/Terminal/UnitSystem/InitialSizes.lean) 2,501 and 2,502.
* The [crossing lemma](Curvature/Terminal/ReferenceCrossing/Result.lean) is 2,493, the [unit interval](Curvature/Terminal/ReferenceCrossing/Unit.lean) 2,494. The
  [normal labels](Curvature/LowReference/NormalLabels/Result.lean) 2,482, the [signed input](Curvature/LowReference/SignedInput/Result.lean) 2,483 and the
  [budgets](Curvature/LowReference/UnitBudgets/Result.lean) 2,490 supply them.
* The [physical error](Curvature/Aggregation/AssembledError/PhysicalError.lean) is 2,133, its [form on a normalized prefix](Curvature/LowReference/Errors/Theorem.lean) 2,134.
  The [signed estimate](Curvature/Aggregation/SignedEstimate/Theorem.lean) 2,118, the [level estimate](Curvature/Aggregation/LevelEstimate/Theorem.lean) 2,119, the
  [annuli](Curvature/Aggregation/SpectralSum/TensorAnnuli.lean) 2,126, the [smoothing](Curvature/Aggregation/ScalarSmoothing/Result.lean) 2,127 and the
  [localized sum](Curvature/Aggregation/SpectralSum/LocalizedPairing.lean) 2,128 lead to it.
* The [prepared prefix](Curvature/Aggregation/PrefixVerification/Verification.lean) is 2,055, with 2,048 and 2,051–2,054 in `Curvature/Aggregation/`.

1. The [prefix data](Curvature/Aggregation/PrefixData/Magnitudes.lean) have 2,037–2,040, 2,044, 2,046 and 2,050, the
   [optical charts](Curvature/Aggregation/PrefixOptics/Charts.lean) 2,041, the [angular input](Curvature/Aggregation/PrefixAngular/Main.lean) 2,042, 2,043 and 2,049, the
   [heat construction on the cut](Curvature/Aggregation/PrefixHeat/CutHeat.lean) 2,045 and 2,047, the
   [signed caps](Curvature/Aggregation/CapInputs/ScalarData.lean) 2,007, 2,019–2,023 and 2,059 and the
   [angular products](Curvature/Aggregation/AngularProducts/Field.lean) 2,030. See [the notes](docs/geometry.md#fixed-cap-products).
2. The [path limits](Curvature/ProductSlab/Completed/Completion.lean) of Part 16 have the
   [traces on the levels](Curvature/ProductSlab/Completed/FaceLimit.lean) 1,838. The
   [fixed-face data](Curvature/Strichartz/FixedFace/Data.lean) 1,820, 1,822 and 1,823 give the common chart 1,839. The
   [scalar waves](Curvature/ProductSlab/Evolution/Operators.lean) 1,981 are complete with traces, cones and evolution operators.
   The [cap traces](Curvature/ProductSlab/Completed/CapTrace/Selected.lean) 1,790 and the bounds 1,982 and 1,983 are complete. The
   [cap graph on the prefix](Curvature/LowReference/CoreData/Core.lean) with its bands is 2,322.
   The [atoms](Curvature/ProductSlab/Atoms/Represented.lean) and [radial caps](Curvature/ProductSlab/RadialCap/Result.lean) complete 2,217–2,242
   and 2,267, with the [fixed regions](Curvature/ProductSlab/Regions/Currents.lean) 1,948 and the
   [cap series](Curvature/ProductSlab/CapSeries/Result.lean) 2,268 and 2,269, and the [transfer of short waves](Curvature/ProductSlab/WaveTransfer/Result.lean)
   2,270 and 2,283–2,286. The [low potential](Curvature/Optical/Lapse/Potential/Remainder.lean) has 2,288, 2,289 and 2,291.
   See [the notes](docs/geometry.md#limits-of-smooth-waves).
3. The [provisional prefixes](Curvature/Strategy/Provisional/Frame.lean) have 1,857–1,893, the
   [angular charts](Curvature/Strategy/Provisional/AngularCharts/Ordinary.lean) 1,958 and 1,959, the
   [face records](Curvature/Strategy/FaceRecords/FirstAngular.lean) 1,912, 1,913, 1,956 and 1,961–1,963, the
   [inputs of a prefix](Curvature/Strategy/PrefixInputs/Result.lean) 1,943 and the [agreement of the rows](Curvature/Strategy/RowAgreement/Result.lean) 1,957.
   The [wave flux](Curvature/Strategy/Provisional/WaveFlux.lean) 1,949, the [wave source](Curvature/Strategy/WaveSource/Source.lean) 1,924 and the
   [scalar waves of the prefix](Curvature/Strategy/PrefixWaves/Data.lean) 1,925, 1,953, 1,984 and 1,985 follow, and
   [the optical prefix theorem](Curvature/Strategy/PrefixWaves/Main.lean) 1,986 joins them with the [bootstrap](Curvature/Strategy/Provisional/Bootstrap.lean) 1,960.
   See [the notes](docs/strategy.md#ordinary-and-sharp-bounds).
4. The [massive shear](Curvature/Optical/MassiveShear/Comparison/Inner.lean) chain 1,644–1,655 with 1,666, 1,673, 1,702, 1,703 and
   [the angular assembly](Curvature/Optical/Buffer/Assembly/Main.lean) 1,711 is complete. See [the notes](docs/massive.md#the-split-on-every-cut).
5. The [signed prefix](Curvature/Aggregation/SignedPrefix/Geometry.lean) 2,026 and the [optical faces](Curvature/FIO/Face/SourceDerivative.lean) 1,995–2,002
   and 2,029 open Parts 13 and 14, with 2,028, 2,031, the [prepared prefix](Curvature/Aggregation/Prepared/Domain.lean) 2,032–2,035 and the
   [single caps](Curvature/Aggregation/Single/Field.lean) 2,027. The [oriented adjoints](Curvature/Aggregation/OrientedGram/AdjointIdentity.lean) 2,056 and 2,060–2,068, the
   [phase calculus of two caps](Curvature/Optical/HessianProjection/PhaseAdjoint.lean) 2,058, 2,071–2,073 and 2,076–2,082, the
   [compact normal current](Curvature/Aggregation/CompactNormal/Result.lean) 2,086, 2,089 and 2,101, the [angular slots](Curvature/Aggregation/AngularSlots/SharpPair.lean) 2,083–2,096, the
   [transfer to two caps](Curvature/Aggregation/CapTransfer/Transfer.lean) 2,069, 2,070, 2,074 and 2,084, the
   [coefficient rows](Curvature/Aggregation/CoefficientBounds/GeometryRows.lean) 2,093 and 2,100, the
   [spatial current](Curvature/Aggregation/CompactSpatial/Adjoint.lean) 2,104, the [basic rows](Curvature/Aggregation/CapRows/SourceTests.lean) 2,108 and 2,110 and the
   [ordered pairs](Curvature/Aggregation/OrientedGram/CompactRemainder.lean) 2,097–2,099, 2,102, 2,103, 2,107, 2,109 and 2,111–2,116 are complete.
   The [assembled error](Curvature/Aggregation/AssembledError/Theorem.lean) has 2,125 and 2,129–2,132, the
   [physical sums](Curvature/Aggregation/SpectralSum/PhysicalOperators.lean) 2,120–2,124.
   The [alignment](Curvature/Optical/Alignment/Dispersive.lean) 1,899–1,909 and 1,918–1,923 with the slices 1,895–1,897 is complete.
6. [The Coulomb windows and restarts](Curvature/Coulomb/Restart/Gauge.lean) of
   Part 7 are complete through 2,379, with 2,184–2,215, 2,386, 2,402 and 2,407. The
   [initial chart](Curvature/Coulomb/InitialFrame/ReferenceInitial.lean) has 2,377–2,379 and 2,402.
   The [overlaps of two frames](Curvature/Coulomb/Restart/Overlap/Crossing.lean) 2,408 and 2,409 and the
   [framed windows](Curvature/Terminal/BufferWindow.lean) 2,389, 2,391 and 2,401 are complete.
   See [the notes](docs/coulomb.md#initial-coulomb-geometry).
7. The [signed faces](Curvature/Optical/SignedFaces/OpticalTraces.lean) of Part 15 have 1,755, 1,794–1,797, 1,870, 1,911 and 1,954–1,956.
   The [Hessian remainder](Curvature/Strichartz/Parametrix/Remainder/Hessian.lean) has 1,944 and 1,945 and the
   [annular derivatives](Curvature/Strichartz/Parametrix/Annular/Result.lean) 1,950.
   See [the notes](docs/geometry.md#null-faces-inside-short-null-slabs).
8. The [recovery of the connection](Curvature/Recovery/Order/TemporalInverse.lean) of Part 17 is complete through 2,469. The
   [products on the caps](Curvature/Recovery/CapProducts/ComponentProducts.lean) and the [words on the caps](Curvature/Recovery/CapWords/Restart.lean) have
   2,421–2,423 and 2,430–2,438, the [forcing data](Curvature/Recovery/Datum/ConnectionPair.lean) 2,271, 2,272 and 2,440–2,454, the
   [remainder](Curvature/Recovery/Remainder/Partition.lean) 2,460, 2,461, 2,467 and 2,468 and the
   [budgets](Curvature/Recovery/Budgets/ReferenceBudgets.lean) 2,405, 2,462–2,464 and 2,469. See [the notes](docs/recovery.md).
9. The [divergence theorems](Curvature/Measure/Coarea/SlabDivergence/Spatial.lean) 2,005,
   2,024, 2,025 and 2,057 are used in 2,056, 2,058, 2,060, 2,061 and 2,072.
   See [the notes](docs/measure.md#divergence-with-caps-and-null-transport).
10. Parts 18 to 20 have the [low-reference paths](Curvature/LowReference/CrossingCoefficients.lean) 2,259–2,264, 2,397, 2,404, 2,439 and 2,479,
    the [terminal estimates](Curvature/Terminal/FrameCover.lean) 2,330, 2,371–2,375, 2,380, 2,387, 2,388, 2,390, 2,392, 2,471, 2,472, 2,485, 2,486,
    2,489 and 2,495–2,498, the [low bounds](Curvature/LowReference/LowBounds.lean) 2,266 and 2,273–2,275, the
    [prepared input](Curvature/Terminal/PreparedDatum.lean) 2,333, 2,334 and 2,393, the [windows of the terminal data](Curvature/Terminal/WindowBounds/Ricci.lean) 2,381 and 2,398, the
    [improvement prefix](Curvature/LowReference/Prefix/WaveRecord.lean) 2,281, 2,282, 2,292–2,294, 2,297 and 2,306–2,308, the
    [connection at fixed phases](Curvature/ProductSlab/FixedConnection/Result.lean) 2,326, the [time window](Curvature/LowReference/TimeWindow/BulkTerms.lean) 2,470 and 2,474–2,476, the
    [selected products](Curvature/LowReference/Development/Basic.lean) 2,473, 2,477, 2,478, 2,480 and 2,481, the
    [choices of the numbers](Curvature/LowReference/Choices/Scales.lean) 2,406 and 2,410–2,413, the [reference buffer](Curvature/Terminal/ReferenceBuffer/Result.lean) 2,403, the
    [connection improvement](Curvature/LowReference/Improvement/Uniform.lean) 2,320 and 2,324–2,327, the [entry coefficients](Curvature/Terminal/Entry/Result.lean) 2,395, 2,396 and 2,400, the
    [short overlap](Curvature/Terminal/ShortOverlap/Result.lean) 2,487, the [Cartan remainder norms](Curvature/Cartan/Remainder/Norms.lean) 2,503–2,506, the [collar at the restart](Curvature/Terminal/Collar/Result.lean) 2,491, the
    [time records](Curvature/Coulomb/TimeRecord/Spatial.lean) 2,383 and 2,384, the [lapse step](Curvature/Recovery/LapseStep/Jets.lean) 2,382 and 2,399, and the [final assembly](Curvature/Final/Registration.lean) 2,394, 2,516, 2,518, 2,524, 2,526 and 2,529–2,532.
    See [the notes](docs/terminal.md).

## Resume in schedule order

1. Run `git status --short` and `python3 scripts/check.py --summary`.
   On Xeonhetzner run `python3 scripts/worldstream.py status` and
   build the modules being edited through the wrapper. The [ledger](ledger.tsv) maps every label to its declarations. Print its text with
   `python3 ../review/review.py unit LABEL` and `refs LABEL`. Review the
   mathematics and update TeX for substantive repairs. At checkpoints
   run `python3 scripts/worldstream.py check --checkpoint` once. The
   report records edges between mapped declarations. Finish
   with the full replay.
2. All 2,533 entries are verified. The report has 39,166 mapped rows.
   The notes below belong to the completed parts.
   * [Levels of a phase](Curvature/Atoms/Sheet/Face.lean) are null faces with
     the same measure and gradients. See [the notes](docs/geometry.md#levels-of-a-phase-as-null-faces).
   * [The connection equations](Curvature/Connection/Classes/Uniform.lean)
     fix their source lists in a universal vacuum frame before the
     setting is given. See [the notes](docs/strategy.md#source-lists-for-the-connection-equations).
   * [Quantitative ray charts](Curvature/Optical/RayChart/Result.lean)
     need the ray test on one branch and on shorter prefixes only.
   * [Short null slabs](Curvature/Optical/ShortNull.lean) keep the embedded
     leaves as data. The half norm on a leaf does not depend on the chart.
     See [the notes](docs/geometry.md#short-null-slabs-and-their-leaves).
   * [Slabs with a positive phase](Curvature/Optical/AngularGeometry/Phase.lean)
     separate the base from the phase, for angles on any manifold. The
     [transport equations](Curvature/Optical/AngularGeometry/ShearTransport.lean)
     hold up to both caps. The sign is N = −b∇u.
   * [The differentiated lapse equation](Curvature/ReferenceLapse/NormalEquation.lean)
     uses a local extension of the slab. See [the notes](docs/geometry.md#the-lapse-equation-and-its-time-derivative).
   * [The chart estimate](Curvature/Elliptic/ScalarChart/Inverse.lean) and
     [the flat sources](Curvature/Elliptic/Flat/Source.lean) fix their
     constants before the data. See [the notes](docs/sobolev.md#flat-sources-and-fixed-chart-constants).
   * [The normalized phase on a cut](Curvature/Optical/ReferenceCut/Result.lean)
     satisfies items (1) and (2) of a reference slab. No lemma relates its
     coordinate density to `Coarea.TemporalSlab.dV` yet.
   * [The cylinder](Curvature/Optical/Cylinder/Comparison.lean), its
     [closed cap graph](Curvature/Optical/Cylinder/Injective.lean) and
     [the twisted curl](Curvature/Optical/Cylinder/Twisted.lean) complete
     1,474–1,477. See [the geometry notes](docs/geometry.md#comparing-the-two-connections-on-the-cylinder).
     The [plane energies](Curvature/Optical/PlaneEnergy/Hodge.lean) cover
     1,480–1,482, 1,486 and 1,487.
   * [The Coulomb setting](Curvature/Coulomb/Setting.lean) and
     [its exhaustions](Curvature/Coulomb/Exhaustion.lean) cover 1,488
     and 1,491. See [the notes](docs/coulomb.md). For the window lemmas
     from 2,344 on use the coordinate spaces `Elliptic.X` and `Elliptic.H1`.
   * [Chart coefficients](Curvature/Elliptic/ScalarChart/Coefficients.lean)
     and [coordinate densities](Curvature/Measure/CoordinateDensity.lean)
     complete 1,489, 1,490 and 1,492–1,497.
   * [Time slabs with a phase family](Curvature/Dispersive/Phase/Basic.lean)
     and [normalized phases](Curvature/Optical/NormalizedPhase/Basic.lean)
     cover 1,510–1,524 except 1,513 and 1,523. See
     [the three structures](docs/geometry.md#phases-on-time-slabs).
   * [Normal products of maximal slabs](Curvature/Geometry/MaximalSlab/NormalProduct.lean)
     cover 1,526.
   * [Boundary optics](Curvature/Optical/BoundaryOptics/Mass.lean)
     proves the four initial identities using interior vacuum. See
     [the geometry notes](docs/geometry.md#rays-and-sections-at-the-time-caps).
     The [ray proof in Part 6](../part06.tex#L4202-L4280) now applies a
     bounded flow to a cutoff field, then removes the cutoff using
     the two exponential bounds. The variation, phase and quantitative
     callers keep the same constants. The revision passed `make`,
     `make check` and `make verify`. The page map and schedule order
     are unchanged. The updated index includes the new citations.
   * [Maximal averages](Curvature/Strichartz/Maximal.lean) and
     [fractional integration](Curvature/Strichartz/Potential.lean)
     include the weak and strong bounds. [Metric weights](Curvature/Measure/MetricWeights.lean)
     and [tensor sizes](Curvature/Reduction/Size.lean) use the actual
     geometric measures and equivalence classes.
   * [The sharp optical theorem](Curvature/Optical/Bootstrap/Sharp.lean)
     covers all durations, signs, angles and levels. The [joint bound](Curvature/Optical/Bootstrap/Joint.lean)
     first iterates on product classes. [The scalar lemma](Curvature/Optical/Bootstrap/Scalar.lean)
     keeps all five norms for the original pair. The [iteration](../part11.tex#L8136-L8156)
     and [inverse frame comparison](../part11.tex#L8393-L8417)
     passed `make`, `make check` and `make verify`. All five sharp
     callers keep the same thresholds and output types. The part map,
     schedule order and citation graph are unchanged.
   * [The two real summands](Curvature/Optical/Bootstrap/Resolvent.lean)
     share one threshold. [Torsion](Curvature/Optical/Bootstrap/Torsion.lean)
     and [shear](Curvature/Optical/Bootstrap/Shear.lean) give decompositions
     with fixed bulk operators. [The cap seed](Curvature/Optical/PreparedInitial/Seed.lean)
     includes zero size, both angular variations and the cutoff jets.
   * [The weighted ray estimate](Curvature/Optical/Bootstrap/WeakRay.lean)
     uses one translated cutoff. The [updated proof](../part11.tex#L7053-L7197)
     passed `make`, `make check` and `make verify`. Both callers keep the
     same hypotheses and bounds. The joint proof below it was also revised.
     The part map, schedule order and citations are unchanged.
   * [The incoming equation](Curvature/Optical/Bootstrap/GraphSource.lean)
     now holds through both caps, using the restricted orientation
     from the earlier scratch calculation. [The real scalar potentials](Curvature/Optical/Bootstrap/GraphPair.lean)
     retain this choice and the graph threshold. The [simplified
     increment proof](../part11.tex#L8817-L8872) keeps both endpoint
     pairings through approximation. Both callers use the same five
     bounds. The change passed `make`, `make check` and `make verify`.
     Section 79 starts one source line earlier. The part map, schedule
     order and citations are unchanged.
   * [Heat block continuity](Curvature/Optical/Bootstrap/Blocks/Continuity.lean)
     and [mixed norms](Curvature/Optical/Bootstrap/Blocks/Norms.lean)
     cover 1,419, including the weighted sequence at every time.
   * The [torsion proof](../part11.tex#L8628-L8632)
     now cites the weighted Codazzi calculation. The change passed
     `make`, `make check` and `make verify`. Only the caller counts
     at 1,347 and 1,379 changed in the schedule.
   * [Slab and singleton Fourier bounds](Curvature/Optical/Bootstrap/Fourier.lean)
     complete 1,413. [Degenerate prefixes](Curvature/Optical/Bootstrap/Degenerate.lean)
     use all levels of one branch for the incoming derivative in
     1,416. The [updated proof](../part11.tex#L8214-L8232) passed
     `make`, `make check` and `make verify`. Its caller at line 8346
     uses the same constant. The schedule and part map are unchanged.
   * [The component energy space](Curvature/Optical/Massive/EnergySpace.lean)
     gives the weak-gradient equivalence under just the slice
     bounds. The [fixed-space inverse](Curvature/Optical/Massive/FaceTraces.lean)
     and [corrected time term](Curvature/Optical/Massive/Correction.lean)
     cover 1,403 and 1,405. See [the correction notes](docs/massive.md#the-corrected-time-derivative).
     The [product proof](../part11.tex#L5911-L5923), [fixed-input
     increments](../part11.tex#L6143-L6153) and [time differentiation](../part11.tex#L6204-L6234)
     passed `make`, `make check` and `make verify`. The two callers
     keep the same bounds. The schedule and part map are unchanged.
   * [Low norms](Curvature/Optical/Bootstrap/Low.lean) and [integrated
     estimates](Curvature/Optical/Bootstrap/Integrated.lean) complete
     1,411–1,412. The [gradient defect](Curvature/Optical/Bootstrap/Defect.lean)
     and [mass row](Curvature/Optical/Bootstrap/Mass.lean) give the
     equations for 1,414–1,415, including both weak replacements.
   * The [closed graph](Curvature/Optical/Massive/Graph.lean) and
     [slice and bulk bounds](Curvature/Optical/Massive/Slice.lean)
     complete 1,396–1,400. See [the operator notes](docs/massive.md#closed-and-maximal-domains).
     The [curvature pairing](../part11.tex#L5159-L5182) now uses the
     bilinear transpose. All eleven callers keep the same estimates.
     The revision passed `make`, `make check` and `make verify`.
     The [bootstrap face](Curvature/Optical/Bootstrap/Face.lean)
     includes a separate [singleton branch](Curvature/Optical/Bootstrap/Prefix/Zero.lean).
   * [Weak curvature traces](Curvature/Optical/CutTrace.lean) cover
     both caps in 1,380. The [operator notes](docs/massive.md) cover
     1,383–1,396. The revised [array estimate](../part11.tex#L4608-L4625)
     passed `make`, `make check` and `make verify`. All nine callers
     use the existence of the bound. The schedule and part map are unchanged.
   * [The planar norms](Curvature/Optical/Planar/Norms.lean)
     cover weak derivatives, classical traces and both orders of
     integration. See [the frame notes](docs/heat.md#parallel-frames-on-the-plane).
     [The Hodge setting](Curvature/Optical/Hodge/Setting.lean)
     and its [analytic definitions](Curvature/Optical/Hodge/Analysis.lean)
     distinguish the general leaf graph from the comparable leaves
     needed for heat blocks. The [weighted Codazzi identity](Curvature/Optical/Hodge/Codazzi.lean)
     applies to either orientation of the chart.
   * [The curvature potential](Curvature/Optical/Potential.lean) uses
     actual product tests in any parallel pair. See [the geometry
     notes](docs/geometry.md#the-curvature-potential-in-a-parallel-pair).
     The revised [acceleration proof](../part10.tex#L6280-L6326)
     passed `make`, `make check` and `make verify` without changes to the
     schedule. The [cut identities](Curvature/Optical/CutIdentities.lean)
     include both caps.
   * [The varying heat calculus](Curvature/Heat/Parameter.lean) completes
     1,318. [The measurable blocks](Curvature/Sharp/Bands.lean) and
     [heat comparison](Curvature/Sharp/HeatComparison.lean) cover 1,367–1,369.
     [The product sum](Curvature/Sharp/ProductEnvelope.lean) includes
     real scalar transfer and the fourth norm bound. See [the heat notes](docs/heat.md#frame-hypotheses-and-varying-planes).
     The revised [test selection](../part05.tex#L2007-L2130) and
     [localized product](../part05.tex#L3338-L3369) passed `make`,
     `make check` and `make verify`. The latter now uses the stationary
     multiplier lemma. The order and part map are unchanged.
   * The [comparison maps](Curvature/Exterior/Column.lean) now yield
     the two exterior theorems through 1,305. The [closed-column
     agreement proof](../part10.tex#L2665-L2685) uses the first-jet
     system in the proof of the segment lemma. It passed `make`,
     `make check` and `make verify`. Four labelled units moved one
     page each, with the part map and label order unchanged.
   * [The exterior notes](docs/exterior.md) cover the round derivatives,
     ray flow, Green estimate, higher graph bounds and physical pullback.
     The changes to [the Poisson estimate](../part10.tex#L3205-L3308)
     and [the signed wave formula](../part10.tex#L4262-L4312) passed
     `make`, `make check` and `make verify`. The two batch boundaries
     at 501 and 1,285 changed. Schedule order, source ranges, the part
     map and the 14,853 direct edges are unchanged.
   * [The fixed-cylinder model](Curvature/Einstein/FixedCylinder.lean)
     and [moving fibre](Curvature/Einstein/SpatialFibre.lean) complete
     1,269 and 1,270. See [the canonical development notes](docs/einstein.md#canonical-development-on-the-fixed-cylinder).
   * [The jet rules](docs/geometry.md#spatial-jets-and-positive-normalization)
     handle entry 1,257 and the positive maps of 1,258, including
     antipodal momenta. [Normal waves and optical screens](docs/geometry.md#normal-waves-and-optical-screens)
     cover 1,259–1,267 through the two Raychaudhuri identities.
     Entry 1,268 reuses the [finite-dimensional compactness theorem](Curvature/Introduction/AtlasBackground.lean).
   * [The selected inverse](Curvature/Initial/SelectedInverse.lean)
     now includes both orders, the unscaled bounds and the flat
     formulas. See [the design notes](docs/inversion.md#the-selected-physical-inverse).
     The revisions in Parts 8 and 9 passed `make`, `make check`
     and `make verify`. The current schedule has 14,853 direct edges
     in unchanged order.

   The [inversion notes](docs/inversion.md) describe the two cap
   measures, the finite [coefficient rows](Curvature/Initial/Rows.lean),
   [profile estimates](Curvature/Initial/SmoothProfile.lean),
   [two-sided Cauchy estimates](Curvature/FIO/Coercivity.lean)
   and the [energy map](Curvature/Initial/EnergyMap.lean).
   The [revised domain calculation](../part05.tex#L7277-L7294)
   and [dyadic sum](../part09.tex#L3163-L3179) passed
   `make`, `make check` and `make verify`. The part map, source ranges
   and dependency schedule are unchanged. The two main statements and
   the pinned Lean and mathlib versions have not changed.

   See [the angular estimates](docs/initial.md#joint-angular-forcing),
   [exterior data and coarea](docs/initial.md#exterior-cap-data-and-spatial-coarea)
   and [scalar branch notes](docs/initial.md#scalar-branch-and-removal-of-the-cutoff).
   The [scalar inverse theorem](Curvature/FIO/Removal.lean) retains the
   original inverse bound and proves strong convergence.

   [The graph prefix](Curvature/Initial/PrefixLevels.lean) identifies
   the connection and Gaussian curvature in the actual horizontal
   coordinates. [The cap argument](Curvature/Initial/PrefixLevels/Caps.lean)
   only uses the phase relation on the closed prefix. See
   [the scalar commutators](docs/initial.md#scalar-commutators)
   and [the prefix notes](docs/initial.md#closed-prefix-geometry).

   [The uniform strip theorem](Curvature/Initial/Strip.lean) uses
   the [improvement witness](Curvature/Initial/SpatialImprovement.lean)
   and covers zero data separately. [The angular setting](Curvature/Initial/ForcedStrip.lean)
   records the calculus assumptions used by the two angular theorems. [The initial graph notes](docs/initial.md)
   describe both constructions, the regular level identities and
   the two distinct norm conventions for the initial data map.
   See [the common heat profile](docs/heat.md#common-heat-profiles)
   and [the interior estimate](docs/parabolic.md#interior-estimates).
   The revised [Part 4 maximum argument](../part04.tex#L7988-L8076)
   preserves the dependence of constants and thresholds for
   [the mixed derivative induction](../part04.tex#L7939-L7986) and
   [the smaller cylinder](../part10.tex#L6830-L6919). The statement,
   page ranges and dependency edges are unchanged. The revised
   manuscript passed `make`, `make check` and `make verify`.

   The [parabolic proof](docs/parabolic.md) now includes the
   heat inverse, fixed point in the energy ball, geometric restart
   and continuation. The [initial graph notes](docs/initial.md)
   describe the single annulus witness, horizontal rotations, traces
   and the order of the prefix estimates. The revisions to the
   [energy contraction](../part04.tex#L6563-L6678),
   [section integrals](../part07.tex#L3112-L3121) and
   [product trace](../part08.tex#L3909-L3985) passed
   `make`, `make check` and `make verify`. The manuscript has 2,003
   pages and 14,853 direct dependency edges. All 2,533 labels retain
   their schedule indices.

   The 806–958 milestone ends at [the common development](Curvature/Restart/Assemble.lean).
   The [fixed atlas](docs/graphs.md#common-development-on-the-fixed-atlas)
   and the [weighted end path](docs/normal.md#weighted-continuity-and-the-terminal-face)
   apply to a family with uniform atlas hypotheses. The construction from
   intrinsic data is in the [last assembly](Curvature/Final/Continuation/MainResult.lean).
   The 959–966 and 967–992 milestones establish [spectral bands](Curvature/Heat/Bands.lean)
   and [plane frame comparison](Curvature/Sharp/Frame.lean). See the
   [interpolation notes](docs/heat.md#fractional-orders-and-spectral-bands).

   The 759–799 milestone reaches [the higher choice](Curvature/Main/Prefix.lean)
   and the 800–805 milestone reaches [propagation](Curvature/Introduction/Propagation.lean).
   The latter uses one finite intrinsic order on a prescribed
   interval. Its conditional input can be supplied by the former
   for the same preparation. See the [initial jets](docs/tensors.md#initial-jets-and-spatial-products),
   [fixed-face estimates](docs/bel.md#higher-derivatives-on-a-registered-window)
   and [prefix induction](docs/registration.md#higher-estimates-and-propagation).
   The revisions to [closed-section filling](../part19.tex#L2502-L2577)
   and [the flux identity](../part19.tex#L4403-L4441) passed
   `make`, `make check` and `make verify` without changes to the
   page or dependency indexes.

   The 585–758 milestone ends at [the smooth a priori estimate](Curvature/Main/Apriori.lean).
   [The low record](Curvature/Main/LowRecord.lean) assumes a
   [preparation](Curvature/Main/Preparation.lean), which exists by the
   [common preparation](Curvature/Preparation/Common/Result.lean). See [the family construction](docs/registration.md#registered-families)
   and [the regional argument](docs/bel.md#regional-balance-and-cap-energies)
   for the roles of the two scales, the complete phase faces and
   the actual graph measure. The revised proofs of [contraction](../part18.tex#L7062-L7114)
   and [coarse distance](../part18.tex#L7817-L7841) use real column maps
   and induction on subarc lengths. The PDF and its indexes passed
   `make`, `make check` and `make verify`.

   The [closed-form proofs](docs/heat.md) cover the plane and general
   manifold constructions. The [null integration notes](docs/measure.md#null-hypersurfaces)
   describe the lapse and area factors. The [Bel–Robinson notes](docs/bel.md)
   cover the selected and unselected faces and the
   [comparison balances](Curvature/Bel/Comparison.lean). The
   [Cartan derivative conventions](docs/tensors.md#derivative-slots-through-a-boundary)
   use the full tangent space on the caps. The
   [representation](Curvature/Cartan/Represented.lean) works in the
   local Hilbert classes for each compact set.

   The 318–584 milestone ends with
   [labelled common-strip comparison](Curvature/Registration/CommonStrip.lean).
   See the [registration notes](docs/registration.md) for the role
   of both segments, the closed prefix, the restart and the last
   common time. [Shifted cuts](Curvature/Introduction/Development/Shift.lean)
   retain the prescribed labelling of the new initial leaf.
   The [observer sizes](Curvature/Introduction/Development/Observer.lean)
   include the measure and geometric norm identities. For the
   [two-order induction](Curvature/DivCurl/Recovery.lean) and
   [its application to complete leaves](Curvature/DivCurl/LeafRecovery.lean)
   see [the tensor notes](docs/tensors.md#intrinsic-recovery).
   [Exterior waves](Curvature/Einstein/EndWaves.lean) and
   [the logarithmic lapse estimate](Curvature/Green/LogLapse.lean)
   give the uniform bounds for the comparison.
   The [slab convention](../part18.tex#L8819-L8833) now uses rational
   superlevels for joint measurability. The [mixed norms](Curvature/Cartan/MixedNorms.lean)
   use one exceptional time set for every exponent.

   [Exterior cutoff estimates](Curvature/Weighted/ExteriorCutoff/Estimate.lean)
   and [small filled metrics](Curvature/Weighted/SmallFill/Fill.lean)
   use the ordered Cartesian norms. [Compact caps](Curvature/Green/CompactCaps.lean)
   allow the lower bound to start farther out. [Local chart estimates](Curvature/Sequence/ChartSobolev.lean)
   give both bounds with one numerical constant.
   [The harmonic coordinate estimates](Curvature/Harmonic/Buffered.lean)
   apply to a smooth covariant two-tensor. For the hypotheses on a
   prescribed window see [the control definition](Curvature/Introduction/Development/Controlled.lean).

   [Small graphs](Curvature/Registration/SmallGraph/Theorem.lean) now
   derives the oriented cap isometry from equality of the two fundamental
   forms. [The conclusion](Curvature/Registration/SmallGraph/Assembly.lean)
   includes the exact terminal domain, the graph estimates at both faces
   and transport of the core. For the half-space atlas, both cutoffs
   and the sign of the physical normal, see the
   [proof notes](docs/registration.md#the-small-graph-problem).

   The [bundle connection](Curvature/Sequence/Bundle.lean) includes all
   ordered derivative slots. See the [tensor notes](docs/tensors.md#derivatives-of-bundle-valued-forms).
   [Weighted inversion](Curvature/Weighted/Euclidean.lean),
   [anchored coordinates](Curvature/Weighted/Anchored.lean) and
   [the exterior order theorem](Curvature/Harmonic/Exterior/Orders.lean)
   are covered in the [weighted notes](docs/weighted.md#exterior-equations-and-coordinate-changes).
   [The integrated graph estimate](Curvature/Einstein/FluxEstimate.lean)
   and [maximal tangency](Curvature/Graph/MaximalTangency.lean) are also complete.

   The [registration field](Curvature/Registration/Scalar.lean)
   and [continuation through the lower cap](Curvature/Registration/Crossing.lean)
   are verified. Use the [registration notes](docs/registration.md)
   to distinguish the rim from the strict spatial domain.
   [Green's energy inverse](Curvature/Green/Inverse.lean) and
   [its truncation bounds](Curvature/Green/Truncation.lean) use
   [the weak differential](Curvature/Green/Weak.lean) and
   [the manifold energy space](Curvature/Green/Energy.lean).
   The [intrinsic initial sizes](Curvature/Introduction/Size.lean)
   are `MaximalData.P`, including order zero and infinite values.

   The [canonical solution](Curvature/Einstein/CanonicalSlab.lean)
   has a time and all mixed derivative constants independent of the
   chosen data. [Matching at a compact cap](Curvature/Einstein/Cap.lean)
   covers either inward sign and the product collar clause.
   The [frozen solve](../part05.tex#L9414-L9484) uses a translated
   evolution through zero. The [limit argument](../part05.tex#L9608-L9681)
   passes to a time integral for each fixed spatial point.

   The [matrix-region notes](docs/einstein.md) distinguish operator
   norms from the full Cartesian entry norms. [Local harmonic functions](Curvature/Einstein/LocalWave.lean)
   are constructed on a two-sided cylinder. The [updated argument](../part05.tex#L8517-L8582)
   uses one forward solution on the translated interval. The
   [physical slab](Curvature/Registration/Physical.lean) includes
   the clock translation. [Reversal](Curvature/Registration/Reversal.lean)
   transfers the normal and the second form.

   The [normal parametrization identities](Curvature/Geometry/Temporal/Evolution.lean)
   include both time ends. [Normalized developments](Curvature/Introduction/Development.lean)
   include the initial labels, full clock fibres, Cauchy condition,
   lapse normalization, and vacuum up to the boundary. The
   [time and level notes](docs/temporal.md) explain the regularity
   distinction and [normal product](Curvature/Geometry/NormalProduct.lean).
   The continuation proof in [Part 20](../part20.tex#L5101-L5142)
   uses one interval of existence for nearby initial states.

   [Initial data](Curvature/Introduction/Maximal.lean) include the
   vacuum constraints on the labelled carrier. The [end chart](Curvature/Introduction/End.lean)
   and [volume radius](Curvature/Introduction/VolumeRadius.lean) are
   separate. See also the [manifold energy space](Curvature/Hilbert/ManifoldEnergy.lean)
   and [measurable sections](Curvature/Hilbert/Sections.lean).

   The [uniform harmonic radius theorem](Curvature/Harmonic/RadiusTheorem.lean)
   is proved as `Curvature.Harmonic.radius_theorem`. Apply
   `radius_lower_bound` for the bound on a given manifold.
   [The corrected chart](Curvature/Harmonic/Finish/Chart.lean) uses
   the [window energy solution](Curvature/Elliptic/WindowEnergy.lean)
   and the cutoff coefficient. [The small model](Curvature/Harmonic/SmallCarrier.lean)
   makes the positive constant uniform across all carrier universes.
   See the [proof notes](docs/harmonic.md#uniform-radius).

   The [compactness theorem](Curvature/Harmonic/Compactness.lean) is
   proved at scale one. Its [Euclidean identification](Curvature/Harmonic/Compactness/Identify.lean)
   depends on the [flat chart proof](Curvature/Harmonic/Flatten.lean),
   [chains](Curvature/Harmonic/LimitChains.lean), [growth](Curvature/Harmonic/LimitGrowth.lean)
   and [transition convergence](Curvature/Harmonic/Transition.lean).
   [Spatial scaling](Curvature/Geometry/SpatialScaling.lean) includes
   extended distances, volume and the square integral. The [spacetime scaling proof](Curvature/Geometry/Scaling.lean)
   includes curvature norms, the spatial jets and the induced volume.

   See the [harmonic chart notes](docs/harmonic.md) for the new proof
   interfaces. [Lemma 17.32](Curvature/Harmonic/RicciFlatSmooth.lean)
   proves the smoothness of the original continuous weak metric.
   [Proposition 17.24](Curvature/Harmonic/FixedChart.lean) proves strong
   convergence on all smaller balls. The [sample selection](Curvature/Harmonic/SelectSamples.lean),
   [chart bounds](Curvature/Harmonic/ChartBounds.lean) and
   [simultaneous smooth limits](Curvature/Harmonic/MetricLimits.lean)
   share one family of labels with explicit thresholds. The
   [metric criterion](Curvature/Harmonic/Flat.lean) requires only the
   three properties in its statement and compact pointed balls.

   [Restriction to a component](../part03.tex#L6858-L6900) is complete.
   The [metric on an open subtype](Curvature/Harmonic/RestrictedMetric.lean)
   agrees on tangent fibres. See [distance and balls](Curvature/Harmonic/ComponentDistance.lean),
   [Ricci and volume](Curvature/Harmonic/RestrictedRicci.lean), and
   [chart transfer and radius](Curvature/Harmonic/Component.lean).
   The ball homeomorphisms are the subtype inclusions on points.
   The [global estimates in gradient norms](../part02.tex#L3585-L3718)
   are proved as [gradient_estimates](Curvature/Elliptic/GradientEstimates.lean).
   The [higher regularity induction](Curvature/Elliptic/GradientEstimates/Regular.lean)
   uses [one derivative of gain](Curvature/Elliptic/GradientEstimates/Gain.lean)
   with [Lemma 7.17](Curvature/Elliptic/QuotientEnergy/Global.lean).
   The [coefficient maxima](Curvature/Elliptic/GradientEstimates/Constants.lean)
   are the actual essential suprema of the derivative operator norms.
   In the [recurrence](Curvature/Elliptic/GradientEstimates/Count.lean)
   `constant a M (j+1)` represents C_j. The [energy identities](Curvature/Elliptic/GradientEstimates/Equation.lean)
   hold for every admissible distinguished coordinate and test.
   [Lemma 11.30](../part03.tex#L1739-L1940) is now complete. The [global
   choice of local weak Hessian](Curvature/Elliptic/DifferenceQuotient/LocalHessian.lean)
   uses [compact cutoffs and local constants](Curvature/Elliptic/DifferenceQuotient/LocalBounds.lean)
   and [gluing by test separation](Curvature/Elliptic/DifferenceQuotient/Glue.lean).
   `LocalHessian.estimate` applies to this same representative on every plateau.
   The [variable-coefficient Hessian estimate](Curvature/Elliptic/DifferenceQuotient.lean)
   is proved as `variable_interior`. It includes the full constant, ordered
   weak Hessian and Cartesian certificate on the open plateau. The
   [commutator limit](Curvature/Elliptic/DifferenceQuotient/Commutator.lean)
   uses an approximation in the restricted measure, with the
   [uniform bound](Curvature/Elliptic/DifferenceQuotient/Uniform.lean)
   and [smooth convergence](Curvature/Elliptic/DifferenceQuotient/SmoothConvergence.lean).
   The 205–317 milestone ends at the uniform harmonic radius.
   See the [chart conventions](Curvature/Harmonic/Chart.lean) and
   [restriction lemma](Curvature/Harmonic/Restriction.lean).
   The [lower ball inclusion](Curvature/Harmonic/Buffer.lean) and
   [distance estimate](Curvature/Harmonic/Distance.lean) use segments in
   a single chart. See the [revised proof](../part03.tex#L7724-L7743).
   [Weak harmonic Ricci-flat metrics](Curvature/Harmonic/WeakMetric.lean)
   use ordered weak jets with pointwise comparability. The local
   [integrability proof](Curvature/Harmonic/Integrability.lean) uses
   the bidegree certificate before imposing either equation. Use
   [pointwise estimates](Curvature/Harmonic/WeakBounds.lean) for the
   smoothness argument at 273. The samples at [entry 274](Curvature/Harmonic/Samples.lean)
   index the positive levels by n+1 and carry a proof of availability for
   each chart. The [diagonal lemma](Curvature/Harmonic/Diagonal.lean)
   handles countably many properties stable under subsequences and
   finite initial changes.

   The [single extension](Curvature/Extension/Classical.lean) completes
   milestone 122–204 as `Curvature.Extension.Classical.single_extension`. The [array convolution](Curvature/Extension/Radial/ArrayConvolution.lean)
   covers the weighted gain. The [right inverse](Curvature/Extension/Radial/RightInverse.lean),
   [residual](Curvature/Extension/Classical/Residual.lean) and
   [selection](Curvature/Extension/Classical/Low/Selection.lean) use the same
   Hilbert classes. See [the extension notes](docs/extension.md)
   for the exact norms, shell summation and the abstract selection lemma. The ball operator
   now has a [uniform estimate at every order](Curvature/Extension/Ball.lean),
   and the [free seed](Curvature/Extension/Classical/Free.lean) is verified.
   The graph closure and smoothness arguments require the same operator
   at every order. The Fourier foundation is described in
   [Sobolev notes](docs/sobolev.md) and [the library map](docs/fourier-background.md).
   The [weighted spaces](docs/weighted.md) use the closed graph of weak
   derivatives in a finite Hilbert sum. See [Products](Curvature/Calculus/Products.lean)
   for the partition formula and uniform bounds including order zero.
3. The [div–curl corollary](Curvature/DivCurl/Assembly.lean) exposes the full
   statement as `Curvature.DivCurl.MaximalVacuum.divcurl_spacetime`. See
   [mixed tensor operations](docs/tensors.md), [geometric jets](docs/geometry.md),
   [distance](docs/distance.md), [volume measures](docs/measure.md) and
   [the Weyl array calculation](docs/arrays.md). The [Part 20 proof](../part20.tex#L2731-L2857)
   now computes the divergence of the current by contraction directly.
4. The [implicit ball theorem](Curvature/Hilbert/Implicit.lean) uses
   `WithLp 1` for the quantitative estimates and the ordinary product for
   local implicit functions. Continuity identifies the closed-ball solution
   at every point. The [partition recurrence](Curvature/Hilbert/Implicit/Constants.lean)
   only uses earlier constants. The [proof in Part 2](../part02.tex#L952-L1097)
   now uses these same steps.
5. The [integrating-factor proof](Curvature/Wave/IntegratingFactor.lean)
   uses continuous induction and a single regularization parameter, as in
   [the revised Part 4](../part04.tex#L440-L490). The [linear system](Curvature/Calculus/ParameterODE.lean)
   uses exponential conjugation for the ordered series and rescaling for
   joint smoothness on the closed slab. Its [Part 7 proof](../part07.tex#L11325-L11376)
   now cites the Volterra and Neumann arguments. The revised
   [dyadic sum](../part05.tex#L6209-L6222) and [boundary estimates](../part08.tex#L857-L870)
   follow the Lean argument. All TeX edits passed
   `make`, `make check` and `make verify` without changes to the part map or
   the source ranges. Neither main statement changed.

## Shared conventions

* Use the actual real interval subtype for time and `ℝ≥0∞` for sizes.
  `firstLoss` works with a nonuniform right-hand extension and an attained
  terminal time. A singleton has no intrinsic time jet. Keep the extension
  from its parent slab. See `Geometry/CapJets.lean`.
* Use Euclidean spaces with `Fin d` coordinates. Distinguish the spacetime
  tangent fibre at a leaf point from the leaf tangent fibre. Prepend the
  newest derivative direction. Explicit components on `Fin 4` are for a
  chosen frame. Their ordinary function-space norm is not the observer norm.
* Keep measures explicit. Work with `MemLp` representatives or `Lp` classes
  as appropriate. Pass between completed and Borel measures using
  `Measure/Completion.lean`. Ordinary Bochner integration requires a complete
  target. Extend operators from a dense core before applying them to classes.
* For first-linear complex pairings reverse mathlib's two inner product
  arguments. The Sobolev weight has square `1 + 4π²‖ξ‖²`. A norm-equivalence
  result alone does not give the required normalization.

## Main statements

Keep the carrier universes arbitrary. Choose time, low bound and the entire
positive sequence of higher constants before the carriers and data. For
`thm:given-development` bound the given interval intersected with the low
time window. Assume only the single requested initial order for each higher
estimate. No extension of the interval is available. For `thm:main` require
all intrinsic initial orders and construct one solution through the closed
cap, with one compact end core and the labelled comparison. Keep the two
proof routes independent.
