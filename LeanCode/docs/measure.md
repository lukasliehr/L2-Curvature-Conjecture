# Measures and representatives

The measure is an explicit `Measure X` at each use. Keep coordinates, geometric
volume, and measures on a face as separate arguments. The declarations below
are in the `Curvature` namespace. The ledger records the correspondence to TeX.

## Representatives

[Part 1, Section 3](../../part01.tex#L3268) distinguishes an a.e. class from
a value at a point. Use `MemLp f p μ` to record a.e. strong measurability and
finiteness of `eLpNorm f p μ`. Use `hf.toLp f` to form the class and
`Lp.norm_toLp` to compute its real norm. The representative of a class
agrees with the given function almost everywhere. Any assertion about a
particular point, including a cap, needs its own representative or trace.

* [Holder](../Curvature/Measure/Holder.lean) proves Lemma 7.2. The hypothesis
  `p⁻¹ + q⁻¹ = r⁻¹` uses `ℝ≥0∞`, so both infinite exponents are allowed.
  The dominated estimate first bounds the extended seminorm. The product
  of finite norms gives the finite upper bound needed by `ENNReal.toReal_mono`.
* [Representative](../Curvature/Measure/Representative.lean) proves Lemmas
  19.19 and 80.9. The predicate `NullMeasurable f μ` expresses measurability
  on the completion. For a second-countable Borel target one can choose an
  originally measurable version. Separate theorems impose nonnegativity or
  a norm bound at **every** point, even when the essential bound is zero.
* [Completion](../Curvature/Measure/Completion.lean) proves the representative
  and integral claims of Lemma 4.14. For a nonseparable target the completed
  a.e. strong measurability witness supplies an a.e. separable range.
  The identity pushes the completion to the original measure, allowing
  transfer of the Bochner integral of the same selected representative.
  Use `measurePreserving_completion` for coordinate changes on both completions.
* [Substitution](../Curvature/Measure/Substitution.lean) proves Lemma 10.9.
  The inverse chart sends arbitrary null subsets to null sets. Pullback
  therefore respects a.e. equality. The nonnegative integral identity
  uses the completions of the two restricted measures and the ordinary
  derivative only on the open source.
  [GeometryBackground](../Curvature/Measure/GeometryBackground.lean)
  treats Bochner integrals on those same completions, including complex
  integrands and both directions of the integrability equivalence.

## Products, volumes and cuts

[ProductVolume](../Curvature/Measure/ProductVolume.lean) finishes Lemma 4.14.
The Euclidean factors use `EuclideanSpace ℝ (Fin n)`. In product coordinates
`(volume.restrict I).prod ν` is the measure for a time window `I` and a fixed
spatial measure `ν`. Restricting time to an empty set or a singleton gives
zero, even if `ν` is infinite. An initial atom must be supplied separately.
An a.e. identity for the product gives a section identity for almost every
time. Applying it at a designated time requires additional evidence.

[ChartDensity](../Curvature/Measure/ChartDensity.lean) implements Lemma 19.22
and Proposition 30.9. For a parametrization `X` on a Borel set `A`,
`DensityChart.localMeasure` first uses `volume.comap Subtype.val` on
the subtype `A`, applies the weight via `withDensity`, and pushes forward
by the restricted map. [Gluing](../Curvature/Measure/ChartDensity/Glue.lean)
uses a countable subcover and assigns each point to the first chart
containing it. Agreement on overlaps recovers all original chart values.

For `hg : SmoothMetric I g` the geometric measure is `hg.volumeMeasure b`,
where `b` is an orthonormal basis of the Euclidean model, for example
`EuclideanSpace.basisFun (Fin d) ℝ`. The weight is `√|det G|`.
The [basis independence theorem](../Curvature/Measure/ChartDensity/Euclidean.lean)
also verifies the exact normalization for a Euclidean metric. A
`MetricCoordinates I M` chart may be C¹. Its `paramD` acts on the entire
model vector space at every valid coordinate, including a face. Use
`hg.volumeMeasure_restrict b X` for the chart measure, and
`hg.lintegral_volumeMeasure_cover b` for a countable covering.
For a smooth embedding use [the pullback](../Curvature/Measure/ChartDensity/Embedding.lean)
in both tensor slots. Nondegeneracy of this restriction is separate
for an indefinite metric. A positive ambient metric gives it automatically.
For an [affine slice](../Curvature/Measure/ChartDensity/Slice.lean)
`hS : IsEmbeddedSlice N E S`, use `letI := hS.charted` and
`letI := hS.manifold` to install the submanifold structure on the subtype.
`hS.induced_in_slice` identifies the same pullback with the components
in the free coordinate directions.

[Divergence](../Curvature/Measure/Divergence.lean) proves the integration
by parts formula for a C¹ test and a C¹ field when only the intersection
of their supports is compact. In each chart the contraction of the
Christoffel symbols is the derivative of the logarithm of the density.
A finite smooth partition localizes the scalar test to the charts.
The [vector tensor identification](../Curvature/Tensor/Vector.lean)
computes the same divergence by contraction of the covariant derivative.

A positive a.e. measurable weight gives the same null sets by
`withDensity_absolutelyContinuous` and `withDensity_absolutelyContinuous'`.
This comparison applies to arbitrary subsets of null sets. In a transported
face chart the weight for `ν_t` is the section area density, and `ν_L` has the
additional lapse factor. Both measures charge each individual time face
with zero mass. A value of an ambient a.e. class along a fixed null
hypersurface cannot be inferred by restricting its representative.
[Coarea](../Curvature/Measure/Coarea.lean) contains the conventions in
Definition 30.6. For a complex section integral,
`Coarea.finiteSections` is the measurable set of parameters with finite
absolute integral. `Coarea.sectionIntegral` assigns zero on its complement.
The complement is null once the nonnegative disintegration is proved and
the original complex function is integrable. The general coarea identities
and face trace theorems are still open.

## Spherical surface measure

[Polar](../Curvature/Measure/Polar.lean) proves the cone and total mass
formulas, the dimension-one counting rule, and the polar pushforward
in Lemma 4.15. The source is the positive radial ray times the unit sphere.
The radial measure is `Measure.volumeIoiPow (finrank ℝ E - 1)` and the
angular measure is `(volume : Measure E).toSphere`.

[PolarJacobian](../Curvature/Measure/PolarJacobian.lean) proves that the
absolute cone determinant equals the radial power times the square root
of the Gram determinant. [PolarChart](../Curvature/Measure/PolarChart.lean)
integrates over the precise Borel preimage inside the chart domain.
[Surface](../Curvature/Measure/Surface.lean) proves uniqueness from all
regular chart formulas using two stereographic charts with antipodal poles.

The [round arc lemmas](../Curvature/Angular/Arc.lean) use the differential
of the inclusion to identify tangent vectors with vectors in the ambient
orthogonal plane. `Curvature.Angular.tangentIncl` supplies the metric for
the [inverse](../Curvature/Angular/Arc/Inverse.lean) and
[chord](../Curvature/Angular/Arc/Chords.lean) estimates. The sign of a
chosen frame plays no role in the Gram determinant.
