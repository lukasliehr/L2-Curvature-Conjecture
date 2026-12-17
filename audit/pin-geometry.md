# Geometry citations against the July mathlib archive

I checked [seven replacement spans](../repairs/pin-geometry/apply.tsv)
against the source archive with root `leanprover-community-mathlib4-520045a`.
The declaration index served as a locator. The argument and hypothesis
checks below use the source text itself. Source locations are relative
to `Mathlib/`. The TeX coordinates refer to the unmodified split files.

- **S001-01:178.** `Topology/ContinuousOn` 102–108 gives
  `continuousOn_iff_continuous_restrict` for the domain subtype with
  unchanged codomain. The other occurrences in S181-03 are covered by
  the transfer edits.
- **S010-01:456–460, 469–482 and S174-01:293–294, 323–326.**
  `Geometry/Manifold/ContMDiff/Atlas` 75–81 applies to the actual
  smooth maximal atlas. Use source membership for the chart, target
  membership for its inverse and nonzero smoothness order in
  `MFDeriv/Basic` 480–482. Each composition agrees with the identity
  on a neighbourhood. The derivative equalities use the same file at
  1104–1109 and 1260–1263 and `MFDeriv/SpecificFunctions` 153–154.
  This works for arbitrary compatible charts, including charts other
  than the atlas chart selected at the point.
- **S015-01:249–267.** `Analysis/Normed/Module/Ball/RadialEquiv`
  36–44 and 58–69 gives the projections by evaluating the defining
  formula at radius one. The two projection names come from generated
  simplifications and a literal-name search alone is inconclusive.
  The subtype embedding and comap hypotheses are in
  `MeasureTheory/MeasurableSpace/Embedding` 87–90 and
  `MeasureTheory/Measure/Comap` 88–91. Under finite dimension and additive
  Haar measure, `MeasureTheory/Constructions/HaarToSphere` 84–89,
  112–126 and 139–144 supplies the angular mass, radial initial segments
  and product measure. These formulas prove finiteness and sigma-finiteness
  without relying on generated instance names.
- **S163-02:146–159.** I found no pinned declaration for the named
  Levi–Civita construction or its uniqueness wrapper. The replacement
  constructs the pointwise derivative in a chart, tests the Christoffel
  formula and proves uniqueness by the Koszul identity. Under
  `Geometry/Manifold/VectorBundle/CovariantDerivative/`, `Basic` 91–99
  and 365–368 require additivity and the product rule at differentiability
  points only. `Metric` 155–173 and `Torsion` 115–125, 143–145 give the
  two tests used. The section and tangent chart conventions are in
  `Geometry/Manifold/VectorBundle/MDifferentiable` 278–283 and
  `Geometry/Manifold/MFDeriv/Atlas` 359–375. The bracket sign follows
  from `Geometry/Manifold/VectorField/LieBracket` 67–78, 88–93,
  `VectorField/Pullback` 111–112 and `Analysis/Calculus/VectorField`
  65–66. Equality is asserted only on fields differentiable at the
  point. Smooth fields recover S010-01:2194–2226.

All seven spans are disjoint from the other change lists. The five
patched statements typeset together with the working preamble. This
was a human source and TeX check.
