# Leaf spaces for the Coulomb problem

The setting of [Definition 40.1](../../part07.tex#L10360-L10461) works on a connected complete
Riemannian three-manifold with a finite Sobolev constant. The Lean
version is in [Coulomb/Setting](../Curvature/Coulomb/Setting.lean).

## Representatives and norms

Sections are functions into the tensor bundle with a finite list of
Euclidean labels. A field is an element of $L^p$ if it is measurable in
the charts and its length has finite extended norm. All predicates
respect almost everywhere equality. This avoids a quotient of a
bundle-valued space. The norms are values of `eLpNorm`, so an infinite
norm needs no separate case.

`Coulomb.length` agrees with the [sequence norm](../Curvature/Sequence/Bundle.lean)
and in any orthonormal frame with the square sum of the components.
`Smooth.cov` is the Levi-Civita derivative with the derivative index in
the last slot. Weak derivatives are tested with compactly supported
smooth fields. A compact field on a manifold without global coordinates
only needs its components in charts.

## Exhaustions

Hypothesis (E) asks for compact sets and cutoffs indexed by real radii
at least one. `Coulomb.Exhaustion` records the four bounds with a single
constant. [For a metric on ℝ³](../Curvature/Coulomb/Exhaustion.lean)
comparable to the Euclidean one, dilations of a fixed cutoff give every
constant above an explicit threshold. The same comparison gives the
Sobolev inequality. The gradient norm in $L^3$ is invariant under
dilation, so the bound does not depend on the radius.
