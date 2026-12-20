# The extension on the ball and the constraint problem

## One operator at every order

[Ball.Operator](../Curvature/Extension/Ball/Operator.lean) defines the
reflection on a total representative. Its value depends only on the closed
unit ball. The outer sum is finite at a positive distance from the sphere.
The proof of matching uses a smooth auxiliary profile and the absolute
moments in [Ball.Moments](../Curvature/Extension/Ball/Moments.lean).
[Ball.Matching](../Curvature/Extension/Ball/Matching.lean) identifies
the jets of this one extension at the boundary. The norm bound in
[Ball](../Curvature/Extension/Ball.lean) chooses the constant before the
input and the Banach target. The operator used for arbitrary finite
Lebesgue exponents and orders up to two in Section 4 is separate.

[Classical.Free](../Curvature/Extension/Classical/Free.lean) fixes the
smallness threshold and all constants before the admissible datum. The
first input to extension is the metric perturbation. Adding the Euclidean
metric occurs after extension. The seed contains the perturbation and
the free second fundamental form. The correction need only have vanishing
Euclidean trace in its second entry. Support in the exterior must be proved
for the selected correction.

## Norms and residuals

The weight in Part 8 is one plus the Euclidean radius. Its powers are
comparable with Section 5 weights, and the proof uses them as multipliers
of the jets. No differentiation of the radius at zero occurs.
[Classical.Space](../Curvature/Extension/Classical/Space.lean) and
[Classical.Pairs](../Curvature/Extension/Classical/Pairs.lean) identify
the weighted Hilbert spaces, preserving both ordered and multi-index norms.
The input to the constraint map uses the sum of the correction and seed
norms. Each factor separately uses the Hilbert square sum.
[Classical.Coupled](../Curvature/Extension/Classical/Coupled.lean) records
the actual weak derivative and positivity domain. The local smooth
differential expression has no integrability assumption at infinity.

## Estimates needed for the right inverses

* [Reconstruction](../Curvature/Extension/Radial/Reconstruction.lean)
  separates the four-index algebra from [differentiation of the strain](../Curvature/Extension/Radial/Strain.lean).
  The vector component is distinct from the three symmetric derivative slots.
* [ShellSum](../Curvature/Extension/Radial/ShellSum.lean) bounds the
  square sum and its tails. [Shells](../Curvature/Extension/Radial/Shells.lean)
  splits and recovers extended L² integrals on disjoint shells, including
  the innermost open ball. [ShellSeries](../Curvature/Extension/Radial/ShellSeries.lean)
  controls the sum of absolute values almost everywhere.
* [Single-kernel testing](../Curvature/Extension/Radial/RightInverse/Testing.lean)
  provides the matrix testing identities for compact and weighted sources.
  [The assembled operator](../Curvature/Extension/Radial/RightInverse.lean)
  translates the cutoff before applying the same kernels at every parameter.
  Its smoothness uses operator norm. The support and inverse conclusions use
  the unshifted operator and a source vanishing on the inner ball.

## The selection argument

[Selection](../Curvature/Extension/Selection.lean) and its submodules
prove the Banach space step of Proposition 42.6. Use `select_branch`
with `Sizes`, `OperatorBounds` and `MapBounds` and the vanishing correction
derivative. The translation and seed are the parameter. The theorem
constructs one branch with all derivative estimates in the same window.
`IsBranch.at_zero_translation` restricts it to the closed seed ball and
`IsBranch.independent` compares numerical choices. The estimate for the
correction depends on the seed norm alone. The [residual map](../Curvature/Extension/Classical/Residual.lean)
supplies the linearization and the enhanced quadratic estimate. The
[concrete selection](../Curvature/Extension/Classical/Low/Selection.lean)
instantiates the argument on the weighted Hilbert classes with the fixed
transition and proves the sign rule using the actual operators.
