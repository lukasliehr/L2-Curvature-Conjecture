# The Riemannian distance

[Proposition 10.14](../../Blueprint/part02.tex#L7486-L7638), `st:geometry:riemannian-distance`,
is implemented in [Curvature.Geometry.Distance](../Curvature/Geometry/Distance.lean)
and its imports. The declarations use the namespace `Curvature.IsRiemannian`
unless otherwise indicated.

## Metric and component

For a smooth manifold with identity model on a finite-dimensional real
normed space `E`, start from `hg : IsRiemannian 𝓘(ℝ, E) g`.
[Basic](../Curvature/Geometry/Distance/Basic.lean) uses
[`isRiemannian_iff_bundle`](../Curvature/Geometry/MetricDefinitions/Core.lean)
to choose the smooth metric bundle. `hg.bundleMetric_inner` identifies its
inner product with `g`, and `hg.tangent_norm` gives the square-root formula.
The bundle and metrics are local instances so that two different metrics
can be used on one manifold.

* Use `hg.edist x y` on a possibly disconnected manifold.
  `hg.edist_lt_top_iff` and `hg.edist_eq_top_iff` identify the finite
  and infinite branches by connected component. `hg.isOpen_edist_lt`
  proves openness of the extended balls used at
  [Definition 121.1](../../Blueprint/part18.tex#L8182-L8248).
* When the metric is given on one component only, use
  `Curvature.componentDomain E p` and its restricted atlas. Openness
  follows independently of the metric from local connectedness of charts.
  `componentDomain_connected` and `componentDomain_smooth` supply
  connectedness and smoothness for that restricted domain.
* On a preconnected manifold, `hg.dist` takes the real value of the
  finite extended distance. `letI : MetricSpace M := hg.metric`
  gives the metric with this distance. `hg.metric_topology` proves
  equality with the original topology by reflexivity. The metric laws,
  `hg.lipschitz_dist`, `hg.isOpen_ball` and `hg.isClosed_closedBall` apply
  to every real radius. No positive lower bound on dimension is used.

## Length convention

[Speed](../Curvature/Geometry/Distance/Speed.lean) obtains continuous
one-sided velocity on each closed interval by applying the tangent map
within that interval to its unit direction. The speed is the square root
of the given quadratic form applied to that velocity. Integrability of
the ordinary speed follows by equality on the open interval and the
measure-zero endpoints.

[Paths](../Curvature/Geometry/Distance/Paths.lean) uses a real-line
representative of a continuous curve on $[0,1]$. `Admissible` records
the endpoints and each strictly increasing cut through the last index.
The one-sided continuities are proved by `Admissible.continuous_velocity`.
`cutSpeed_zero` assigns zero speed at all cuts, and `integrableOn_cutSpeed`
proves integrability on the full closed interval. `length_congr` makes the
result independent of the subdivision and all values outside the interval.

The pinned [path-length library](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/Geometry/Manifold/Riemannian/PathELength.lean)
uses a single continuously differentiable path. Each closed piece of an
admissible curve bounds the distance between its endpoints. Adding these
bounds gives `hg.edist_le_length`. In the other direction, a single smooth
path supplies the one-piece subdivision. This proves `hg.edist_eq_iInf_length`
and, with nonemptiness and finiteness established, `hg.dist_eq_iInf_length`.

## Complete components

`hg.SequentiallyComplete` uses the real Cauchy criterion for the given
distance. To obtain `hg.approximate_segments`, cut a nearly minimizing path
where the continuous distance from its starting point reaches the desired
radius. The two length inequalities and additivity control the remainder.

[Proper](../Curvature/Geometry/Distance/Proper.lean) proves the resulting
metric-space argument separately. A compact ball has a slightly larger ball
inside a compact neighbourhood. At a putative first bad radius, smaller compact
balls give finite covers at every scale. Completeness of the closed ball then
gives compactness, contradicting the extension of compact radii.
`hg.proper_of_complete` and `hg.compact_closedBall` conclude the proof.

Run `lake build Curvature.Geometry.Distance` in `LeanCode` to check this group.
