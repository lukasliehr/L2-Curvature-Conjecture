# Mixed tensors and coordinate changes

The files under [Tensor](../Curvature/Tensor/) implement
[10.11–10.12](../../part02.tex#L7257-L7413) and the slot operations of
[10.15](../../part02.tex#L7639-L7685). Fibre algebra works over a real module
with no chosen norm. Geometric applications use the actual tangent space at
the base point. All slot indices start at zero.

## Representation and tests

* [Basic](../Curvature/Tensor/Basic.lean) groups the upper and lower factors
  as two indexed tensor powers joined by `TensorProduct`. Mathlib supplies
  their product bases and the dual pairing. `components` is a linear
  equivalence with arrays, and `components_eq_evaluate` identifies the array
  entries with evaluation on dual basis elements and vectors. The empty
  tensor powers give the scalar field. A positive-rank tensor on a
  zero-dimensional vector space vanishes.
* A purely covariant field can be evaluated directly as a multilinear
  form by `covariantEquiv`. For a continuous multilinear map first use
  `toMultilinearMap`, then the inverse equivalence. There is no implicit
  conversion of the tensor power to a normed or inner product space.
* [Operations](../Curvature/Tensor/Operations.lean) and
  [Components](../Curvature/Tensor/Components.lean) verify products and
  contraction of any two slots, preserving the order of every remaining
  slot. `splitPower` moves the chosen slot to a separate tensor factor.
  `contract` evaluates the two exposed factors. The linear map exists
  before choosing a chart. The coordinates of the result use the same
  summed index in the two selected positions.
* [ChangeBasis](../Curvature/Tensor/ChangeBasis.lean) and
  [Field](../Curvature/Tensor/Field.lean) verify the Jacobian rule in every
  compatible chart of an identity-model manifold. The map `transition b c`
  sends column coordinates in the basis `b` to coordinates in `c`. It acts
  on upper slots, with the reverse change acting on lower slots. The
  componentwise `RegularOn` test is imposed on the chart target intersected
  with the inverse image of the field domain.
* [Metric](../Curvature/Tensor/Metric.lean), [Bilinear](../Curvature/Tensor/Bilinear.lean)
  and [MetricField](../Curvature/Tensor/MetricField.lean) identify the
  inverse bilinear form with a genuine tensor of type (2,0) and prove smooth
  lowering and raising for arbitrary slot positions. The two operations
  are inverses of one linear equivalence. They do not require positivity.

The metric pairings are in [MetricDefinitions/Pairing](../Curvature/Geometry/MetricDefinitions/Pairing.lean).
On a positive metric the orthonormal component norm is the square root of the
sum of all squared entries. On spacetime use the positive observer metric
to measure the ambient curvature jets, even when the base point lies on a
three-dimensional leaf. See [the chart and cap notes](geometry.md).
