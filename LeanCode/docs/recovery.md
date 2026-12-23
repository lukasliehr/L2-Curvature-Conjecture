# Recovery of the connection from the potential

[The setting](../Curvature/Recovery/Setting/Bounds.lean) of Part 17 is a vacuum slab with a Coulomb frame over an interval of
length at most one. An interval of positive length has product charts through its caps. For a single time the
leaf lies in a larger manifold. The leaves are parametrizations `j s : P s → M`, so the same statements apply to
levels and to coordinate leaves.

* [Arrays and words](../Curvature/Recovery/Setting/Arrays.lean) are functions with a finite index type. Their length is the
  Euclidean one, and matrices are indexed by row and column.
* [The norms](../Curvature/Recovery/Setting/Norms.lean) take values in `[0,∞]`. The supremum over the leaves is ordinary, the
  outer norm of a mixed norm is essential. The slice norms are Borel functions of time.
* [The inputs](../Curvature/Recovery/Setting/Inputs.lean) (S), (E1), (E2) and (E3) are separate properties of a leaf.
* [The product rules](../Curvature/Recovery/Balance.lean) allow values in a normed group and empty sums.
* [The temporal vector](../Curvature/Recovery/TemporalVector.lean) and [the words of the connection](../Curvature/Recovery/WordLinear.lean) are
  finite sums with real coefficients, given as finitely supported functions on the terms.
* [The reduced equation](../Curvature/Recovery/ReducedEquation.lean) has one Laurent polynomial in the lapse for each product of its
  table. They are chosen before the slab.

[A framed product](../Curvature/Recovery/FramedProduct.lean) is such a slab with a global normal chart and a comparable metric.
[Signed radial data](../Curvature/Recovery/SignedData.lean) use a countable union of points and intervals as labels and an arbitrary
measure on the slab.

[Lists](../Curvature/Recovery/Lists/Operations.lean) of products carry a length and a coefficient bound. Sums, products and
derivatives of listed fields have lists again, computed with integer coefficients.
[The curl](../Curvature/Recovery/Lists/Expansion.lean) and the frame derivatives have the lengths and bounds of the blueprint.
A bound for one list is uniform over all entries, because the lists are fixed before the slab.

[The setting of order m](../Curvature/Recovery/Order/Slab.lean) is a closed cut of a framed slab with finite sizes.
[A spatial datum](../Curvature/Recovery/Order/SpatialData.lean) fixes its constants first, and
[the spatial norms](../Curvature/Recovery/Order/SpatialNorms.lean) hold on every leaf of the cut, both caps included.

[The temporal source](../Curvature/Recovery/Order/TimeSource.lean) and [its remainder](../Curvature/Recovery/Order/TemporalRemainder.lean) are lists as well. The
lowest gradient of the temporal part is quadratic in the size. [The endpoints](../Curvature/Recovery/Order/SpatialEndpoints.lean) take the
projections onto low and high frequencies on every leaf.

[The forcing data](../Curvature/Recovery/Datum/Definition.lean) store matrix entries, and the lowered jet of the curvature is computed from them.
Missing signed data have infinite size. [The model](../Curvature/Recovery/Datum/Model.lean) fixes the constants before the data.

[The bounds of the forcing data on a leaf](../Curvature/Recovery/Datum/Slices.lean) concern whole arrays of lowered jets, with a constant that depends
only on the type of the model. [A letter moved to the front of a word](../Curvature/Recovery/Datum/FrontLetter.lean) leaves a list of products whose
length and coefficients are explicit.

[The commutator of the wave operator with the Laplacian](../Curvature/Connection/Equations/BoxLaplacianSetting.lean) and
[the potential of the electric field](../Curvature/Connection/Equations/ElectricPotential.lean) have coefficient lists that are chosen before the
setting. The proof evaluates one identity in the product of all vacuum Coulomb frames.

[The temporal remainder](../Curvature/Recovery/Remainder/Defect.lean) is estimated by a recursion on the order. The difference between the time
derivative of a jet and the jet of the time derivative is a fixed linear map of products with two small factors, so no list of words is needed.

[The higher temporal estimates](../Curvature/Recovery/Order/TemporalUpgrade.lean) bound each leaf by one Borel function of time and integrate only this
function. Leaves where it is infinite need no argument.

[The products of short words on the caps](../Curvature/Recovery/CapProducts/ComponentProducts.lean) and
[the restart on a cap](../Curvature/Recovery/CapWords/Restart.lean) have constants that are explicit functions of the order and of the earlier bounds.

[The norms of the recovery](../Curvature/Recovery/Budgets/HilbertProduct.lean) need an inner product on the model space. The product ℝ × ℝ³ has none
in mathlib, so the slab is transferred to a Euclidean model.

[A prefix datum](../Curvature/Recovery/Budgets/Prefix.lean) is a structure over constants which are fixed before every datum. In
[the budgets](../Curvature/Recovery/Budgets/ReferenceBudgets.lean) the constant of the order m is fixed after those of the lower orders and before the
datum. The estimates hold on every closed cut of positive length.
