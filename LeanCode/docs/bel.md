# Bel–Robinson tensor and closed cuts

## Frame and sign

The [metric volume](../Curvature/Bel/Conventions/Fibre.lean) depends on
the positive ray of alternating forms. Its definition in a positive
basis is independent of the basis. Time orientation is separate.
[The contraction](../Curvature/Bel/Q/Contraction.lean) permutes before
raising to retain the ordered free slots. In the adapted frame compute
the two placements of the time slots [independently](../Curvature/Bel/QComponents.lean).
The [Maxwell identity](../Curvature/Bel/Maxwell.lean) gives pair
symmetries. [Polarization](../Curvature/Bel/Algebra.lean) gives total
symmetry. The null formula [in the observer metric](../Curvature/Bel/NullFlux.lean)
inserts the outgoing vector in the final slot. Every alternating
pair has two ordered representatives. The square sum is four times
the flux. No incoming alpha term occurs.

## Closed comparison domains

A [coordinate cut](../Curvature/Bel/Cuts/Data.lean) uses finitely
many continuous inequalities. Each defining function needs a smooth
open domain around its nonpositive set. For the
[cutoff identity](../Curvature/Bel/Cuts/Identity.lean), derivatives
of the one-sided profiles are supported in the nonpositive strips.
The compact auxiliary cutoff stops contributing to the derivative
once those strips are narrow enough. The selected faces use squared
widths. In [one chart](../Curvature/Bel/Cuts/ChartLimit.lean) the
limit is an equality on a selected face. On other faces only the
upper bound is needed. This is why the
[divergence inequality](../Curvature/Bel/Cuts/ClosedDivergence.lean)
requires null intersections only between distinct selected faces.

On the [input face](../Curvature/Bel/GraphInput.lean), projection
of the restricted coordinate measure gives ordinary spatial volume.
On the prescribed graph, the restriction of the defining function
has zero differential almost everywhere on the common set. The spatial
Jacobian formula then converts its induced volume to the same spatial
integral. This identifies the flux even for a common set of empty
interior. See the [revised proof](../../part04.tex#L4376-L4441).
The [other faces](../Curvature/Bel/OtherTraces.lean) use both clock
signs and an optional optical restriction. [The balance](../Curvature/Bel/Balance.lean)
is stated before any specialization to a vacuum curvature current.
