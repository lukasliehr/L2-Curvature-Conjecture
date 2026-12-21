# Parabolic estimates on the plane

## Orders, products and substitution

[The Fourier conventions](../Curvature/Parabolic/Fourier.lean)
keep the real subspace of each complex order and the full
Euclidean length of each list. The [product bounds](../Curvature/Sobolev/Product.lean)
use the squared one-letter identity for the Sobolev norm.
The identity letter differentiates neither factor and occurs
once. The coarse recurrence gives a factor of two at each
step. Keeping the undifferentiated first factor in the supremum
norm gives the successive coefficients 1, 3, 7 and 15 on the
remaining terms. This is the proof in [Part 1](../../part01.tex#L6122-L6158).

[The mixed seminorm](../Curvature/Parabolic/Composition/Gamma.lean)
counts multi-indices once and bounds every ordered derivative
word. In the [compact estimates](../Curvature/Parabolic/Composition/Compact.lean)
the value needs four derivatives and the difference needs five.
For large spatial argument subtract the fixed exterior value
before taking an inhomogeneous norm. [Completion](../Curvature/Parabolic/Composition/Static.lean)
and bounded evaluation identify the limit at every spatial
point. For [smoothness](../Curvature/Parabolic/Composition/Derivative.lean)
the candidate differential has continuous rows in the Sobolev
norm. Integrating along a segment and evaluating pointwise
identifies this differential in the Banach space. The
[coefficient bounds](../Curvature/Parabolic/Coefficients.lean)
omit any restriction with a zero denominator when choosing
the contraction time.

## Time and order compatibility

An [energy triple](../Curvature/Parabolic/EnergySpace/Basic.lean)
has a continuous path of order s+1 on the closed interval.
The order-s+2 lift and order-s velocity are Bochner classes
on the open interval. The lift agrees with the path almost
everywhere at the lower order. The primitive identity holds
at every time. [Translation](../Curvature/Parabolic/Translation.lean)
acts on all three fields by the same spatial shift. Smoothness
in the shift requires the corresponding extra spatial orders.

[The projection model](../Curvature/Parabolic/HeatInverse/Model.lean)
uses the negative Laplacian for the unshifted heat equation.
Its two norm identities separate the trace estimate from the
lift estimate. The bounded projected equation can use a continuous
primitive of the forcing even when the latter has no continuous
representative. The required inverse bound is 9 on the duration
range of [Corollary 20.6](../../part04.tex#L5364-L5491).
