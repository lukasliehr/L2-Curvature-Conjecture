# Closed forms and connection energy

## Pairings and the operator

[The analytic conventions](../Curvature/Heat/Background.lean) write the
pairing linear in the first variable as `inner 𝕜 v u`. The real continuous
calculus for a [positive contraction](../Curvature/Heat/Calculus.lean)
restricts the symbol to its real spectrum in the closed unit interval.
The order bound uses the supremum of the signed symbol. An empty
spectrum forces the identity operator to vanish.

A [closed form](../Curvature/Heat/ClosedForm.lean) has a second Hilbert
space and an injective dense linear contraction into the ambient space.
The difference of the two inner products gives the energy. The adjoint
of the inclusion gives the [resolvent into the form domain](../Curvature/Heat/Resolvent/Bounded.lean).
Composing with the inclusion gives the positive contraction on the
ambient space. The [generator](../Curvature/Heat/Resolvent/Generator.lean)
is a `LinearPMap` on its exact range. Equality with its Hilbert adjoint
includes domain equality.

## Plane and general manifold

[Plane bundles](../Curvature/Heat/Plane/Bundle.lean) have an actual real
smooth vector bundle, metric and compatible connection. Complexify each
fibre. A single Borel isometry represents all the section classes, also
at exponent infinity. The inverse metric determines an orthonormal
coframe for the derivative target. The [scalar case](../Curvature/Heat/PlaneScalar.lean)
uses the trivial line and the ordinary differential.

The [completion](../Curvature/Heat/ClosedForm/Gradient.lean) is the
closure of the test graph in the Hilbert sum of the section and form
spaces. Test density and integration by parts make its first projection
injective. To identify a [weak gradient](../Curvature/Heat/WeakGradient.lean),
pair with compact smooth sections and invert the coordinate weight in
the adjoint test. Each localized coefficient then has a scalar weak
derivative. Smooth approximation of that coefficient times a compact
test section converges in the graph norm. Cutoffs on increasing balls
recover the pair on the plane. The argument works when the section
vanishes, with no bound on the connection coefficients at infinity.

On [general manifolds](../Curvature/Heat/Hermitian.lean) the underlying
real metric supplies the measurable orthonormal frame. The complex
scalar action descends to the same almost-everywhere quotient. One-forms
are sections of the hom bundle. The sum of their fibre pairings on an
orthonormal tangent frame is independent of that frame. Integration by
parts uses a compactly supported scalar current with the connection
metric rule. The complexification construction also provides this
connection for a real input bundle, including rank zero.

The [trace on the lower cut](../Curvature/Atoms/WeakRegular.lean)
uses the range of the fourth root of the resolvent and the norm of
its unique preimage. This gives the zero trace space on the empty cut.
Both null regularity tests retain the same constant.
