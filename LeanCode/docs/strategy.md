# The small slab and its connection arrays

[Definition 36.2](../../part07.tex#L2359-L2657) fixes the slab, the frame and
all norms for Parts 7 and 15 to 19. The Lean version starts in
[Strategy/Slab](../Curvature/Strategy/Slab.lean).

## The slab

`Strategy.Slab` holds a maximal vacuum slab with clock in `[0, τ]`, its
leaf charts and one smooth orthonormal frame with `e₀ = T`. All other
fields of the definition are derived. The product structure `[0, τ] × Σ₀`
comes from the flow of `nT` and is a theorem.

Arrays are indexed by frame slots. Lengths are Euclidean square sums and
mixed norms are suprema or integrals in time of `eLpNorm` on the leaves,
with values in the extended nonnegative reals. A schematic product is
any combination with coefficients bounded by one fixed constant, and
`schematic_le` is the only estimate that later entries need for it.

## The smallness hypothesis

`Strategy.Small` contains the inequalities of the definition. The potential of
the frame near the initial leaf is asked for on some prefix `[0, s]`
with `s > 0`. This is the weakest reading of "near the cap" and is
stable under restriction to a shorter slab.

`Small.restrict` proves that every hypothesis survives restriction with
the same constants. The proof transports each field through the
inclusion of the shorter slab, using that weak derivatives, initial data
and the leafwise inverse are natural under isometries. `Extension`
records a longer small slab together with the isometry onto its prefix.
The bootstrap argument needs these two facts and no further property of
the hypothesis.

## Source lists for the connection equations

The differentiated equations of [Section 37](../../part07.tex#L5001) need
finite lists of source terms chosen before the setting. [The frame algebra](../Curvature/Connection/Equations/Frame.lean)
contains the commutation rules of an adapted frame over any commutative
algebra. The identities are proved there once. The lists are read off in
a [universal vacuum frame](../Curvature/Connection/Classes/Uniform.lean)
with formal entries, and every setting is an image of it. This gives the
order of quantifiers of the TeX without bounding the length of the
lists by hand. For the potential A₀ the lists are counted, since the
statement gives the number 810.

## Slabs with a phase

`PhaseSlab.Setting` and `Buffer.BufferSlab` extend the slabs with a
positive phase from [AngularGeometry](../Curvature/Optical/AngularGeometry/Phase.lean).
Tensors on the screen are multilinear maps on the slice vectors that
vanish on the normal. The connection of the screen is the projection of
the ambient one, and [the projection lemma](../Curvature/Optical/AngularGeometry/OpticalCutConnection.lean)
identifies it with the Levi-Civita connection of each cut, including the
cuts in the time caps.
