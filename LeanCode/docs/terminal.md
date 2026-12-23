# Terminal estimates

[The setting](../Curvature/Terminal/Setting.lean) of Part 19 is a ball of radius 3 with a framed chart.
[The comparability](../Curvature/Terminal/Comparability.lean) of its metric includes covariant tensors of every rank.
[The interpolation](../Curvature/Terminal/Interpolation.lean) between integer orders has one constant for each m, uniform in
the radius of the ball. Words of derivatives are lists of indices.

[A framed cover](../Curvature/Terminal/FramedProducts.lean) consists of a framed product with a chart comparison.
[The copy of a development](../Curvature/Terminal/Carrier.lean) lives in any universe and carries the embedding and the
normal product along the diffeomorphism. [The window density](../Curvature/Terminal/WindowDensity.lean) states the volume of the
initial interval in Cartesian labels, also for every shorter interval.

## Low-reference windows

[The jet data](../Curvature/LowReference/JetData.lean) extend a framed slab by the collar cover and the size bounds.
The [path classes](../Curvature/LowReference/Paths.lean) C, H, B and N take values in fixed Sobolev spaces on `[s,b] × ℝ³`, and
[their calculus](../Curvature/LowReference/Calculus.lean) covers time derivatives, partial derivatives and products.

[The coefficients at a crossing](../Curvature/LowReference/CrossingCoefficients.lean) are bounded path classes on the window.
[Covers restrict and join](../Curvature/Terminal/FrameCover.lean) at a common time. The old frame is given in the labels, and the new
interval carries a frame over its own time range only. [The temporal input](../Curvature/Terminal/TemporalInput.lean) holds for the full
lowered array and needs neither maximality nor the vacuum equation.
[Conversions](../Curvature/Terminal/Conversion.lean) between coordinate and frame components are lists of products.

## Final assembly

[The choices](../Curvature/Introduction/Assembly/Choices.lean) are made before the datum. [A labelled spacetime](../Curvature/Introduction/Assembly/LabelledSpacetime.lean)
keeps its labels apart from the development, and [the comparison](../Curvature/Introduction/Assembly/Comparison.lean) of two of them is an
isometry that respects the clocks. [The core cover](../Curvature/Final/CoreCover.lean) and
[the registration](../Curvature/Final/Registration.lean) are independent of the existence proof.

[The low bounds of a reference slab](../Curvature/LowReference/LowBounds.lean) come in three groups for the products, the waves and the leaves. Callers
need only some of the groups, so each group is a separate structure.

[The prepared input](../Curvature/Terminal/PreparedInput.lean) separates the choices made before the data from the data. Its choices can be taken from the
fixed preparation of Part 15, so both parts use the same seed.

[The Ricci norm of a leaf](../Curvature/Terminal/WindowBounds/Ricci.lean) is computed in the global chart. The integrand is a finite sum of products of
paths in the window, so it is a continuous path in L¹.

[The records on the improvement prefix](../Curvature/LowReference/Prefix/WaveRecord.lean) store the trace bounds on the closed product only. The
bounds on every restriction are theorems.

[The curvature improvement](../Curvature/LowReference/Prefix/Curvature.lean) bounds leaves and faces by one balance on a region. It uses
[cutoffs in space](../Curvature/LowReference/Prefix/CurvatureBalance.lean) and Fatou's lemma where the text exhausts by compact comparison regions.

[A selected product](../Curvature/LowReference/Development/Basic.lean) belongs to numbers chosen before every prepared input. The starting frame and the
bound of the initial sum are fields of its structure.

[A short Fermi interval](../Curvature/Terminal/ShortOverlap/Result.lean) continues an old Coulomb frame when the old connection norms are below a
threshold that depends on the Sobolev constant and the Ricci bound only.

[The numbers for the normalized prefix](../Curvature/LowReference/Choices/Scales.lean) are structures in the order of the text, with a predicate
`Admissible` for the conditions. A [numerical record](../Curvature/LowReference/Choices/Numbers.lean) adds the successive choices over a fixed preparation. All
of them precede the datum, its sign and the endpoint.

[The reference buffer](../Curvature/Terminal/ReferenceBuffer/Result.lean) restricts one common product of the datum to a shorter interval. Its two numbers
precede the choices of the prepared input.

[The restart family](../Curvature/Terminal/RestartFamily/Result.lean) selects one development at each endpoint before the order of the bounds. The supremum
of the endpoints need not be attained, and no value at an endpoint is used.

[The crossing fields](../Curvature/Terminal/CrossingFields/Result.lean) extend an old frame and its phases by widths which are fixed before the old interval.

[The export of a product](../Curvature/LowReference/Export/Result.lean) keeps the spacetime and the fibres and reflects the clock. Its bulk measure is the one of
the forward clock, since both are the metric volume.

[The crossing lemma](../Curvature/Terminal/ReferenceCrossing/Result.lean) fixes the width of the extension before the endpoint and before the old product. The
[step past the unit interval](../Curvature/Terminal/ReferenceCrossing/Attain.lean) applies it once at the supremum of all lengths.

[The terminal theorem](../Curvature/Terminal/UnitBounds/Result.lean) uses one pair of provisional products for every order. The multiplier and the
threshold are chosen from the numerical record alone, before the size of the datum.

[The common preparation](../Curvature/Preparation/Common/Existence.lean) makes its choices in the order of the text. No bound of a datum, a label
manifold or a development occurs in them. [The last step](../Curvature/Preparation/Common/Result.lean) inserts the terminal theorem.

[The main theorem](../Curvature/Final/Continuation/MainResult.lean) and [the estimate on a given development](../Curvature/Final/Continuation/GivenResult.lean) are two applications of the
common preparation. The module of the second one imports neither the assembly nor the first theorem.
