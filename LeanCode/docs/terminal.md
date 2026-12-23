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
