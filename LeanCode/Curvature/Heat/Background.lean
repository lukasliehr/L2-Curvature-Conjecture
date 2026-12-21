import Curvature.Heat.OperatorBackground
import Curvature.Heat.Background.Integration
import Curvature.Heat.Background.Rules
import Curvature.Sobolev.Operators

/-!
# Background results for heat flow

Remark 22.1 (`st:heat-a:background`). The spectral assertions are in
`OperatorBackground`. For (6d)–(6e) use `Fourier.riesz_representation`,
`Parabolic.ae_stronglyMeasurable_iff_simple` and the common subsequence
in `Heat.MeasureLimits`. Item (6g) uses `Sobolev.completion_inner` and
`Sobolev.extension_of_dense_isometry`, including the zero space.
The results on the positive half-line are in `Heat.Dilation`.
-/
