import Curvature.Optical.Lapse.Pairing.Bundle
import Curvature.Optical.Lapse.Pairing.Frames
import Curvature.Optical.Lapse.Pairing.Projection
import Curvature.Optical.Lapse.Pairing.Tensor

/-!
# Metric differentiation of pairings and regularized norms

Lemma 75.5 (`st:xb-109:metric-pairings`). The metricity hypothesis
on smooth local sections gives `metric_of_smooth`, then `metric_pairing`,
`length_derivative` and `regularized`. For one-sided derivatives use
`pairing_curve`. The construction `project` has the Gram identities
`Positive.project_pair`, `Positive.project_eq` and `Positive.agree`.
Compatibility follows from `Positive.projected_pair` and smoothness
from `project_smooth`. The Kronecker and dual frame rules are
`MetricFrame.tensor`, `MetricFrame.dual` and `MetricFrame.pairing`.
-/
