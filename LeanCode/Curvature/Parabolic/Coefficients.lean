import Curvature.Parabolic.Coefficients.Slice
import Curvature.Parabolic.Coefficients.Time

/-!
# Graph coefficients and the contraction time

Definition `st:parabolic:coefficients`. The joint seminorm feeds
the spatial substitution estimate at all times in the unit interval.
The contraction time treats zero denominators by omitting those
entries, as recorded in `Coefficients.le_Tstar`.
-/
