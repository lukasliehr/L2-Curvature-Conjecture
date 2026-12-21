import Curvature.Bel.Region

/-!
# Coordinate current in the comparison chart

For Definitions 19.40–19.41 and `st:fd021-1:vacuum-current`, use
the negative metric dual and the trace of the covariant derivative.
-/

noncomputable section

namespace Curvature.Bel.Region

variable (R : Region)

def current (P : ChartPoint → ChartPoint →L[ℝ] ℝ) (p : ChartPoint) : ChartPoint :=
  -(R.g p).inverse (P p)

def Divergence (J : ChartPoint → ChartPoint) (p : ChartPoint) : ℝ :=
  ∑ a, basis.dualBasis a (D R.O R.g J p (basis a))

theorem current_pair {p : ChartPoint} (hp : p ∈ R.O)
    (P : ChartPoint → ChartPoint →L[ℝ] ℝ) (X : ChartPoint) :
    R.g p (R.current P p) X = -P p X := by
  rw [current,map_neg,neg_apply,(R.invertible hp).self_apply_inverse]

end Curvature.Bel.Region
