import Curvature.Aggregation.SpectralSum.Complexified
import Curvature.Aggregation.SpectralSum.SlabField

/-!
# The length of the Cartesian spatial derivative

For Lemmas `opt:physical`, `st:fd147-1:tensor-annuli` and `st:fd147-1:localized-pairing`. The number
`|D_xf| = (∑_i|∂_if|²)^{1/2}` for a complex function on the slab, and the measure `dt dx`.
-/

open MeasureTheory Set
noncomputable section

namespace Curvature.Aggregation.SpectralSum

open Angular (Space)

/-- `|D_xf| = (∑_i|∂_if|²)^{1/2}` in the Cartesian labels of the slices. -/
def cartSlope (f : ℝ × Space → ℂ) (x : ℝ × Space) : ℝ := √(∑ i, ‖spaceD f x (unitVec i)‖ ^ 2)

/-- The measure `dt dx` on `[0,S] × ℝ³`. -/
def slabMeasure (S : ℝ) : Measure (ℝ × Space) := (volume.restrict (Icc 0 S)).prod volume

theorem cartSlope_nonneg (f : ℝ × Space → ℂ) (x : ℝ × Space) : 0 ≤ cartSlope f x :=
  Real.sqrt_nonneg _

theorem cartSlope_sq (f : ℝ × Space → ℂ) (x : ℝ × Space) :
    cartSlope f x ^ 2 = ∑ i, ‖spaceD f x (unitVec i)‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Curvature.Aggregation.SpectralSum
