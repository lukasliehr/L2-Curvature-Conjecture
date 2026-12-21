import Curvature.Registration.TiltedK.Regular.Field
import Curvature.Cartan.CurvatureSign.Local

/-!
# Observer norm of the spacetime derivative of the second form

Use the ambient tensor derivative in all three slots. With smooth
coefficients its independence of the representative follows from
`Cap.localDerivative_global`, also at either included time cap.
-/

open Module Set IsManifold Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Registration

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] {g : BilinearField I M}
    (h : IsLorentzian I g) (t : M → ℝ)
    (ha : HasChartExtensions I I (id : M → M)) (ht : ∀ p, clockSquare I g t p < 0)

def dkLength (p : M) : ℝ :=
  h.observerNorm (normal_unit (ht p))
    (Cap.localDerivative ha g (finBasis ℝ E) (extendedSecondField I h t) p)

theorem dkLength_eq (hr : Coarea.RegularTensor I (finBasis ℝ E) ∞ (extendedSecondField I h t))
    (p : M) :
    dkLength I h t ha ht p =
      h.observerNorm (normal_unit (ht p)) (Cap.derivative ha h.toSmoothMetric hr p) := by
  rw [dkLength,Cap.localDerivative_global ha h.toSmoothMetric hr]

end Curvature.Registration
