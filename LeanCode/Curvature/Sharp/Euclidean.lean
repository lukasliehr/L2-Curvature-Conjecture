import Curvature.Sharp.Euclidean.Energy
import Curvature.Sharp.PlaneAction
import Curvature.Sharp.Resolution

/-!
# Euclidean slab notation for real lists

Definition `st:sharp-b:notation`. The real mixed norms and primitive
are `Sharp.tx`, `Sharp.xt`, `Sharp.Q` and `Sharp.primitive`. The extended
Besov sizes are `Sharp.realBesov`, `Sharp.realP` and `Sharp.realB`.
The unblocked derivative need only lie in H⁻¹ for the definition
of `Euclidean.derivativeB`. The energy domain is exactly the three
slab L² conditions in `Euclidean.inEnergy_iff`.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal
noncomputable section

namespace Curvature.Sharp.Euclidean

open Sobolev (L2Class Hs Complexified embedL2)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every order uses the same complexified coordinate functions. -/
theorem coordinate_size (b : OrthonormalBasis ι ℝ E) {s : ℝ} (f : Hs.realSpace s 2 E) :
    ‖f‖ₑ ^ 2 = ∑ i, ‖coordinateH (complexBasis b) i s f.val‖ₑ ^ 2 :=
  coordinateH_sq (complexBasis b) f.val

/-- The order on the physical pivot is unrestricted, and its size may be infinite. -/
theorem list_size (s : ℝ) (u : L2Class 2 (EuclideanSpace ℝ ι)) :
    realSize s u ^ 2 = ∑ i, hSize s (𝓕 (component (EuclideanSpace.basisFun ι ℝ) i u) :
      L2Class 2 ℂ) ^ 2 :=
  realSize_sq _ s u

theorem list_component (u : L2Class 2 (EuclideanSpace ℝ ι)) (i : ι) :
    ⇑(component (EuclideanSpace.basisFun ι ℝ) i u) =ᵐ[volume] fun x => (u x i : ℂ) := by
  simpa only [EuclideanSpace.basisFun_repr] using component_ae (EuclideanSpace.basisFun ι ℝ) i u

end Curvature.Sharp.Euclidean
