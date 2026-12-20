import Curvature.DivCurl.Notation.Geometry
import Curvature.Tensor.Derivative.Second
import Curvature.Geometry.GeometricCurvature

/-!
# Levi-Civita and div–curl conventions on a spatial slice

Definition 135.1 (`st:weighted-divcurl:notation`). The component formulas
are evaluated on the genuine tensor derivative. Its new slot precedes both
old slots of the symmetric two-tensor.
-/

open Filter Module Set
open scoped ContDiff Manifold

noncomputable section

namespace Curvature.DivCurl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)
    {p : M} {U : Set M} {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Basis ι ℝ E)

open Tensor

theorem second_derivative {r s : ℕ} {F : Tensor.Field E M r s} {X Y : TangentField E M}
    (ho : IsOpen U) (hp : p ∈ U) (hF : RegularOn c ∞ F U) (hY : SmoothOn Y U) :
    Tensor.insert 0 (Y p)
      (Tensor.insert 0 (X p) (covariantDerivative c hg.toSmoothMetric
        (covariantDerivative c hg.toSmoothMetric F) p)) =
      covAlong c hg.toSmoothMetric X (covAlong c hg.toSmoothMetric Y F) p -
      covAlong c hg.toSmoothMetric (hg.cov X Y) F p :=
  covariantDerivative_twice hg.toSmoothMetric ho hp hF X hY

def derivativeBlock (b : Frame hg p) (k : Tensor.Field E M 0 2) : ThreeArray Spatial :=
  tensorThree b.val (covariantDerivative c hg.toSmoothMetric k p)

def divBlock (b : Frame hg p) (k : Tensor.Field E M 0 2) : Spatial → ℝ :=
  divergence (derivativeBlock hg c b k)

def codazziTensor (b : Frame hg p) (k : Tensor.Field E M 0 2) : ThreeArray Spatial :=
  codazzi (derivativeBlock hg c b k)

theorem derivativeBlock_apply (b : Frame hg p) (k : Tensor.Field E M 0 2) (i j l : Spatial) :
    derivativeBlock hg c b k i j l =
      tensorBlock b.val (covAt c hg.toSmoothMetric k p (b.val i)) j l := by
  rw [← covariantDerivative_insert, tensorBlock, Matrix.of_apply, insert_basis]
  rfl

theorem codazziTensor_apply (b : Frame hg p) (k : Tensor.Field E M 0 2) (i j l : Spatial) :
    codazziTensor hg c b k i j l =
      tensorBlock b.val (covAt c hg.toSmoothMetric k p (b.val i)) j l -
      tensorBlock b.val (covAt c hg.toSmoothMetric k p (b.val j)) i l := by
  rw [codazziTensor, codazzi, derivativeBlock_apply, derivativeBlock_apply]

theorem divBlock_apply (b : Frame hg p) (k : Tensor.Field E M 0 2) (l : Spatial) :
    divBlock hg c b k l = ∑ j, tensorBlock b.val (covAt c hg.toSmoothMetric k p (b.val j)) j l := by
  simp only [divBlock, divergence, derivativeBlock_apply]

end Curvature.DivCurl
