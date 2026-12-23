import Curvature.ProductSlab.Basic
import Curvature.Strategy.Framed.Setting

/-!
# Framed data as a normal product with labelled faces

The data of `st:fm154-4:normal-data` have all geometric fields of the normal product of
`st:fd156-1:product`: the metric `-n²dt² + g(t)` on `[0,s] × ℝ³`, the adapted maximal vacuum
Coulomb frame, and the metrics and volumes of the slices.
-/

open MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Angular (Space)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

namespace Framed

variable {s : ℝ} (B : Framed s)

/-- The metric induced on a slice of the manifold is the coefficient `g(t)`. -/
theorem slice_metric (r : B.times) (x v w : Space) :
    inducedField S₃ A (slice r) B.field x v w = B.g ((r:ℝ),x) v w := by
  rw [inducedField_apply,SlabMetric.field_apply]
  have h (u : Space) : dι (slice r x) (mfderiv S₃ A (slice r) x u) = ((0:ℝ),u) :=
    slice_deriv r x u
  rw [h,h,SlabMetric.metric_apply]
  simp only [mul_zero,zero_add]
  rfl

/-- The metric of the manifold is `-n²dt² + g(t)` with the lapse of the time function. -/
theorem field_form (q : B.times × Space) (u v : TangentSpace A q) : B.field q u v =
    -(lapse A B.field (cutClock B.times) q) ^ 2 * (dι q u).1 * (dι q v).1 +
      inducedField S₃ A (slice q.1) B.field q.2 (dι q u).2 (dι q v).2 := by
  rw [B.slice_metric,B.slabMetric.lapse_eq,SlabMetric.field_apply]
  exact SlabMetric.metric_apply _ _ _ _

end Framed

namespace NormalData

variable {s m : ℝ} (D : NormalData s m)

/-- The normal product of Part 16 given by the data. -/
def product : ProductSlab.Framed s where
  pos := D.length
  le_one := D.time
  G := D.field
  frame := D.setting
  product := D.field_form
  vacuum := D.setting_vacuum
  coulomb := D.setting_coulomb

/-- The slice metrics are the coefficients `g(t)`. -/
theorem product_metric (r : D.times) : D.product.g r = D.leafMetric r := by
  funext x
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => D.slice_metric r x v w

/-- The slice volumes are the leaf measures. -/
theorem product_measure (r : D.times) : D.product.μ r = D.leaf r := by
  have he {u v : BilinearField S₃ Space} (hu : IsRiemannian S₃ u) (hv : IsRiemannian S₃ v)
      (h : u = v) : hu.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) =
        hv.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) := by subst v; rfl
  exact (he (D.product.riemannian r) (D.leaf_riemannian r.property) (D.product_metric r)).trans
    (D.leaf_volume r.property).symm

end NormalData
end Curvature.Optical.Lapse
