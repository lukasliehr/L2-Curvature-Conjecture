import Curvature.Bel.Cuts.FaceDensity.Compare
import Curvature.Bel.Cuts.FaceDensity.Partial
import Curvature.Bel.Cuts.FaceDensity.Flux

/-!
# Coordinate formula for a cut face

In `st:fd021-1:face-density` the restriction to a face chart is
the image of its absolute determinant density. Insertion against
the outward orientation multiplies this density by minus the
defining derivative of the densitized field. The latter identity
is pointwise so that the metric and field need only be given on
the actual closed face.
-/

open Filter MeasureTheory Set Matrix Module
noncomputable section

namespace Curvature.Bel.Cuts

open BoundaryAlgebra

variable {ι : Type*} [Fintype ι] {d : Data ι} {i : ι} (C : FaceChart d i)

theorem face_density :
    (d.σ i).restrict C.e.target =
      Measure.map C.X (((MeasureTheory.volume : Measure ChartSpace).restrict C.Y).withDensity
        fun y => ENNReal.ofReal |(fderiv ℝ C.e (0,y)).det|) ∧
    ∀ y ∈ C.Y, ∀ (L : ChartPoint ≃ₗ[ℝ] Dual ℝ ChartPoint)
      (o : Orientation ℝ ChartPoint Slot), (∀ u v, L u v = L v u) →
      ∀ (J : ChartPoint) (V : ChartPoint → ChartPoint),
      V (C.X y) = Real.sqrt |(LinearMap.BilinForm.toMatrix Region.basis L.toLinearMap).det| • J →
      signedDensity L o (-C.normalColumn y) J (C.tangent y) =
        -d.action i V (C.X y) * |(fderiv ℝ C.e (0,y)).det| := by
  constructor
  · simpa only [C.density_eq] using Data.sigma_restrict C
  · intro y hy L o hs J V hv
    have hx : fderiv ℝ (d.f i) (C.X y) (-C.normalColumn y) < 0 := by
      rw [map_neg,neg_lt_zero]
      exact (C.derivative hy (1,0)).symm ▸ (one_pos : (0:ℝ) < 1)
    exact C.signed_det hy L o hs _ J V hx hv

end Curvature.Bel.Cuts
