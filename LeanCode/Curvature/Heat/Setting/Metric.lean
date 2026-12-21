import Curvature.Heat.Plane.Metric
import Curvature.Geometry.EuclideanComparison
import Curvature.Measure.ChartDensity.Euclidean

/-!
# Geometry of the uniformly comparable plane

For `st:heat-b:setting`(1), the Hilbert space measure is the
metric volume of the identity chart. The global length comparison
uses the same constant as the determinant estimate.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Heat.Plane.Comparable
open Chart

variable {c : ℝ} (P : Comparable c)
local notation "I" => 𝓘(ℝ,X)

theorem distance : (∀ x y : X, (√c)⁻¹ * ‖x - y‖ ≤ P.riemannian.dist x y ∧
    P.riemannian.dist x y ≤ √c * ‖x - y‖) ∧
    P.riemannian.SequentiallyComplete ∧ @CompleteSpace X P.riemannian.metric.toUniformSpace := by
  rw [← Real.sqrt_inv]
  exact P.riemannian.metric_comparison (inv_pos.mpr P.pos)
    ((inv_le_one_of_one_le₀ P.one_le).trans P.one_le) P.bounds

theorem volume_eq : P.riemannian.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) = P.μ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let hg := P.riemannian.toSmoothMetric
  let C := hg.preferredChart b 0
  have hc : C.target = univ := by
    change (extChartAt I (0:X)).source = univ
    rw [extChartAt_model_space_eq_id]
    rfl
  have hw (y) : C.weight y = P.ρ y := by
    change metricDensity b ((MetricCoordinates.preferred I 0).form P.field y) = P.ρ y
    rw [MetricCoordinates.preferred_form _ _ _ (by rw [extChartAt_model_space_eq_id]; trivial)]
    have hi (p : X) : chartD I 0 p = ContinuousLinearMap.id ℝ X := by
      rw [chartD,extChartAt_model_space_eq_id]
      exact mfderiv_id
    have hm : gram (chartMetric I P.field 0 y) b.toBasis = P.matrix y := by
      ext i j
      rw [gram_apply,chartMetric_apply]
      simp only [hi]
      change P.g y ((ContinuousLinearMap.id ℝ X).inverse (b i))
        ((ContinuousLinearMap.id ℝ X).inverse (b j)) = _
      simp only [ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,b,
        EuclideanSpace.basisFun_apply,matrix,Matrix.of_apply,Sobolev.axis]
    rw [metricDensity,hm,abs_of_pos (P.det_pos y)]
    rfl
  ext A hA
  have hμ : (hg.volumeMeasure b).restrict C.target = C.localMeasure :=
    hg.volumeMeasure_preferred b 0
  have hx : C.invFun = id := by
    change ⇑(extChartAt I (0:X)) = id
    rw [extChartAt_model_space_eq_id]
    rfl
  change hg.volumeMeasure b A = P.μ A
  rw [DensityChart.measure_chart hμ hA (by rw [hc]; exact subset_univ _),hx,image_id,
    μ,withDensity_apply _ hA]
  simp only [hw]

theorem infinite : P.μ univ = ⊤ := by
  rw [μ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hu : (volume : Measure X) univ = ⊤ := by simp
  have hp := ENNReal.ofReal_pos.mpr (inv_pos.mpr P.pos)
  refine top_unique (le_trans ?_ (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (P.density x).1))
  rw [lintegral_const,hu,ENNReal.mul_top hp.ne']

end Curvature.Heat.Plane.Comparable
