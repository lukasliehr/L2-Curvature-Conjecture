import Curvature.Optical.Hodge.Operators.Plane
import Curvature.Optical.Massive.Leaf.Frame

/-!
# Frame data on arbitrary smooth oriented planes

For `st:fd110-1:blocks`, the geometry is not subject to a smallness
condition or a global comparison hypothesis. The connection entries
are expressed in the global chart, and divergence uses the area measure
of the metric.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Bundle
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (basis)
open Sobolev (axis)

namespace Plane

variable (P : Plane)

local notation "I" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem det_pos (x : X) : 0 < (P.matrix x).det :=
  gram_det_positive basis (P.g x).toBilinForm (P.metric.symm x) (P.metric.positive x)

theorem density_pos (x : X) : 0 < P.J x := Real.sqrt_pos.mpr (P.det_pos x)

theorem density_smooth : ContDiff ℝ ∞ P.J := by
  refine ContDiff.sqrt ?_ (fun x => (P.det_pos x).ne')
  simp only [Matrix.det_apply',matrix,Matrix.of_apply]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact (P.smooth.clm_apply contDiff_const).clm_apply contDiff_const

instance : IsLocallyFiniteMeasure P.area :=
  IsLocallyFiniteMeasure.withDensity_ofReal P.density_smooth.continuous

theorem volume_ac : volume ≪ P.area :=
  withDensity_absolutelyContinuous' P.density_smooth.continuous.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun x => (ENNReal.ofReal_pos.mpr (P.density_pos x)).ne')

instance : P.area.IsOpenPosMeasure := P.volume_ac.isOpenPosMeasure

theorem area_metric : P.metric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) = P.area := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let hg := P.metric.toSmoothMetric
  let C := hg.preferredChart b 0
  have hc : C.target = univ := by
    change (extChartAt I (0:X)).source = univ
    rw [extChartAt_model_space_eq_id]
    rfl
  have hw (y) : C.weight y = P.J y := by
    change metricDensity b ((MetricCoordinates.preferred I 0).form (fun x => P.g x) y) = _
    rw [MetricCoordinates.preferred_form _ _ _ (by rw [extChartAt_model_space_eq_id]; trivial)]
    have hi (p : X) : chartD I 0 p = ContinuousLinearMap.id ℝ X := by
      rw [chartD,extChartAt_model_space_eq_id]
      exact mfderiv_id
    have hm : chartMetric I (fun x => P.g x) 0 y = P.g y := by
      ext v w
      rw [chartMetric_apply]
      simp only [hi]
      change P.g y ((ContinuousLinearMap.id ℝ X).inverse v)
        ((ContinuousLinearMap.id ℝ X).inverse w) = _
      rw [ContinuousLinearMap.inverse_id]
      rfl
    rw [hm]
    change √|(P.matrix y).det| = _
    rw [abs_of_pos (P.det_pos y)]
    rfl
  ext B hB
  have hμ : (hg.volumeMeasure b).restrict C.target = C.localMeasure :=
    hg.volumeMeasure_preferred b 0
  have hx : C.invFun = id := by
    change ⇑(extChartAt I (0:X)) = id
    rw [extChartAt_model_space_eq_id]
    rfl
  change hg.volumeMeasure b B = P.area B
  rw [DensityChart.measure_chart hμ hB (by rw [hc]; exact subset_univ _),hx,image_id,
    area,withDensity_apply _ hB]
  simp only [hw]

def field (i : Fin 2) : TangentField X X := fun y => P.e y i

theorem field_smooth (i : Fin 2) : ContMDiff I (I).tangent ∞ (T% (P.field i)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (P.regular i)

def omega (x v : X) (i j : Fin 2) :=
  P.g x (fderiv ℝ (fun y => P.e y j) x v +
    Chart.christoffel P.g x v (P.e x j)) (P.e x i)

private theorem coords (u : TangentField X X) (x : X) :
    Atlas.vectorCoords (chartAt X x) u = (fun y => (u y : X)) := by
  funext y
  have he := Atlas.vectorCoords_apply (chart_mem_maximalAtlas («I» := I) (n := ∞) x)
    (show y ∈ (chartAt X x).source from mem_univ _) u
  rw [Atlas.differential_apply] at he
  change _ = mfderiv I I (id : X → X) y (u y) at he
  rw [mfderiv_id] at he
  exact he

theorem omega_cov (x : X) (Z : TangentField X X) (i j : Fin 2) :
    P.omega x (Z x) i j = P.g x (P.metric.cov Z (P.field j) x) (P.e x i) := by
  have he := P.metric.cov_inChart (chart_mem_maximalAtlas («I» := I) (n := ∞) x)
    (mem_chart_source X x) ((P.field_smooth j).mdifferentiable (by simp) x) Z
  have hm : Atlas.coefficients (chartAt X x) (fun y => P.g y) = P.g :=
    Temporal.Interior.coefficients_refl _
  erw [coords,Chart.vectorDeriv,coords,coords,hm] at he
  exact congrArg (fun v => P.g x v (P.e x i)) he.symm

theorem omega_smooth (i j k : Fin 2) : ContDiff ℝ ∞ (fun x => P.omega x (P.e x i) j k) := by
  have hh := P.metric.toSmoothMetric
  have hv := hh.cov_smooth isOpen_univ (P.field_smooth i).contMDiffOn
    (P.field_smooth k).contMDiffOn
  simp_rw [show (fun x => P.omega x (P.e x i) j k) =
    (fun x => P.g x (P.metric.cov (P.field i) (P.field k) x) (P.e x j)) from
    funext fun x => P.omega_cov x (P.field i) j k]
  exact contMDiff_iff_contDiff.mp (contMDiffOn_univ.mp
    (smooth_pair hh isOpen_univ hv (P.field_smooth j).contMDiffOn))

theorem omega_skew (x v : X) (i j : Fin 2) : P.omega x v i j = -P.omega x v j i := by
  let Z : TangentField X X := fun _ => v
  have hd (j) := (P.field_smooth j).mdifferentiable (by simp) x
  have h := P.metric.cov_compatible Z (hd j) (hd i)
  have he : (fun y => P.g y (P.field j y) (P.field i y)) =
      fun _ => (if j = i then 1 else 0 : ℝ) := funext fun _ => P.ortho _ _ _
  erw [he, act, mvfderiv_const, zero_apply, P.metric.symm x (P.field j x)] at h
  change P.omega x (Z x) i j = -P.omega x (Z x) j i
  rw [P.omega_cov,P.omega_cov]
  exact eq_neg_of_add_eq_zero_left h.symm

theorem field_divergence (i : Fin 2) (x : X) :
    P.metric.divergence (P.field i) x = ∑ j, P.omega x (P.e x j) j i := by
  change LinearMap.trace ℝ X _ = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (P.e x), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact ((P.orthogonal x).coord (P.metric.cov (P.field j) (P.field i) x) j).symm.trans
    (P.omega_cov x (P.field j) j i).symm

def coordinates : Coordinates :=
  ⟨P.e,P.regular,P.omega,P.omega_skew,fun i => P.omega_smooth i 1 0,
    P.area,inferInstance,inferInstance⟩

instance : Coe Plane Coordinates := ⟨coordinates⟩

theorem spin_eq (x : X) (i : Fin 2) : spin P x i = P.rotation x (P.e x i) := rfl

end Plane

theorem Small.coordinates {C₀ h η : ℝ} (D : Small C₀ h η) :
    leafCoordinates D.leaf = D.toPlane.coordinates := rfl

end Curvature.Optical.Massive
