import Curvature.Exterior.GraphLapse.Equation.Pullback
import Curvature.Exterior.GraphLapse.Equation.Square
import Curvature.Exterior.GraphJets.Equation.Regular
import Curvature.Exterior.Pullback.Basic

/-!
# Graph coordinates and the original physical slice

For `st:fd094-1:graph-lapse`, compose the spatial relabelling with
the dilation into physical coordinates. The differential of the
relabelling alone transports the metric coefficients. The additional
scale in the physical differential cancels the metric normalization.
-/

open Filter Module Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Interior (Space O)
open Einstein (SpatialVector point)
open Einstein.BottomConstraints (domain mem_domain)
open RicciCoordinates (field form basis)
open Sobolev (axis)

def physicalPoint (j : ℕ) (c : SpatialVector) (Y : Trajectory.Field) (t : ℝ) (z : Space) :=
  c + lengthScale (radius j) • Y (t,z)

variable {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : Trajectory.Field}
    (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) {z : Space}

include ht in
theorem physical_time : lengthScale (radius j) * t ∈ Icc 0 f.S := by
  have hr := scale_pos (radius_pos j)
  rw [mul_comm]
  exact ⟨mul_nonneg ht.1 hr.le,(le_div_iff₀ hr).mp ht.2⟩

include h ht

theorem label_derivative (hz : z ∈ O (3/8)) (v : Space) :
    fderiv ℝ (physicalPoint j c Y t) z v =
      lengthScale (radius j) • fderiv ℝ (fun w => Y (t,w)) z v := by
  have hd := ((d.inverse_smooth h.inverse ht).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
    (by simp)
  exact DFunLike.congr_fun
    ((hd.hasFDerivAt.const_smul (lengthScale (radius j))).const_add c).fderiv v

theorem metric_pair (hz : z ∈ O (3/8)) (v w : Space) :
    field (d.graphMetric Y t) z v w =
      field (f.spatial (lengthScale (radius j)*t)) (physicalPoint j c Y t z)
        (fderiv ℝ (fun x => Y (t,x)) z v) (fderiv ℝ (fun x => Y (t,x)) z w) := by
  have he := d.graph_metric_pullback h.inverse ht hz v w
  rw [placement_point] at he
  exact he

theorem second_pair (hz : z ∈ O (3/8)) (i k : Fin 3) :
    d.graphSecond Y t z i k =
      lengthScale (radius j) * field (f.k (lengthScale (radius j)*t)) (physicalPoint j c Y t z)
        (fderiv ℝ (fun x => Y (t,x)) z (axis i)) (fderiv ℝ (fun x => Y (t,x)) z (axis k)) := by
  have hD : point t (Y (t,z)) ∈ domain (width f j) univ := mem_domain.mpr ⟨ht,mem_univ _⟩
  have he := d.graph_second_pullback h.inverse ht hz (axis i) (axis k)
  rw [width,Rescale.second (radius_pos j) c d.input.geometry hD,placement_point] at he
  refine he.trans ?_
  rw [field,RicciCoordinates.form_apply,RicciCoordinates.form_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rfl

omit h ht in
theorem lapse_value :
    d.graphLapse Y t = f.lapse (lengthScale (radius j)*t) ∘ physicalPoint j c Y t := by
  funext w
  simp only [Comparison.graphLapse,Fields.scaled,Function.comp_apply,placement_point]
  rfl

theorem slice_pullback :
    Chart.MetricPullbackOn (physicalPoint j c Y t) (field (d.graphMetric Y t))
      ((lengthScale (radius j)^2)⁻¹ • field (f.spatial (lengthScale (radius j)*t)))
        (O (3/8)) (O (3/8)) univ := by
  have ha := scale_pos (radius_pos j)
  have hs := GraphJets.induced_smooth h ht
  have hm := RicciCoordinates.chart_metric
    (metric_two isOpen_ball hs (h.spacelike t ht)) hs
  have hp := (d.input.patch (physical_time ht)).chart.scale
    (by positivity : 0 < (lengthScale (radius j)^2)⁻¹)
  refine ⟨hm,hp,contDiffOn_const.add ((d.inverse_smooth h.inverse ht).const_smul _),
    hm.isOpen.uniqueDiffOn,Subset.rfl,mapsTo_univ _ _,rfl,?_⟩
  intro w hw v u
  rw [metric_pair h ht hw,label_derivative h ht hw,label_derivative h ht hw]
  simp only [Pi.smul_apply,smul_apply,map_smul,smul_eq_mul]
  field_simp

end Curvature.Exterior.GraphLapse
