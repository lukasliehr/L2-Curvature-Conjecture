import Curvature.Exterior.GraphJets.Equation.Regular
import Curvature.Geometry.AlongMap.Model

/-!
# The signed second form from the graph Hessian

For `st:fd094-1:graph-jets`, differentiate normal orthogonality
along the spatial parametrization, at fixed source time. This uses
no time extension of the graph itself and works on either cap.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (X SpatialVector metric point spacePart)
open GraphBounds (tangent)
open Sobolev (axis classicalGradient)
open Extension.Ball.Density (D₂ H_apply)
open AlongMap (part coordinateD of_contDiffAt coordinates_compatible)
open Interior (O)

variable {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}
    (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8))

theorem slope_apply (d : Comparison p η f j c τ M C)
    (Y : ℝ × SpatialVector → SpatialVector) (t : ℝ) (z v : SpatialVector) :
    ⟪slope d Y t z,v⟫ = fderiv ℝ (d.height Y t) z v := by
  rw [slope_eq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
  have he := congrArg (fderiv ℝ (d.height Y t) z) (Sobolev.sum_coord_axis v)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  exact he

theorem decompose (d : Comparison p η f j c τ M C)
    (Y : ℝ × SpatialVector → SpatialVector) (t : ℝ) (z : SpatialVector) (v : X) :
    d.graphTangent Y t z (spacePart v) + θ (slope d Y t z) v • axis 0 = v := by
  rw [d.graphTangent_apply,θ,slope_apply]
  apply PiLp.ext
  intro i
  cases i using Fin.cases <;> simp [axis,spacePart]

include h ht hz

theorem normal_covector (v : X) :
    metric d.G (d.graph Y t z) (d.graphNormal Y t z) v =
      metric d.G (d.graph Y t z) (d.graphNormal Y t z) (axis 0) * θ (slope d Y t z) v := by
  conv_lhs => rw [← decompose d Y t z v]
  rw [map_add,h.orthogonal t ht z hz,map_smul,smul_eq_mul,zero_add,mul_comm]

theorem tangent_derivative (i k : Fin 3) :
    fderiv ℝ (fun w => d.graphTangent Y t w (axis k)) z (axis i) =
      D₂ (u d Y t) z i k • axis 0 := by
  have he : (fun w => d.graphTangent Y t w (axis k)) =
      fun w => axis k.succ + fderiv ℝ (u d Y t) w (axis k) • (axis 0 : X) := by
    funext w
    rw [d.graphTangent_axis,derivative_u]
  have hu := (u_smooth h ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have hd : DifferentiableAt ℝ (fun w => fderiv ℝ (u d Y t) w (axis k)) z :=
    ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  rw [he,fderiv_const_add,fderiv_smul_const hd,ContinuousLinearMap.smulRight_apply,H_apply hu]
  rfl

theorem second_pair (i k : Fin 3) :
    d.graphSecond Y t z i k =
      metric d.G (d.graph Y t z) (d.graphNormal Y t z)
        (D₂ (u d Y t) z i k • axis 0 + Chart.christoffel (metric d.G) (d.graph Y t z)
          (d.graphTangent Y t z (axis i)) (d.graphTangent Y t z (axis k))) := by
  let V := fun w => d.graphTangent Y t w (axis k)
  have hH := (d.graph_smooth h.inverse ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have hN := (d.graphNormal_smooth h.inverse ht).contDiffAt (isOpen_ball.mem_nhds hz)
  have hV : ContDiffAt ℝ ∞ V z := (slot_smooth h ht k).contDiffAt (isOpen_ball.mem_nhds hz)
  have hd := coordinates_compatible (H := d.graph Y t) (V := d.graphNormal Y t) (W := V)
    (model_metric d) (graph_regular h ht hz)
    (of_contDiffAt (axis i) (hH.of_le (by simp)))
    (of_contDiffAt _ (hN.of_le (by simp))) (of_contDiffAt _ (hV.of_le (by simp)))
  have he : (fun w => metric d.G (d.graph Y t w) (d.graphNormal Y t w) (V w)) =ᶠ[𝓝 z]
      fun _ => (0:ℝ) :=
    (isOpen_ball.eventually_mem hz).mono fun _ hw => h.orthogonal t ht _ hw _
  have hx := hd.lineDeriv
  rw [he.lineDeriv_eq,(differentiableAt_const _).lineDeriv_eq_fderiv,
    fderiv_const_apply,zero_apply,coordinateD,coordinateD,part,part,part,
    (hH.differentiableAt (by simp)).lineDeriv_eq_fderiv,(d.graph_hasFDerivAt h.inverse ht hz).fderiv,
    (hN.differentiableAt (by simp)).lineDeriv_eq_fderiv,
    (hV.differentiableAt (by simp)).lineDeriv_eq_fderiv] at hx
  unfold V at hx
  rw [tangent_derivative h ht hz] at hx
  exact (eq_neg_of_add_eq_zero_right hx.symm).symm

theorem second_form (i k : Fin 3) :
    d.graphSecond Y t z i k =
      metric d.G (d.graph Y t z) (d.graphNormal Y t z) (axis 0) *
        (D₂ (u d Y t) z i k + θ (slope d Y t z)
          (Chart.christoffel (metric d.G) (d.graph Y t z)
            (tangent (slope d Y t z) i) (tangent (slope d Y t z) k))) := by
  rw [second_pair h ht hz,map_add,map_smul,smul_eq_mul,tangent_eq,tangent_eq,
    normal_covector h ht hz (Chart.christoffel _ _ _ _),mul_add,mul_comm (D₂ _ _ _ _)]

end Curvature.Exterior.GraphJets
