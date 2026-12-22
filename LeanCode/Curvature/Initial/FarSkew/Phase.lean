import Curvature.Initial.PacketInput
import Curvature.Initial.SeedChart.Derivative
import Curvature.Initial.AngularIncrement.Mixed
import Curvature.Initial.RoundCaps

/-!
# An angular increment estimate for the spatial phase error

In `st:fd085-1:far`, pair the spatial derivative of the chart
with the center and with a unit tangent to the sphere. The same
chart defect bounds the Cartesian gradient and its angular
derivative. Integrating on a short arc gives the chordal bound.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FarSkew
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input)
open DiagonalCaps (Geometry Caps Side)
open RicciCoordinates (Mat)
open CapTests (Z q Transverse)
open Sobolev (axis classicalGradient)
open Bounds (Φ deviation)
open AngularIncrement (spatial angular)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))
variable {P : Parameters} {ε η : ℝ} {w ν : Sphere}

private theorem dual (f : Space → ℝ) (x : Space) :
    ‖classicalGradient f x‖ = ‖fderiv ℝ f x‖ := by
  have he : fderiv ℝ f x = innerSL ℝ (classicalGradient f x) := by
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    rw [innerSL_apply_apply]
    conv_rhs => rw [← Sobolev.sum_coord_axis v]
    simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by
      simp [classicalGradient,axis,EuclideanSpace.inner_single_right]
  rw [he,innerSL_apply_norm]

private theorem mixed_pair {u : Seed} (hu : ContMDiff I 𝓘(ℝ,ℝ) ∞ u)
    (w : Sphere) (x v : Space) (e : planeAt w) :
    fderiv ℝ (angular u w e) x v = ⟪fderiv ℝ (Φ u w) x v,e.val⟫ := by
  have he : angular u w e = (ContinuousLinearMap.apply ℝ ℝ e) ∘ Optical.angular u w := by
    funext y
    exact DFunLike.congr_fun (SeedChart.gradient_angular hu w y) e
  have hd := (SeedChart.smooth_angular hu w).differentiable (by simp) x
  have hp : ⟪w.val,e.val⟫ = 0 := by
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_right,← Angular.planeAt_eq]
    exact e.property
  rw [he,((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
    SeedChart.derivative_formula hu,inner_add_left,real_inner_smul_left,hp,mul_zero,
    zero_add,SeedChart.sharp_pair]
  rfl

variable (D : Input P ε)

theorem chart_bound (w : Sphere) (x : Space) :
    ‖fderiv ℝ (Φ (deviation D.u) w) x‖ ≤ P.C * ε := by
  have hb := D.comparison.charts.2.1
  unfold ScalarAssembly.kappa at hb
  have hh := iSup₂_le_iff.mp hb x w
  change _ ≤ ENNReal.ofReal (P.C * ε) at hh
  rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (mul_nonneg P.pos.le D.size.1.le)] at hh
  rw [SeedChart.chart_deviation D.graph.smooth,fderiv_sub
    ((SeedChart.smooth D.graph.smooth w).differentiable (by simp) x) differentiableAt_id,
    fderiv_id]
  exact hh

theorem error (w : Sphere) (x : Space) :
    spatial (deviation D.u) (x,w) = q D.geometry w x - w.val := by
  have he : (fun y => deviation D.u (y,w)) = (fun y => D.u (y,w)) - ⇑(innerSL ℝ w.val) :=
    funext fun _ => congrArg (_ - ·) (real_inner_comm _ _)
  have hd := (D.graph.spatial w).differentiable (by simp) x
  apply PiLp.ext
  intro i
  rw [spatial,classicalGradient]
  simp only [he,(hd.hasFDerivAt.sub (innerSL ℝ w.val).hasFDerivAt).fderiv,
    _root_.sub_apply,innerSL_apply_apply,PiLp.sub_apply]
  rw [show ⟪w.val,axis i⟫ = w.val i by simp [axis,EuclideanSpace.inner_single_right]]
  rfl

theorem error_bound (w : Sphere) (x : Space) :
    ‖q D.geometry w x - w.val‖ ≤ P.C * ε := by
  have hu := SeedChart.deviation_smooth D.graph.smooth
  rw [← error D w x,spatial,dual]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg P.pos.le D.size.1.le) fun v => ?_
  have he : ⟪w.val,fderiv ℝ (Φ (deviation D.u) w) x v⟫ = Optical.Dx (deviation D.u) w x v := by
    rw [SeedChart.derivative_formula hu,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,SeedChart.sharp_tangent]
    ring
  have hh := abs_real_inner_le_norm w.val (fderiv ℝ (Φ (deviation D.u) w) x v)
  rw [he,norm_eq_of_mem_sphere,one_mul] at hh
  exact hh.trans ((fderiv ℝ (Φ (deviation D.u) w) x).le_of_opNorm_le (chart_bound D w x) _)

theorem increment (ν w : Sphere) (x : Space) :
    ‖(q D.geometry w x - w.val) - (q D.geometry ν x - ν.val)‖ ≤
      2 * (P.C*ε) * ‖w.val - ν.val‖ := by
  let f := fun z : Sphere => spatial (deviation D.u) (x,z)
  have hu := SeedChart.deviation_smooth D.graph.smooth
  have hp := mul_nonneg P.pos.le D.size.1.le
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ,Space) 1 f :=
    ((AngularIncrement.spatial_smooth hu).comp (contMDiff_const.prodMk contMDiff_id)).of_le
      (by simp)
  have hb (z : Sphere) : ‖RoundCaps.differential f z‖ ≤ P.C*ε := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hp fun e he => ?_
    change ‖angular (spatial (deviation D.u)) z e x‖ ≤ _
    rw [AngularIncrement.gradient_angular hu,dual]
    refine ContinuousLinearMap.opNorm_le_bound _ hp fun v => ?_
    rw [Real.norm_eq_abs,mixed_pair hu]
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [show ‖e.val‖ = 1 from he,mul_one]
    exact (fderiv ℝ (Φ (deviation D.u) z) x).le_of_opNorm_le (chart_bound D z x) _
  rw [← error D w x,← error D ν x]
  have hr := RoundCaps.dist_le ν w
  rw [Subtype.dist_eq,dist_eq_norm] at hr
  refine (RoundCaps.increment hf hb ν w).trans ?_
  rw [mul_comm 2 (P.C*ε),mul_assoc (P.C*ε)]
  exact mul_le_mul_of_nonneg_left (hr.trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : π/2 ≤ 2) (norm_nonneg _))) hp

end Curvature.Initial.FarSkew
