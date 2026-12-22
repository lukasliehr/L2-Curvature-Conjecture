import Curvature.Initial.SmoothProfile.Inputs
import Curvature.Initial.SmoothProfile.Metric

/-!
# Lapse derivatives through the logarithm

The Hessian estimate only uses the same unit slots as in the
input, with the second vector tangent to the leaf.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε : ℝ} (D : Input P ε) (w : Sphere) (x : Space)

theorem log_smooth : ContDiff ℝ ∞ (D.geometry.logA w) :=
  (lapse_smooth D w).log (fun y => (D.geometry.a_pos w y).ne')

theorem lapse_derivative :
    fderiv ℝ (D.graph.a w) x = D.graph.a w x • fderiv ℝ (D.geometry.logA w) x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply,smul_eq_mul,DiagonalCaps.Geometry.logA,
    (D.geometry.phase w).logA_derivative (mem_univ x)]
  exact (mul_inv_cancel_left₀ (D.geometry.a_pos w x).ne' _).symm

theorem gradLog_nonneg : 0 ≤ gradLog D w x := Metric.nonneg ..

theorem lapse_le : ‖D.graph.a w x‖ ≤ 2 := by
  rw [Real.norm_of_nonneg (show 0 ≤ D.graph.a w x from (D.geometry.a_pos w x).le)]
  linarith [(D.pointwise w x).1.2]

theorem lapse_first : ‖fderiv ℝ (D.graph.a w) x‖ ≤ 4 * gradLog D w x := by
  rw [lapse_derivative,norm_smul]
  exact (mul_le_mul (lapse_le D w x) (Metric.derivative D.geometry x (D.geometry.logA w))
    (norm_nonneg _) (by norm_num)).trans_eq (by unfold gradLog; ring)

theorem lapse_second (v u c : Space) :
    corrected (D.graph.a w) x v u c =
      D.graph.a w x * corrected (D.geometry.logA w) x v u c +
      fderiv ℝ (D.graph.a w) x v * fderiv ℝ (D.geometry.logA w) x u := by
  have he : fderiv ℝ (D.graph.a w) = D.graph.a w • fderiv ℝ (D.geometry.logA w) :=
    funext (lapse_derivative D w)
  have ha := ((lapse_smooth D w).differentiable (by simp) x).hasFDerivAt
  have hl := (((log_smooth D w).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  conv_lhs => rw [corrected,he,(ha.smul hl).fderiv]
  rw [corrected]
  rw [show (D.graph.a w • fderiv ℝ (D.geometry.logA w)) x c =
    D.graph.a w x * fderiv ℝ (D.geometry.logA w) x c from rfl]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

theorem log_attained {v u : Space} (hv : (v,u) ∈ (D.geometry.phase w).tests x) :
    ‖corrected (D.geometry.logA w) x v u (D.geometry.metric.Γ x v u)‖ ≤ hessLog D w x := by
  obtain ⟨_,_,_,hh⟩ := (D.geometry.phase w).real_attained (mem_univ x) (D.geometry.logA w)
  exact hh _ hv

theorem hessLog_nonneg : 0 ≤ hessLog D w x := by
  obtain ⟨v,hv⟩ := (D.geometry.phase w).tests_nonempty (mem_univ x)
  exact (norm_nonneg _).trans (log_attained D w x (v := v.1) (u := v.2) hv)

theorem lapse_second_le {v u : Space} (hv : (v,u) ∈ (D.geometry.phase w).tests x) :
    ‖corrected (D.graph.a w) x v u (D.geometry.metric.Γ x v u)‖ ≤
      2 * hessLog D w x + 32 * (gradLog D w x * gradLog D w x) := by
  rw [lapse_second]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (lapse_le ..) (log_attained D w x hv) (norm_nonneg _) (by norm_num)
  have hp := gradLog_nonneg D w x
  have ha : ‖fderiv ℝ (D.graph.a w) x v‖ ≤ 4 * gradLog D w x * 2 :=
    ((fderiv ℝ (D.graph.a w) x).le_opNorm v).trans
      (mul_le_mul (lapse_first D w x) (Metric.unit D.geometry x hv.1) (norm_nonneg _) (by positivity))
  have hl : ‖fderiv ℝ (D.geometry.logA w) x u‖ ≤ 2 * gradLog D w x * 2 :=
    ((fderiv ℝ (D.geometry.logA w) x).le_opNorm u).trans
      (mul_le_mul (Metric.derivative ..) (Metric.unit D.geometry x hv.2.1)
        (norm_nonneg _) (by change 0 ≤ 2*gradLog D w x; positivity))
  rw [norm_mul]
  exact (mul_le_mul ha hl (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Curvature.Initial.SmoothProfile
