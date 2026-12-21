import Curvature.ScalarRegion.Energy.Current.Representative

/-!
# Cancellation of the mixed scalar derivatives

For `st:fm187-1:cut-energy` write a single scalar current as a linear
combination of the clock normal and the scalar gradient. Differentiating
the two coefficients gives the same mixed Hessian, in opposite orders.
-/

open Filter Module Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel Chart

variable {R : CutData} {p : ChartPoint} {f : ChartPoint → ℝ}

namespace CutData

def timeDerivative (R : CutData) (f : ChartPoint → ℝ) (p : ChartPoint) :=
  fderivWithin ℝ f R.O p (R.T p)

def halfSquare (R : CutData) (f : ChartPoint → ℝ) (p : ChartPoint) :=
  fderivWithin ℝ f R.O p ((R.g p).inverse (fderivWithin ℝ f R.O p)) / 2

theorem time_germ (hp : p ∈ R.O) (hf : Germ R.O p f) :
    Germ R.O p (R.timeDerivative f) :=
  Germ.apply (Germ.derivative hf R.unique) (R.smoothT p hp)

theorem half_germ (hp : p ∈ R.O) (hf : Germ R.O p f) :
    Germ R.O p (R.halfSquare f) := by
  have hd := Germ.derivative hf R.unique
  have hh := Germ.apply hd (Germ.apply (R.smooth_inverse p hp) hd)
  unfold halfSquare
  simp only [div_eq_mul_inv]
  exact Germ.smul hh (Germ.const _)

end CutData

namespace Representative

variable (B : Representative R p f) (F : Frame R)

theorem time_derivative (v : ChartPoint) :
    fderivWithin ℝ (R.timeDerivative f) R.O p v =
      scalarHessian B.g B.z p v (B.T p) +
        fderivWithin ℝ f R.O p (R.covariant R.T p v) := by
  have hd := B.smooth.fderiv_of_isOpen B.metric.isOpen (m := ∞) (by simp)
  have he : EqOn (fun q => fderiv ℝ B.z q (B.T q)) (R.timeDerivative f) (R.O ∩ B.U) := by
    intro q hq
    dsimp only
    rw [CutData.timeDerivative,B.dz_eq hq,B.T_eq hq]
  have hn := B.metric.isOpen.mem_nhds B.mem.2
  have hz := ((hd.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have ht := ((B.smoothT.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  rw [ChartSmooth.derivative_eq R.unique B.metric.isOpen (hd.clm_apply B.smoothT) he
    B.mem.1 B.mem.2,(hz.clm_apply ht).fderiv,scalarHessian,oneFormD_apply,B.D_eq,← B.dz_eq B.mem]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_add]
  ring

theorem half_derivative (v : ChartPoint) :
    fderivWithin ℝ (R.halfSquare f) R.O p v =
      scalarHessian B.g B.z p v (scalarGradient B.g B.z p) := by
  have hs := B.metric.smooth_gradientSquare B.smooth
  have he : EqOn (fun q => gradientSquare B.g B.z q / 2) (R.halfSquare f) (R.O ∩ B.U) := by
    intro q hq
    dsimp only
    rw [CutData.halfSquare,gradientSquare,scalarGradient,B.metric_eq hq,B.dz_eq hq]
  have hd := (hs.contDiffAt (B.metric.isOpen.mem_nhds B.mem.2)).differentiableAt (by simp)
  rw [ChartSmooth.derivative_eq R.unique B.metric.isOpen (hs.div_const 2) he B.mem.1 B.mem.2]
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const hd,smul_apply,smul_eq_mul,B.metric.gradientSquare_deriv B.smooth B.mem.2]
  ring

include B in
theorem cancellation :
    fderivWithin ℝ (R.halfSquare f) R.O p (R.T p) -
      fderivWithin ℝ (R.timeDerivative f) R.O p (F.gradient f p) =
        -fderivWithin ℝ f R.O p (R.covariant R.T p (F.gradient f p)) := by
  rw [B.half_derivative,B.time_derivative,← B.T_eq B.mem,← B.gradient_eq F B.mem,
    B.metric.scalarHessian_symm B.smooth B.mem.2]
  ring

end Representative
end Curvature.ScalarRegion
