import Curvature.ScalarRegion.Energy.Current
import Curvature.Connection.Setting.Operators

/-!
# Scalar wave operator in a moving chart frame

For `st:fm195-2:strip-energy`, trace in the prescribed orthonormal frame.
Its derivatives occur precisely once in the correction for the inserted
direction.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Family.Energy
open Bel Chart ScalarRegion

variable {R : CutData} (F : Frame R) {p : ChartPoint} {f : ChartPoint → ℝ}

theorem moving_hessian (B : Representative R p f) (i : Slot) (v : ChartPoint) :
    scalarHessian B.g B.z p v (F.e p i) =
      fderivWithin ℝ (fun q => fderivWithin ℝ f R.O q (F.e q i)) R.O p v -
        fderivWithin ℝ f R.O p (R.covariant (fun q => F.e q i) p v) := by
  have hp := B.mem.1
  have hu := B.mem.2
  have hf : Germ R.O p f := ⟨B.z,B.U,B.metric.isOpen,hu,B.smooth,B.z_eq⟩
  have hd := (Germ.diff (Germ.derivative hf R.unique) hp).hasFDerivWithinAt
  have he := (Germ.diff (F.smooth i p hp) hp).hasFDerivWithinAt
  have hd' := ChartSmooth.derivative_eq R.unique B.metric.isOpen
    (B.smooth.fderiv_of_isOpen B.metric.isOpen (m := ∞) (by simp)) B.dz_eq hp hu
  rw [(hd.clm_apply he).fderivWithin (R.unique p hp),CutData.covariant_apply,Region.D,
    R.connection_eq hp hu B.metric B.metric_eq,hd',← B.dz_eq B.mem,scalarHessian,oneFormD_apply]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_add]
  ring

theorem source_frame (hp : p ∈ R.O) (hf : Germ R.O p f) :
    F.source f p = ∑ i : Slot, Connection.sign i *
      (fderivWithin ℝ (fun q => fderivWithin ℝ f R.O q (F.e q i)) R.O p (F.e p i) -
        fderivWithin ℝ f R.O p (R.covariant (fun q => F.e q i) p (F.e p i))) := by
  obtain ⟨B⟩ := representative hp hf
  rw [Frame.source,CutData.div_trace,traceL_eq_sum _ (F.e p)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.coord hp,B.gradient_derivative,ContinuousLinearMap.comp_apply,← B.metric_eq B.mem,
    (B.metric.invertible p B.mem.2).self_apply_inverse,moving_hessian F B]
  rfl

end Curvature.Registration.Family.Energy
