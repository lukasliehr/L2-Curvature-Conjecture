import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Low
import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Strip
import Curvature.Initial.ForcedStrip.FirstTheta.Slots.Basic

/-!
# Continuity of the first second-form majorant

The projected Riccati calculation in `st:initial-angular:first-T`
is made on the open strip. All lengths in the resulting majorant
are continuous through each of its two boundary leaves.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta
open Angular (Sphere)
open Parabolic.Graph (Field)
open FirstNormal.Bulk (theta_continuous theta_derivative W_continuous dN_four)
open LapseMultipliers (size_continuous full_continuous)
open VectorTrace (magnitude_continuous tensorP_continuous)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w)
include H

theorem tangentCost_continuous : ContinuousOn (tangentCost F g w d) (F.S w) := by
  have hv := H.inverse.regular_v H.ambient d
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hq := ((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn
  have hθ := theta_continuous H w
  have ht := magnitude_continuous H (H.inverse.regular_T₁ H.ambient d)
  have hg := size_continuous H ((H.inverse.joint_grad_a H.ambient).restrict w).smooth.continuousOn
  have h₁ := (hessian_continuous H hv).add
    (hv.smooth.continuousOn.abs.mul (hessian_continuous H ha))
  have h₂ := (hq.abs.add hθ).mul ht
  have h₃ := (((theta_derivative H w).continuous.add (Bounds.ricci H w).continuous).add
    (Bounds.gradient_derivative H w).continuous).add (hg.mul hθ)
  exact (h₁.add h₂).add ((W_continuous H d).mul h₃)

theorem majorant_continuous : ContinuousOn (majorant F g w d) (F.S w) := by
  have ht := H.inverse.regular_T₁ H.ambient d
  have hw := full_continuous H (H.inverse.regular_W H.ambient d)
  exact (((tensorP_continuous H ht).add (tangentCost_continuous H d)).add
    ((theta_continuous H w).mul hw)).add
      ((magnitude_continuous H ht).mul (dN_four H w).continuous)

end Curvature.Initial.ForcedStrip.FirstTheta
