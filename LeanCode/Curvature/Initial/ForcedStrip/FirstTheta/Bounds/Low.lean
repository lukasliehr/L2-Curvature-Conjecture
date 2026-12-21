import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Low
import Curvature.Initial.ForcedStrip.FirstNormal.Derivative.Trace

/-!
# Low-order factors in the differentiated Riccati estimate

For `st:initial-angular:first-T`, the fourth norm of the full
lapse gradient follows from its tangential and normal parts. All
products are measured in the metric volume on the same closed strip.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)
open Continuity (frame length dV ricciLength)
open Norms (stripLp magnitude)
open Low (vectorSize)
open FirstNormal.Bulk (Estimate p_continuous theta_continuous)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)

namespace Bounds
variable (w : Sphere)

local notation "A" => ENNReal.ofReal (CL*ε)
local notation "θ" => F.thetaArray g w
local notation "p" => F.dP g w (F.a g w)
local notation "G" => F.gradScalar g w (F.a g w)

include H

theorem ricci : Estimate F g w 2 (ricciLength g) A := by
  constructor
  · have hc := (contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth_ricci).continuous
    have hr := LapseMultipliers.frame_continuous H
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hc.clm_apply (hr i)).clm_apply (hr j)).pow 2).sqrt.continuousOn
  · have he := H.ambient.size
    unfold Continuity.geometricNorm at he
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (le_self_add.trans (le_self_add.trans (le_add_self.trans he)))

theorem gradient_derivative : Estimate F g w 2 (F.vectorPLength g w G) A :=
  ⟨LapseMultipliers.tangent_continuous H ((H.inverse.joint_grad_a H.ambient).restrict w),
    (LapseMultipliers.low H w).2.1⟩

theorem gradient_point {x : Ambient} (hx : x ∈ F.S w) :
    vectorSize g G x ≤ vectorSize g p x + |F.q g w x| := by
  have he := LapseMultipliers.projection_sq H hx (G x)
  rw [form_symm (H.ambient.data.metric_symm x) (G x) (F.N g w x)] at he
  change vectorSize g p x ^ 2 + F.q g w x ^ 2 = vectorSize g G x ^ 2 at he
  have hp : 0 ≤ vectorSize g p x := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (add_nonneg hp (abs_nonneg _))
  rw [← he,add_sq,sq_abs]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

include hsmall

theorem theta_four : Estimate F g w 4 (magnitude g θ) (8*A) :=
  ⟨theta_continuous H w,FirstNormal.theta_strip_four H hsmall w⟩

theorem q_four : Estimate F g w 4 (fun x => |F.q g w x|) (8*A) := by
  refine ⟨((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn.abs,?_⟩
  have hq := FirstNormal.q_strip_four H hsmall w
  simpa only [stripLp,← Real.norm_eq_abs,eLpNorm_norm] using hq

theorem q_theta_four : Estimate F g w 4 (fun x => |F.q g w x| + magnitude g θ x) (16*A) := by
  have hq := q_four H hsmall w
  have ht := theta_four H hsmall w
  exact ⟨hq.continuous.add ht.continuous,
    (eLpNorm_add_le hq.measurable ht.measurable (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans
      ((add_le_add hq.bound ht.bound).trans_eq (by ring))⟩

theorem gradient_four : Estimate F g w 4 (vectorSize g G) (16*A) := by
  have hq := q_four H hsmall w
  have hp : Estimate F g w 4 (vectorSize g p) (8*A) :=
    ⟨p_continuous H w,FirstNormal.p_strip_four H hsmall w⟩
  have hs : Estimate F g w 4 (fun x => vectorSize g p x + |F.q g w x|) (16*A) :=
    ⟨hp.continuous.add hq.continuous,
      (eLpNorm_add_le hp.measurable hq.measurable (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans
        ((add_le_add hp.bound hq.bound).trans_eq (by ring))⟩
  exact ⟨LapseMultipliers.size_continuous H
      ((H.inverse.joint_grad_a H.ambient).restrict w).smooth.continuousOn,
    hs.compare (fun _ _ => Real.sqrt_nonneg _) (fun _ hx => gradient_point H w hx)⟩

theorem variation_four (d : Direction w) :
    Estimate F g w 4 (magnitude g (F.T₁ w g d))
      (8 * (ENNReal.ofReal CL ^ 2 * F.firstThetaSize w g d)) :=
  ⟨VectorTrace.magnitude_continuous H (H.inverse.regular_T₁ H.ambient d),
    FirstNormal.firstTheta_strip_four H hsmall d⟩

end Bounds
end Curvature.Initial.ForcedStrip.FirstTheta
