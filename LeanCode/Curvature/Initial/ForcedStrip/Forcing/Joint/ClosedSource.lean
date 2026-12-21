import Curvature.Initial.ForcedStrip.Forcing.Joint.Regular

/-!
# The combined normal derivative at both ends of the strip

Lemma 49.16 (`st:initial-angular:r-forcing`). Take the two defects,
the trace correction and the residual to the endpoints separately.
Their definitions use the given data on the whole ambient space and
the actual continuous strip derivatives.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} (H : Datum τ CL ε g k F) (d : Direction w)

open Continuity (frame)

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "R" => combined F g k w
local notation "α" => F.alpha g w

include H

namespace Joint
variable {U V Z : Ambient → Ambient}

theorem continuous_derivative (hu : ContinuousOn U S) (hv : ContinuousOn V S)
    (hz : ContinuousOn Z S) :
    ContinuousOn (fun y => combinedDerivative F g k w y (U y) (V y) (Z y)) S := by
  have hc := (((H.ambient.joint_connection F).restrict w).smooth.continuousOn).clm_apply hu
  have ht := (combined_smooth H w).continuousOn
  have hd := ((combined_smooth H w).fderivWithin (F.unique w) (m := ∞) (by simp)).continuousOn
  refine (((((hd.clm_apply hu).clm_apply hv).clm_apply hz).sub
    ((ht.clm_apply (hc.clm_apply hv)).clm_apply hz)).sub
      ((ht.clm_apply hv).clm_apply (hc.clm_apply hz))).congr ?_
  exact fun _ hy => derivative_formula H hy _ _ _

theorem continuous_momentum (hv : ContinuousOn V S) :
    ContinuousOn (fun y => Annulus.covJ g k y (N y) (V y)) S := by
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.continuousOn
  have hc := (((H.ambient.joint_connection F).restrict w).smooth.continuousOn).clm_apply hn
  have hd := ((smooth_momentum H).fderiv_right (m := ∞) (by simp)).continuous.continuousOn
    (s := S)
  exact ((hd.clm_apply hn).inner hv).sub
    ((smooth_momentum H).continuous.continuousOn.inner (hc.clm_apply hv))

theorem continuous_energy (hv : ContinuousOn V S) :
    ContinuousOn (fun y => fderiv ℝ (Annulus.E g k) y (V y)) S :=
  ((smooth_energy H).fderiv_right (m := ∞) (by simp)).continuous.continuousOn.clm_apply hv

theorem continuous_residual (hv : ContinuousOn V S) :
    ContinuousOn (fun y => jointResidual F g k w y (V y)) S := by
  have he (i) := (LapseMultipliers.frame_continuous H i).continuousOn (s := S)
  exact ((continuousOn_finsetSum Finset.univ fun i _ =>
    continuous_derivative H (he i) (he i) hv).sub (continuous_momentum H hv)).sub
      (continuousOn_const.mul (continuous_energy H hv))

theorem continuous_correction :
    ContinuousOn (jointCorrection F g k w d) S := by
  have ht := (combined_smooth H w).continuousOn
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.continuousOn
  have ha := ((H.inverse.joint_alpha H.ambient).restrict w).smooth.continuousOn
  have hm := ((H.inverse.joint_H H.ambient).restrict w).smooth.continuousOn
  have hw := (H.inverse.regular_W H.ambient d).smooth.continuousOn
  have he (i) := (LapseMultipliers.frame_continuous H i).continuousOn (s := S)
  exact ((hm.neg.mul ((ht.clm_apply hn).clm_apply hw)).add
    ((ht.clm_apply ha).clm_apply hw)).add
      (continuousOn_finsetSum Finset.univ fun i _ => (ht.clm_apply (he i)).clm_apply
        (LapseMultipliers.along_continuous H (H.inverse.regular_W H.ambient d) (he i)))

end Joint
open Joint

theorem N_combined_closed (hx : x ∈ S) :
    F.nScalar g w (fun y => combined F g k w y (F.N g w y) (F.W w g d y)) x =
      -F.divP g w (etaFlux F g k w d) x + jointResidual F g k w x (W x) +
      jointCorrection F g k w d x + Annulus.covJ g k x (N x) (W x) +
      (1/2:ℝ) * fderiv ℝ (Annulus.E g k) x (W x) := by
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth
  have hw := (H.inverse.regular_W H.ambient d).smooth
  have hc := ((combined_smooth H w).clm_apply hn).clm_apply hw
  have hd := (smooth_divP H (smooth_flux H d)).continuousOn
  exact FirstNormal.closed_eq (smooth_n H hc).continuousOn
    ((((hd.neg.add (continuous_residual H hw.continuousOn)).add (continuous_correction H d)).add
      (continuous_momentum H hw.continuousOn)).add
        ((continuousOn_const (c := (1/2:ℝ))).mul (continuous_energy H hw.continuousOn)))
    (fun _ hy => N_combined H d hy) hx

end Curvature.Initial.ForcedStrip.Forcing
