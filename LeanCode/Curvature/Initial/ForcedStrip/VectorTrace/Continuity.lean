import Curvature.Initial.ForcedStrip.VectorTrace.Continuity.Tensor
import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Second
import Curvature.Initial.ForcedStrip.Levels.Connection

/-!
# Continuity of graph derivative lengths

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Express the
intrinsic derivative of the projected argument by the ambient connection
and second form. The resulting ambient formula is smooth on the closed
strip. Evaluate it in the leaf frame by bilinearity.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field form)
open Sobolev (axis sum_coord_axis)

variable {P : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum P CL ε g k F) {V : Ambient → Ambient} (hV : Regular (F.S w) V)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
include H

theorem smooth_tangentD_projected (w : Sphere) (a b : Ambient) :
    ContDiffOn ℝ ∞ (fun x => F.tangentD g w (fun z => F.projection g w z b) x a) (F.S w) := by
  let Z := fun x => F.projection g w x b
  let A := fun x => F.projection g w x a
  have ha := ((H.inverse.joint_projection H.ambient a).restrict w).smooth
  have hb : Regular (F.S w) Z := (H.inverse.joint_projection H.ambient b).restrict w
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth
  have ht := ((H.inverse.joint_theta H.ambient a b).restrict w).smooth
  refine (((smooth_vectorDCLM H hb).clm_apply ha).add (ht.smul hn)).congr ?_
  intro x hx
  have hu := H.inverse.unit H.ambient.data.positive w hx
  have hp := F.projected_tangent w H.ambient.data.positive H.inverse hx a
  have he := H.tangent_connection hx hb (fun _ hz =>
    F.projected_tangent w H.ambient.data.positive H.inverse hz.1 b) hp
  have he' : F.theta g w x (A x) (Z x) = F.theta g w x a b := by
    unfold A Z Phase.theta Phase.vectorDP
    rw [F.projection_idem w x a hu,F.projection_idem w x b hu]
  change F.tangentD g w Z x a = F.vectorD g w Z x (A x) +
    F.theta g w x a b • F.N g w x
  rw [← he',show F.vectorD g w Z x (A x) = _ from he,sub_add_cancel]
  unfold Phase.tangentD
  rw [F.projection_idem w x a hu]

include hV

theorem smooth_vectorPP_fixed (a b : Ambient) :
    ContDiffOn ℝ ∞ (fun x => F.vectorPP g w V x a b) (F.S w) := by
  have ha := ((H.inverse.joint_projection H.ambient a).restrict w).smooth
  have hb := smooth_fixedDP H hV b
  have hg := ((H.ambient.joint_connection F).restrict w).smooth
  have hd := hb.fderivWithin (F.unique w) (m := ∞) (by simp)
  exact ((hd.clm_apply ha).add ((hg.clm_apply ha).clm_apply hb)).sub
    ((smooth_vectorDCLM H hV).clm_apply (smooth_tangentD_projected H w a b))

theorem smooth_vectorPP_along {A B : Ambient → Ambient} (ha : ContDiffOn ℝ ∞ A (F.S w))
    (hb : ContDiffOn ℝ ∞ B (F.S w)) :
    ContDiffOn ℝ ∞ (fun x => F.vectorPP g w V x (A x) (B x)) (F.S w) := by
  have he : ContDiffOn ℝ ∞ (fun x =>
      ∑ i, ∑ j, B x i • A x j • F.vectorPP g w V x (axis j) (axis i)) (F.S w) :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hb).smul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn ha).smul
          (smooth_vectorPP_fixed H hV _ _))
  refine he.congr ?_
  intro x hx
  obtain ⟨L,hL⟩ := vectorPP_bilinear H hV hx
  simp only [← hL]
  conv_lhs => rw [← sum_coord_axis (A x),← sum_coord_axis (B x)]
  simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum]

theorem vectorPP_continuous : ContinuousOn (F.vectorPPLength g w V) (F.S w) :=
  (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (LapseMultipliers.size_continuous H (smooth_vectorPP_along H hV (smooth_leafFrame H w i)
      (smooth_leafFrame H w j)).continuousOn).pow 2).sqrt

end Curvature.Initial.ForcedStrip.VectorTrace
