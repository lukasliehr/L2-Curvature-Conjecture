import Curvature.Initial.ForcedStrip.Forcing.Principal.Multiplier
import Curvature.Initial.ForcedStrip.Forcing.Calculus
import Curvature.Initial.ForcedStrip.Forcing.Estimates

/-!
# Weighted divergences in the negative strip norm

For `st:initial-angular:r-forcing`, put the weight inside the
divergence. The correction contracts its projected gradient with
the tangent vector in the original metric. Only the correction
uses the first spatial norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open Norms (timeSup leafH leafLp stripSup stripLp mixedH mixedLp magnitude multiplier)
open Low (vectorSize)
open LapseMultipliers (reciprocal)
open FirstNormal.Bulk (Estimate)
open VectorTrace.Elliptic (form_le)
open VectorTrace (regular_dP regular_prod)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {x : Ambient} {f : Ambient → ℝ} {V : Ambient → Ambient}
  (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

variable {A B : ℝ≥0∞}
local notation "S" => F.S w
local notation "C" => ENNReal.ofReal CL

include H

private theorem weighted_vector (hf : Regular S f) (hm : scalarSize F g w f ≤ B)
    (hu : Estimate F g w 2 (vectorSize g V) A) :
    Estimate F g w 2 (vectorSize g (fun y => f y • V y)) (B * A) := by
  have he : vectorSize g (fun y => f y • V y) = fun y => |f y| * vectorSize g V y :=
    funext fun _ => LapseMultipliers.length_smul (H.ambient.data.positive _) _ _
  have hs : stripSup F w (fun y => |f y|) ≤ B := by
    refine le_trans ?_ (show stripSup F w f ≤ B from le_self_add.trans hm)
    exact iSup₂_le fun y hy => le_iSup₂_of_le y hy (by simp [← ofReal_norm])
  have ht := hu.left hf.smooth.continuousOn.abs
  rw [he]
  exact ⟨ht.continuous,ht.bound.trans (mul_le_mul_left hs _)⟩

include hsmall

theorem weighted_divergence (hf : Regular S f) (hm : scalarSize F g w f ≤ B)
    (hV : Regular S V) (ht : ∀ x ∈ S, F.du w x (V x) = 0)
    (hu : Estimate F g w 2 (vectorSize g V) A) :
    Negative F w (fun x => f x * F.divP g w V x) (74 * C * B * A) := by
  let G := fun y => f y • V y
  let t := fun y => form (g y) (F.dP g w f y) (V y)
  have hg : Regular S G := FirstNormal.Half.regular_smul hf hV
  have hgt (y) (hy : y ∈ S) : F.du w y (G y) = 0 := by
    rw [show G y = f y • V y from rfl,map_smul,ht y hy,smul_zero]
  have hd : Negative F w (F.divP g w G) (C * 36 * (2 * (B * A))) :=
    ⟨(divP_smooth H hg).continuousOn,(divergence_L2_mixed H hg hgt hsmall).trans
      (mul_le_mul_right (First.mixed_two H hsmall (weighted_vector H hf hm hu)) _)⟩
  have hp := regular_dP H hf
  have hs : ContDiffOn ℝ ∞ t S :=
    ((((H.ambient.joint_form F).restrict w).apply hp).apply hV).smooth
  have hx : timeSup (fun s => leafLp F g w s 2 (vectorSize g (F.dP g w f))) ≤ B :=
    le_add_self.trans hm
  have hh := MixedEstimate.product_strip H hsmall (FirstNormal.gradient_continuous H hf) hx hu
  have hc : Negative F w t (C * (B * (2 * A))) :=
    ⟨hs.continuousOn,MixedEstimate.negative H
      (MixedEstimate.mono H hh hs.continuousOn (fun y _ => form_le (H.ambient.data.positive y) _ _)) hs⟩
  refine ((hd.sub hc).enlarge (le_of_eq ?_)).congr ?_
  · ring
  · intro y hy
    exact (mul_divP H hy (hf.smooth.differentiableOn (by simp) _ hy)
      (hV.smooth.differentiableOn (by simp) _ hy) (ht y hy)).symm

end Curvature.Initial.ForcedStrip.Forcing
