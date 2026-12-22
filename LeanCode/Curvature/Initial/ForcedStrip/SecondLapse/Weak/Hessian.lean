import Curvature.Initial.ForcedStrip.SecondLapse.Weak
import Curvature.Initial.ForcedStrip.SecondLapse.Source.Hessian
import Curvature.Initial.ForcedStrip.Forcing.First.Products

/-!
# The two Hessian insertions in the second operator variation

For `st:initial-angular:second-A`, estimate the first term directly
in the bulk. In the mixed slot, add the multiple of Nq first, so
the pointwise remainder involves no weak derivative. Subtract that
same multiple in mixed Sobolev order minus one half.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH)
open FirstNormal.Bulk (Estimate)
open Forcing (MixedEstimate scalar_measurable mixed_combine)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Weak
open RicciCoordinates (form)
open Low (vectorSize)
open FirstNormal.Bulk (W_continuous)
open FirstTheta.Bounds (q_four theta_four)
open Forcing.First (p_four dq_two)

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {d : Direction w} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
  (hfirst : First.Output F g w d ε C₁) (hsize : Size F g w d M)

local notation "W" => F.W w g d
local notation "N" => F.N g w
local notation "Z" => F.Z w g d
local notation "a" => F.a g w
local notation "Q" => F.nScalar g w (F.q g w)
local notation "L" => ENNReal.ofReal CL
local notation "δ" => ENNReal.ofReal ε
local notation "m" => ENNReal.ofReal M
local notation "K" => ENNReal.ofReal C₁

def wwHessianCost (CL C₁ : ℝ) : ℝ≥0∞ :=
  372 * ENNReal.ofReal CL * ENNReal.ofReal C₁^2

def nzHessianCost (CL C₁ : ℝ) : ℝ≥0∞ :=
  4 * (65 * ENNReal.ofReal CL + 128 * ENNReal.ofReal CL * ENNReal.ofReal C₁^2) + wwCost CL C₁

theorem wwHessianCost_lt_top (CL C₁ : ℝ) : wwHessianCost CL C₁ < ⊤ := by
  unfold wwHessianCost
  finiteness

theorem nzHessianCost_lt_top (CL C₁ : ℝ) : nzHessianCost CL C₁ < ⊤ := by
  unfold nzHessianCost wwCost
  finiteness

include H

theorem hessian_continuous {U V : Ambient → Ambient} (hu : ContinuousOn U (F.S w))
    (hv : ContinuousOn V (F.S w)) :
    ContinuousOn (fun x => F.hessian g w a x (U x) (V x)) (F.S w) := by
  have hh := LapseMultipliers.along_continuous H
    ((H.inverse.joint_grad_a H.ambient).restrict w) hu
  exact ((((H.ambient.joint_form F).restrict w).smooth.continuousOn).clm_apply hh).clm_apply hv

include hsmall hfirst

theorem hessian_WW :
    Half F w (fun x => F.hessian g w a x (W x) (W x)) (wwHessianCost CL C₁ * δ) := by
  have hw := (H.inverse.regular_W H.ambient d).smooth.continuousOn
  have hu := W_continuous H d
  have hq := (q_four H hsmall w).product (theta_four H hsmall w)
  have he := (((FirstTheta.hessian_a H hsmall w).add hq (by norm_num)).right hu).right hu
  have ht := Forcing.First.compare he (z := fun x => F.hessian g w a x (W x) (W x)) (fun x hx => by
    rw [mul_assoc,← sq]
    exact SecondLapse.hessian_WW_le H d hx)
  have ha : L * δ ≤ 1 := by
    rw [← ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hb : 29*(L*δ) + 8*(L*δ)*(8*(L*δ)) ≤ 93*(L*δ) :=
    (add_le_add_right (mul_le_mul_left (mul_le_of_le_one_right zero_le ha) _) _).trans_eq
      (by ring)
  refine (Half.of_strip H hsmall ⟨hessian_continuous H hw hw,ht⟩).enlarge ?_
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  exact (mul_le_mul_right (mul_le_mul' (mul_le_mul' hb hfirst.normal) hfirst.normal) 4).trans_eq
    (by unfold wwHessianCost; ring)

include hsize

theorem hessian_NZ_remainder :
    Estimate F g w 2
      (fun x => F.hessian g w a x (N x) (Z x) + form (g x) (W x) (W x) * Q x)
      ((65 * L + 128 * L * K^2) * δ * m) := by
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.continuousOn
  have hz := (H.inverse.regular_Z H.ambient d).smooth.continuousOn
  have hw := W_continuous H d
  have hp := p_four H hsmall w
  have h₁ := ((dq_two H w).add ((theta_four H hsmall w).product hp) (by norm_num)).left
    (LapseMultipliers.size_continuous H hz)
  have h₂ := ((hp.sq.left hw).left hw).scale 2
  have he := h₁.add h₂ (by norm_num)
  norm_num only [Nat.cast_ofNat] at he
  refine ⟨(hessian_continuous H hn hz).add (WWQ H hfirst).continuous,
    (Forcing.First.compare he (fun x hx => ?_)).trans ?_⟩
  · refine (SecondLapse.hessian_NZ_le H d hx (Volume.half H w hsmall x hx)).trans_eq ?_
    ring
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  have ha : L * δ ≤ 1 := by
    rw [← ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hb : 8*(L*δ)*(8*(L*δ)) ≤ 64*(L*δ) :=
    (mul_le_mul_left (mul_le_of_le_one_right zero_le ha) _).trans_eq (by ring)
  have hd : (8*(L*δ))^2 ≤ 64*(L*δ) := by rw [sq]; exact hb
  refine (add_le_add (mul_le_mul' hsize.normal (add_le_add_right hb _))
    (mul_le_mul_right (mul_le_mul' hfirst.normal (mul_le_mul' hfirst.normal hd)) _)).trans ?_
  rw [add_mul,add_mul]
  have hm : 2 * (K * (K * (64 * (L*δ)))) ≤ 2 * (K * (K * (64 * (L*δ)))) * m :=
    le_mul_of_one_le_right' hsize.one
  exact (add_le_add_right hm _).trans_eq (by ring)

theorem hessian_NZ :
    Half F w (fun x => F.hessian g w a x (N x) (Z x)) (nzHessianCost CL C₁ * δ * m) := by
  have he := Half.of_strip H hsmall (hessian_NZ_remainder H hsmall hfirst hsize)
  have hh := (WWQ H hfirst).enlarge (le_mul_of_one_le_right' hsize.one)
  refine ((he.sub hh).enlarge (show _ ≤ nzHessianCost CL C₁ * δ * m
    from le_of_eq (by unfold nzHessianCost; ring))).congr ?_
  intro x _
  exact add_sub_cancel_right ..

end Weak
end Curvature.Initial.ForcedStrip.SecondLapse
