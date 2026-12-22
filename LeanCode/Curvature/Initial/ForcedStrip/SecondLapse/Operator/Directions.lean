import Curvature.Initial.ForcedStrip.SecondLapse.Operator.Smooth
import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Angular
import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Products

/-!
# Directional derivative factors in the second lapse operator

For `st:initial-angular:second-A` use the tangency of W to take
only the projected gradient. In the action of Z on the lapse use
both components of the ambient gradient. No derivative of Z occurs.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open Norms (timeSup leafH leafLp stripSup stripLp mixedH mixedLp magnitude)
open Low (vectorSize)
open LapseMultipliers (reciprocal)
open Forcing (MixedEstimate)
open VectorTrace.Elliptic (form_le)
open VectorTrace (regular_dP regular_prod)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Operator

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {x : Ambient} {f : Ambient → ℝ} {V : Ambient → Ambient} {d : Direction w}
  (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
  (hfirst : First.Output F g w d ε C₁) (hM : Size F g w d M)

variable {A B t : ℝ≥0∞} {u z : Ambient → ℝ}
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "a" => F.a g w
local notation "p" => F.dP g w (F.a g w)
local notation "v" => F.v w g d
local notation "b" => F.secondLapse w g d
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "E" => F.laplaceP g w (F.a g w)
local notation "θ" => F.thetaArray g w
local notation "H₁" => F.H₁ w g d
local notation "H₂" => F.H₂ w g d
local notation "Dₙ" => F.nScalar g w
local notation "Dₓ" => fderivWithin ℝ
local notation "S" => F.S w
local notation "Δ" => F.laplaceP g w
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal C₁
local notation "L" => ENNReal.ofReal CL
local notation "m" => ENNReal.ofReal M
local notation "A₀" => ENNReal.ofReal (CL*ε)
local notation "R" => ENNReal.ofReal (LapseMultipliers.constant CL)
local notation "G₀" => ENNReal.ofReal (FirstNormal.gradientCost CL)

include H

theorem sub_two (hu : MixedEstimate F g w 2 u A) (hz : MixedEstimate F g w 2 z B) :
    MixedEstimate F g w 2 (fun x => u x - z x) (A+B) := by
  refine MixedEstimate.mono H
    (MixedEstimate.add H (MixedEstimate.abs H hu) (MixedEstimate.abs H hz) (by norm_num))
      (hu.continuous.sub hz.continuous) ?_
  exact fun _ _ => abs_sub ..

theorem twice_two (hu : MixedEstimate F g w 2 u A) :
    MixedEstimate F g w 2 (fun x => 2 * u x) (2*A) := by
  simpa only [Nat.cast_ofNat] using MixedEstimate.scale H hu 2

omit H in
theorem twice_half (hu : Half F w u A) : Half F w (fun x => 2 * u x) (2*A) := by
  simpa only [← ofReal_norm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using hu.scale 2

theorem p_area {t : ℝ≥0∞} (w : Sphere)
    (ht : timeSup (fun s => leafLp F g w s t
      (vectorSize g (F.dP g w (F.a g w)))) ≤ A) :
    MixedEstimate F g w t (vectorSize g (F.dP g w (F.a g w))) (A * 2) :=
  MixedEstimate.of_leaf H (FirstNormal.Bulk.p_continuous H w) ht

include hfirst in
theorem W_action (hf : Regular S f) (ht : MixedEstimate F g w t (vectorSize g (F.dP g w f)) A) :
    MixedEstimate F g w t (fun x => Dₓ f S x (W x)) (C * A) := by
  have hw := H.inverse.regular_W H.ambient d
  refine MixedEstimate.mono H
    (MixedEstimate.left_bound H ht (FirstNormal.Bulk.W_continuous H d) hfirst.normal)
    (action_smooth hf hw).continuousOn ?_
  intro y hy
  exact (VectorTrace.Elliptic.scalar_tangent_le H hy (W y) (FirstNormal.W_tangent H d hy)
    f).trans_eq (mul_comm _ _)

include hM in
theorem Z_action (ht : timeSup (fun s => leafLp F g w s t (vectorSize g p)) ≤ A)
    (hq : timeSup (fun s => leafLp F g w s t q) ≤ A) (ht₁ : 1 ≤ t) :
    MixedEstimate F g w t (fun x => Dₓ a S x (Z x)) (m * (A * 2 + A * 2)) := by
  have hz := H.inverse.regular_Z H.ambient d
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hv := MixedEstimate.of_leaf H ((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn hq
  have hh := MixedEstimate.add H (p_area H w ht) (MixedEstimate.abs H hv) ht₁
  refine MixedEstimate.mono H
    (MixedEstimate.left_bound H hh (LapseMultipliers.size_continuous H hz.smooth.continuousOn)
      hM.normal) (action_smooth ha hz).continuousOn ?_
  intro y hy
  have hl := form_le (H.ambient.data.positive y) (F.gradScalar g w a y) (Z y)
  rw [F.scalar_musical H.ambient.data.positive,mul_comm] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (FirstTheta.Bounds.gradient_point H w hy)
    (Real.sqrt_nonneg _))

include hfirst

theorem theta_term (hf : Regular S f)
    (ht : MixedEstimate F g w 4 (vectorSize g (F.dP g w f)) A) :
    MixedEstimate F g w 2 (fun x => F.theta g w x (W x) (F.dP g w f x)) (C * (A₀*A)) := by
  have he := MixedEstimate.four_four H (FirstNormal.Bulk.theta_continuous H w)
    (Factors.theta_four H w) ht
  refine MixedEstimate.mono H
    (MixedEstimate.left_bound H he (FirstNormal.Bulk.W_continuous H d) hfirst.normal)
    (theta_smooth H d hf).continuousOn ?_
  intro x _
  have hh := VectorTrace.Elliptic.covTwo_le (H.ambient.data.positive x) (θ x) (W x) (F.dP g w f x)
  rw [VectorTrace.Elliptic.covTwo_theta,Phase.thetaForm_apply] at hh
  exact hh.trans_eq (by unfold magnitude vectorSize; ring)

theorem v_sup : stripSup F w v ≤ C :=
  hfirst.v_sup.trans (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit))

end Operator
end Curvature.Initial.ForcedStrip.SecondLapse
