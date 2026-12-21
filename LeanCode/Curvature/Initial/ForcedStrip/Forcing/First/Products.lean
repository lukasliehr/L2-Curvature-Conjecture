import Curvature.Initial.ForcedStrip.Forcing.First.Pointwise
import Curvature.Initial.ForcedStrip.Forcing.First.Cost

/-!
# Strong products in the first forcing

Lemma `st:initial-angular:r-forcing`. Use the first threshold only.
The factor containing the inverse lapse squared is controlled
by a scalar supremum and the actual leaf Laplacian.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing.First
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times frame length dV ricciLength)
open Norms (timeMeasure timeLp leafH mixedH leafLp stripLp mixedLp magnitude stripSup)
open FirstNormal.Bulk (Estimate W_continuous p_continuous k_four dN_four full_tensor regular_k)
open VectorTrace (covTwo)
open VectorTrace.Elliptic (covTwo_theta)
open VectorTrace.Elliptic (leaf_length normal_length covTwo_le linear_le form_le)
open FirstNormal (vector_direction_le tensor_direction_le)
open Low (vectorSize kArray)
set_option maxHeartbeats 610000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hs : CL*ε ≤ 1/2) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "G" => F.gradScalar g w a
local notation "p" => F.dP g w a
local notation "v" => F.v w g d
local notation "q" => F.q g w
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "E" => F.laplaceP g w a
local notation "A" => ENNReal.ofReal (CL*ε)
local notation "C" => ENNReal.ofReal CL
local notation "M" => F.M₁ w g d
local notation "Z" => F.A₁ w g d
local notation "Y" => F.firstThetaSize w g d
local notation "B" => (M + Z + Y)
local notation "δ" => ENNReal.ofReal ε

include H hs

theorem E_two (w : Sphere) :
    Estimate F g w 2 (F.laplaceP g w (F.a g w)) (2 * (29*A)) :=
  laplace_two H ((H.inverse.joint_a H.ambient).restrict w) (FirstTheta.hessian_a H hs w)

theorem laplace_v_two :
    Estimate F g w 2 (F.laplaceP g w v) (2 * (2*C*mixedH F w 2 2 v)) :=
  laplace_two H (H.inverse.regular_v H.ambient d) (FirstTheta.hessian_v H hs d)

theorem p_two (w : Sphere) :
    Estimate F g w 2 (vectorSize g (F.dP g w (F.a g w))) (29*A) :=
  ⟨p_continuous H w,le_self_add.trans (LapseMultipliers.energy H w hs)⟩

theorem p_four (w : Sphere) :
    Estimate F g w 4 (vectorSize g (F.dP g w (F.a g w))) (8*A) :=
  ⟨p_continuous H w,FirstNormal.p_strip_four H hs w⟩

theorem principal_two : Estimate F g w 2 (principal F g w d) (232 * A * Z) := by
  let m := fun x => ((a x)⁻¹)^2 * v x
  have hc : ContinuousOn m (F.S w) :=
    ((inv_continuous H w).pow 2).mul (H.inverse.regular_v H.ambient d).smooth.continuousOn
  have hm : stripSup F w m ≤ 4*Z := by
    have hu : stripSup F w v ≤ Z :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
    refine iSup₂_le fun x hx => ?_
    have hi := LapseMultipliers.inv_bound H w hs hx
    have hb : ‖(a x)⁻¹ ^ 2‖ₑ ≤ 4 := by
      rw [← ofReal_norm,Real.norm_of_nonneg (sq_nonneg _)]
      exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hi.1.le hi.2 2)).trans_eq (by norm_num)
    rw [show m x = ((a x)⁻¹)^2 * v x from rfl,enorm_mul]
    exact mul_le_mul' hb ((le_iSup₂_of_le x hx le_rfl).trans hu)
  have he := (E_two H hs w).left hc
  exact ⟨principal_continuous H d,he.bound.trans ((mul_le_mul_left hm _).trans_eq (by ring))⟩

theorem P_two : Estimate F g w 2 (P F g k w d) (ENNReal.ofReal (productCost CL) * δ * B) := by
  have ht : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hθ := FirstTheta.Bounds.theta_four H hs w
  have hp := p_four H hs w
  have hk := k_four H w
  have hT := FirstTheta.Bounds.variation_four H hs w d
  have hq := FirstTheta.Bounds.q_four H hs w
  have hw : Estimate F g w 4 (F.vectorDLength g w W)
      (ENNReal.ofReal (FirstNormal.derivativeCost CL)*B) :=
    ⟨LapseMultipliers.full_continuous H (H.inverse.regular_W H.ambient d),
      FirstNormal.derivative_four_coarse H hs d⟩
  have he := (((p_two H hs w).add ((hθ.product hp).scale 10) ht).add
    ((hk.product hp).scale 4) ht).left (W_continuous H d)
  have hh := ((he.add ((hT.product hq).scale 6) ht).add ((hθ.product hT).scale 18) ht).add
    ((hk.product hw).scale 2) ht
  norm_num only [Nat.cast_ofNat] at hh
  exact ⟨P_continuous H d,(compare hh (fun _ hx => P_point H hs d hx)).trans
    (product_cost H.ambient.constant hs M Z Y)⟩

end Curvature.Initial.ForcedStrip.Forcing.First
