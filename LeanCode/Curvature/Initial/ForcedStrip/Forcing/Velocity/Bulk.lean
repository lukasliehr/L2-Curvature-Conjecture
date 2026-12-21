import Curvature.Initial.ForcedStrip.Forcing.Velocity
import Curvature.Initial.ForcedStrip.Forcing.First.Strong
import Curvature.Initial.ForcedStrip.FirstNormal.Derivative

/-!
# Integrated remainder after separating the weak velocity terms

Lemma 49.16 (`st:initial-angular:r-forcing`), part 4. After the
r p cancellation all error terms are bounded in the geometric
second norm using only fourth norms, second norms and pointwise
suprema. Transfer the result to time and area with the original
lapse comparison.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Low (vectorSize)
open Norms (magnitude stripLp stripSup mixedLp)
open FirstNormal (derivativeCost gradientCost)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_derivative)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def remainderCost (CL : ℝ) :=
  32 * (194 + 24 * (derivativeCost CL + gradientCost CL) + 65) * CL

theorem remainderCost_pos {CL : ℝ} (hc : 1 ≤ CL) : 0 < remainderCost CL := by
  have hp := FirstNormal.derivativeCost_pos CL hc
  have hg := FirstNormal.gradientCost_one hc
  have hl := zero_lt_one.trans_le hc
  unfold remainderCost
  positivity

namespace Velocity

private theorem cost {CL ε : ℝ} (hc : 1 ≤ CL) (hs : CL*ε ≤ 1/2) (M A T : ℝ≥0∞) :
    let z := ENNReal.ofReal (CL*ε)
    let B := M + A + T
    let D := ENNReal.ofReal (derivativeCost CL)
    let G := ENNReal.ofReal (gradientCost CL)
    32 * (M * (z + (8*z)^2 + (8*z)*(8*z) + z + (8*z)^2) +
      (8*z + 8*z + 8*z) * (D*B + G*A) + A * ((8*z)*(8*z) + z)) ≤
      ENNReal.ofReal (remainderCost CL) * ENNReal.ofReal ε * B := by
  intro z B D G
  have hm : M ≤ B := le_self_add.trans le_self_add
  have ha : A ≤ B := le_add_self.trans le_self_add
  have hz : z ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have he : (8*z)^2 ≤ 64*z := by
    rw [mul_pow,show (8:ℝ≥0∞)^2 = 64 by norm_num]
    exact mul_le_mul_right (pow_le_of_le_one zero_le hz (by decide : (2:ℕ) ≠ 0)) _
  have he' : (8*z)*(8*z) ≤ 64*z := by rw [← sq]; exact he
  have h₁ : z + (8*z)^2 + (8*z)*(8*z) + z + (8*z)^2 ≤ 194*z :=
    (add_le_add (add_le_add_left (add_le_add (add_le_add_right he _) he') _) he).trans_eq
      (by ring)
  have h₂ : (8*z)*(8*z) + z ≤ 65*z := (add_le_add_left he' z).trans_eq (by ring)
  have hp := FirstNormal.derivativeCost_pos CL hc
  have hg := zero_lt_one.trans_le (FirstNormal.gradientCost_one hc)
  have hl := zero_lt_one.trans_le hc
  refine (mul_le_mul_right (add_le_add (add_le_add (mul_le_mul' hm h₁)
    (mul_le_mul_right (add_le_add_right (mul_le_mul_right ha G) (D*B)) _))
    (mul_le_mul' ha h₂)) 32).trans_eq ?_
  unfold remainderCost z D G
  simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_add,ENNReal.ofReal_ofNat]
  ring

end Velocity

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hs : CL*ε ≤ 1/2) (d : Direction w)
local notation "W" => F.W w g d
local notation "U" => F.vectorN g w W
local notation "p" => F.dP g w (F.a g w)
local notation "v" => F.v w g d
local notation "t" => F.dP g w v
local notation "θ" => F.thetaArray g w
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "M" => F.M₁ w g d
local notation "A" => F.A₁ w g d
local notation "T" => F.firstThetaSize w g d
local notation "B" => (M + A + T)
local notation "K" => (ENNReal.ofReal (remainderCost CL) * ENNReal.ofReal ε * B)

include H

theorem Velocity.dp_two (w : Sphere) :
    Estimate F g w 2 (vectorSize g (F.vectorN g w (F.dP g w (F.a g w)))) Z :=
  ⟨LapseMultipliers.normal_continuous H ((H.inverse.joint_dP_a H.ambient).restrict w),
    (LapseMultipliers.low H w).2.2.1⟩

include hs

theorem Velocity.U_four :
    Estimate F g w 4 (vectorSize g U) (ENNReal.ofReal (derivativeCost CL) * B) := by
  refine ⟨LapseMultipliers.normal_continuous H (H.inverse.regular_W H.ambient d),
    le_trans (eLpNorm_mono_ae ?_) (FirstNormal.derivative_four_coarse H hs d)⟩
  filter_upwards [ae_restrict_mem (μ := Continuity.dV g) (Volume.closed w F).measurableSet] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ vectorSize g U x from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ F.vectorDLength g w W x from Real.sqrt_nonneg _)]
  apply le_of_sq_le_sq _ (show 0 ≤ F.vectorDLength g w W x from Real.sqrt_nonneg _)
  rw [LapseMultipliers.derivative_sq H hx]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem remainder_bulk : Estimate F g w 2 (vectorSize g (remainder F g w d)) K := by
  have h₂ : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have h₄ : (1:ℝ≥0∞) ≤ 4 := by norm_num
  have hp : Estimate F g w 4 (vectorSize g p) (8*Z) :=
    ⟨p_continuous H w,FirstNormal.p_strip_four H hs w⟩
  have hq := FirstTheta.Bounds.q_four H hs w
  have hm := FirstTheta.Bounds.theta_four H hs w
  have hu := Velocity.U_four H hs d
  have ht : Estimate F g w 4 (vectorSize g t) (ENNReal.ofReal (gradientCost CL)*A) :=
    ⟨FirstNormal.gradient_continuous H (H.inverse.regular_v H.ambient d),
      FirstNormal.gradient_four H hs d⟩
  have hd := Velocity.dp_two H w
  have hw := (((((theta_derivative H w).add hq.sq h₂).add (hq.product hp) h₂).add hd h₂).add
    hp.sq h₂).left (W_continuous H d)
  have hh := (((hm.add hq h₄).add hp h₄).product (hu.add ht h₄))
  have hv := ((hq.product hp).add hd h₂).left (H.inverse.regular_v H.ambient d).smooth.continuousOn.abs
  have he : stripSup F w (fun x => |v x|) ≤ A := by
    simp only [stripSup,← Real.norm_eq_abs,enorm_norm]
    exact le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hc : Estimate F g w 2 (fun x => |v x| * (|F.q g w x| * vectorSize g p x +
      vectorSize g (F.vectorN g w p) x)) (A * ((8 * Z) * (8 * Z) + Z)) :=
    ⟨hv.continuous,hv.bound.trans (mul_le_mul_left he _)⟩
  have hj := (((hw.add hh h₂).add hc h₂).scale 32)
  norm_num only [Nat.cast_ofNat] at hj
  refine ⟨LapseMultipliers.size_continuous H (remainder_continuous H d),?_⟩
  exact (hj.compare («v» := vectorSize g (remainder F g w d)) (fun _ _ => Real.sqrt_nonneg _)
    (fun x hx => remainder_le H d hx (Volume.half H w hs x hx))).trans
      (Velocity.cost H.ambient.constant hs M A T)

theorem remainder_mixed : mixedLp F g w 2 2 (vectorSize g (remainder F g w d)) ≤ 2 * K :=
  First.mixed_two H hs (remainder_bulk H hs d)

end Curvature.Initial.ForcedStrip.Forcing
