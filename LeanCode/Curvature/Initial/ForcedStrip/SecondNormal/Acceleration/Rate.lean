import Curvature.Initial.ForcedStrip.SecondNormal.Acceleration.Low

/-!
# Integrating the tangential derivative of the acceleration variation

For Lemma 49.26 (`st:initial-angular:Z-bounds`), part 1, pair the
fourth norms only after isolating each product in the differentiated
identity. A derivative on q, p or the projected gradient of v stays
in the second norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Acceleration
open Angular (Sphere)
open Parabolic.Graph (Field)
open Low (vectorSize)
open Norms (stripSup)
open FirstNormal.Bulk (Estimate W_continuous p_four dN_four dp_two)
open FirstNormal (gradientCost)

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def baseRate (Z : ℝ≥0∞) := 2 * (2 * (29*Z) + 4*(8*Z)^2)

def rate (Z D M A L G C : ℝ≥0∞) :=
  4 * (((Z*M + 8*Z*D) + ((D*(8*Z) + M*(29*Z)) + M*(8*Z)*Z)) +
    (8*Z*(D + 8*Z*C) + (G*D*(2*(8*Z)) + A*baseRate Z) + 2*L^2*D))

theorem baseRate_le (L e : ℝ≥0∞) (he : e ≤ 1) :
    baseRate (L*e) ≤ baseRate L * e := by
  have hh : e^2 ≤ e := pow_le_of_le_one zero_le he (by decide)
  unfold baseRate
  rw [← mul_assoc (8:ℝ≥0∞),mul_pow]
  exact (mul_le_mul_right (add_le_add_right
    (mul_le_mul_right (mul_le_mul_right hh _) _) _) _).trans_eq (by ring)

theorem rate_le {L G C M A e : ℝ≥0∞} (he : e ≤ 1) (hm : M ≤ C) (ha : A ≤ C*e) :
    rate (L*e) (C*e) M A L G C ≤ rate L C C C L G C * e := by
  have hl : L*e ≤ L := mul_le_of_le_one_right zero_le he
  have hc : C*e ≤ C := mul_le_of_le_one_right zero_le he
  have ha' := ha.trans hc
  have hh := baseRate_le L e he
  calc
    _ ≤ 4 * (((L*e*C + 8*(L*e)*C) + ((C*e*(8*L) + C*(29*(L*e))) + C*(8*(L*e))*L)) +
      (8*(L*e)*(C + 8*L*C) + (G*(C*e)*(2*(8*L)) + C*(baseRate L*e)) + 2*L^2*(C*e))) := by
      unfold rate
      gcongr
    _ = _ := by unfold rate; ring

variable {τ : Types} {CL ε C₁ : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {d : Direction w} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (hfirst : First.Output F g w d ε C₁)
local notation "α" => F.alpha g w
local notation "β" => F.δα w g d 1
local notation "W" => F.W w g d
local notation "v" => F.v w g d
local notation "t" => F.dP g w v
local notation "q" => F.q g w
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "C" => ENNReal.ofReal C₁
local notation "D" => (C * ENNReal.ofReal ε)
local notation "L" => ENNReal.ofReal CL
local notation "G" => ENNReal.ofReal (gradientCost CL)

include H hsmall hfirst

theorem variation_derivative :
    Estimate F g w 2 (F.vectorPLength g w β) (rate L C C C L G C * ENNReal.ofReal ε) := by
  have h₂ : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hw := W_continuous H d
  have hp := p_four H hsmall w
  have hdw := SecondLapse.Factors.W_four H hfirst
  have hn := dN_four H w
  have hdp := dp_two H hsmall w
  have hq := FirstTheta.Bounds.q_four H hsmall w
  have hdq : Estimate F g w 2 (vectorSize g (F.dP g w q)) Z :=
    ⟨LapseMultipliers.dPq_continuous H,(LapseMultipliers.low H w).2.2.2.1⟩
  have hα := base_four H hsmall w
  have hβ := variation_four H hsmall hfirst
  have ht : Estimate F g w 4 (vectorSize g t) (G*D) :=
    ⟨FirstNormal.gradient_continuous H (H.inverse.regular_v H.ambient d),
      (FirstNormal.gradient_four H hsmall d).trans (mul_le_mul_right hfirst.lapse _)⟩
  have hdα := (base_derivative H hsmall w).left
    (H.inverse.regular_v H.ambient d).smooth.continuousOn.abs
  have hdt := derivative_gradient H hsmall hfirst
  have h₁ := (hdq.right hw).add (hq.product hdw) h₂
  have h₃ := ((hdw.product hp).add (hdp.left hw) h₂).add ((hp.left hw).product hn) h₂
  have h₄ := ((hp.product hβ).add ((ht.product hα).add hdα h₂) h₂).add hdt h₂
  have hh := (((h₁.add h₃ h₂).add h₄ h₂).scale 4)
  norm_num only [Nat.cast_ofNat] at hh
  have he : rate Z D (F.M₁ w g d) (stripSup F w (fun x => |v x|)) L G C ≤
      rate L C C C L G C * ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
    refine rate_le (ENNReal.ofReal_le_one.mpr H.ambient.unit) hfirst.normal ?_
    simpa only [stripSup,← Real.norm_eq_abs,enorm_norm] using hfirst.v_sup
  refine ⟨LapseMultipliers.tangent_continuous H (regular_alpha H d 1),?_⟩
  exact (hh.compare (fun _ _ => Real.sqrt_nonneg _)
    (fun x hx => delta_point H d hx (Volume.half H w hsmall x hx))).trans he

end Curvature.Initial.ForcedStrip.SecondNormal.Acceleration
