import Curvature.Initial.ForcedStrip.FirstNormal.Derivative

/-!
# Constants for integrating the first Riccati variation

For `st:initial-angular:first-T`, use one factor of the smallness
bound only in the product of the full gradient and second form.
All the terms containing the unknown first angular norms keep an
explicit factor of the data size.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta
open FirstNormal (derivativeCost derivativeCost_pos)

def majorantCost (CL C : ℝ) :=
  C + 162 * CL + 136 * CL^3 + 8 * CL * derivativeCost CL

theorem majorantCost_pos {CL C : ℝ} (hCL : 1 ≤ CL) (hC : 0 ≤ C) :
    0 < majorantCost CL C := by
  have hc := zero_lt_one.trans_le hCL
  have hd := derivativeCost_pos CL hCL
  unfold majorantCost
  positivity

namespace Bounds

private theorem combine (L C R X e M A T : ℝ≥0∞) (hs : L*e ≤ 1) :
    let Z := L*e
    let B := M + A + T
    let Y := X + e*B
    C*Y + (2*L*X + A*(29*Z) + 16*Z*(8*(L^2*T)) +
      M*(Z + Z + Z + 16*Z*(8*Z))) + 8*Z*(R*B) + 8*(L^2*T)*Z ≤
      (C + 162*L + 136*L^3 + 8*L*R) * Y := by
  intro Z B Y
  have hz : Z + Z + Z + 16*Z*(8*Z) ≤ 131*Z := by
    have hu : 8 * Z ≤ 8 := mul_le_of_le_one_right zero_le hs
    exact (add_le_add_right (mul_le_mul_right hu (16*Z)) _).trans_eq (by ring)
  have he (K : ℝ≥0∞) (U V : ℝ≥0∞) (hu : U ≤ V) : K*U ≤ K*V := mul_le_mul_right hu _
  have hx : X ≤ Y := le_self_add
  have hm : e*M ≤ Y := (he e _ B (le_self_add.trans le_self_add)).trans le_add_self
  have ha : e*A ≤ Y := (he e _ B (le_add_self.trans le_self_add)).trans le_add_self
  have ht : e*T ≤ Y := (he e _ B le_add_self).trans le_add_self
  have hb : e*B ≤ Y := le_add_self
  calc
    _ ≤ C*Y + (2*L*X + A*(29*Z) + 16*Z*(8*(L^2*T)) +
        M*(131*Z)) + 8*Z*(R*B) + 8*(L^2*T)*Z :=
      add_le_add_left (add_le_add_left
        (add_le_add_right (add_le_add_right (mul_le_mul_right hz M) _) _) _) _
    _ = C*Y + (2*L*X + 29*L*(e*A) + 128*L^3*(e*T) + 131*L*(e*M)) +
        8*L*R*(e*B) + 8*L^3*(e*T) := by unfold Z; ring
    _ ≤ C*Y + (2*L*Y + 29*L*Y + 128*L^3*Y + 131*L*Y) +
        8*L*R*Y + 8*L^3*Y := by gcongr
    _ = _ := by ring

theorem cost_bound {CL C ε : ℝ} (hCL : 1 ≤ CL) (hC : 0 ≤ C) (hsmall : CL*ε ≤ 1/2)
    (X M A T : ℝ≥0∞) :
    let L := ENNReal.ofReal CL
    let Z := ENNReal.ofReal (CL*ε)
    let B := M + A + T
    let Y := X + ENNReal.ofReal ε * B
    ENNReal.ofReal C * Y + (2*L*X + A*(29*Z) + 16*Z*(8*(L^2*T)) +
      M*(Z + Z + Z + 16*Z*(8*Z))) + 8*Z*(ENNReal.ofReal (derivativeCost CL)*B) + 8*(L^2*T)*Z ≤
      ENNReal.ofReal (majorantCost CL C) * Y := by
  have hp := zero_lt_one.trans_le hCL
  have hd := derivativeCost_pos CL hCL
  have hs : ENNReal.ofReal (CL*ε) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  dsimp only
  rw [ENNReal.ofReal_mul hp.le] at hs ⊢
  refine (combine _ _ _ _ _ _ _ _ hs).trans_eq ?_
  rw [majorantCost,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hC (by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 8*CL by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 136),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 162),
    ENNReal.ofReal_pow hp.le]
  simp only [ENNReal.ofReal_ofNat]

end Bounds
end Curvature.Initial.ForcedStrip.FirstTheta
