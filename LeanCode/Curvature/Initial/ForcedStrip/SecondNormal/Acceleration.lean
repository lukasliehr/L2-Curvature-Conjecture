import Curvature.Initial.ForcedStrip.SecondNormal.Acceleration.Rate

/-!
# Acceleration estimates for the second normal variation

Lemma 49.26 (`st:initial-angular:Z-bounds`), part 1. The same constant
works for both acceleration fields. Only the original leaf constant
and the selected first estimate enter its definition. The mixed fourth
norm uses the area on each graph leaf.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field)
open Low (vectorSize)
open Forcing (MixedEstimate)
open FirstNormal.Bulk (Estimate)
open Acceleration (baseRate rate)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

namespace Acceleration

def allowance (L G C : ℝ≥0∞) :=
  2 * (29*L) + 2 * (8*L) + 2*L*2 + baseRate L +
    (C + 8*L*C) + (L*C + L*2*C) + rate L C C C L G C

theorem finite (CL C₁ : ℝ) :
    allowance (ENNReal.ofReal CL) (ENNReal.ofReal (FirstNormal.gradientCost CL))
      (ENNReal.ofReal C₁) < ⊤ := by
  unfold allowance rate baseRate
  finiteness

private theorem pieces (L G C e : ℝ≥0∞) (he : e ≤ 1) :
    let Z := L*e
    let D := C*e
    let K := allowance L G C * e
    2 * (29*Z) ≤ K ∧ 2 * (8*Z) ≤ K ∧ 2*Z*2 ≤ K ∧ baseRate Z ≤ K ∧
    D + 8*Z*C ≤ K ∧ L*D + Z*2*C ≤ K ∧ rate L C C C L G C * e ≤ K := by
  intro Z D K
  have hz : baseRate Z ≤ baseRate L * e := baseRate_le L e he
  unfold K allowance
  simp only [add_mul]
  refine ⟨?_,?_,?_,?_,?_,?_,le_add_self⟩
  · unfold Z
    rw [← mul_assoc (29:ℝ≥0∞),← mul_assoc]
    exact le_self_add.trans <| le_self_add.trans <| le_self_add.trans <|
      le_self_add.trans <| le_self_add.trans le_self_add
  · unfold Z
    rw [← mul_assoc (8:ℝ≥0∞),← mul_assoc]
    exact le_add_self.trans <| le_self_add.trans <| le_self_add.trans <|
      le_self_add.trans <| le_self_add.trans le_self_add
  · have hh : 2*Z*2 = 2*L*2*e := by unfold Z; ring
    exact hh.le.trans <| le_add_self.trans <| le_self_add.trans <|
      le_self_add.trans <| le_self_add.trans le_self_add
  · exact hz.trans <| le_add_self.trans <| le_self_add.trans <| le_self_add.trans le_self_add
  · have hh : D + 8*Z*C = C*e + 8*L*C*e := by unfold Z D; ring
    exact hh.le.trans <| le_add_self.trans <| le_self_add.trans le_self_add
  · have hh : L*D + Z*2*C = L*C*e + L*2*C*e := by unfold Z D; ring
    exact hh.le.trans <| le_add_self.trans le_self_add

end Acceleration

def accelerationCost (CL C₁ : ℝ) :=
  CL + C₁ + (Acceleration.allowance (ENNReal.ofReal CL)
    (ENNReal.ofReal (FirstNormal.gradientCost CL)) (ENNReal.ofReal C₁)).toReal

theorem accelerationCost_pos {CL C₁ : ℝ} (hc : 1 ≤ CL) (hC : 0 ≤ C₁) :
    0 < accelerationCost CL C₁ :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hc) hC)
    ENNReal.toReal_nonneg

variable {τ : Types} {CL ε C₁ : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {d : Direction w} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (hfirst : First.Output F g w d ε C₁)

local notation "α" => F.alpha g w
local notation "β" => F.δα w g d 1
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "C" => ENNReal.ofReal C₁
local notation "D" => (C * ENNReal.ofReal ε)
local notation "L" => ENNReal.ofReal CL
local notation "G" => ENNReal.ofReal (FirstNormal.gradientCost CL)
local notation "K" => (ENNReal.ofReal (accelerationCost CL C₁) * ENNReal.ofReal ε)

include H hsmall hfirst

private theorem common :
    2 * (29*Z) ≤ K ∧ 2 * (8*Z) ≤ K ∧ 2*Z*2 ≤ K ∧ baseRate Z ≤ K ∧
    D + 8*Z*C ≤ K ∧ L*D + Z*2*C ≤ K ∧ rate L C C C L G C * ENNReal.ofReal ε ≤ K := by
  have hc := H.ambient.constant
  have hc' : 1 ≤ C₁ := ENNReal.one_le_ofReal.mp ((FirstNormal.M₁_one H d).trans hfirst.normal)
  have he : ε ≤ 1 := by nlinarith only [hc,hsmall,H.ambient.positive]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := Acceleration.pieces L G C (ENNReal.ofReal ε)
    (ENNReal.ofReal_le_one.mpr he)
  have hh : Acceleration.allowance L G C ≤ ENNReal.ofReal (accelerationCost CL C₁) := by
    rw [accelerationCost,ENNReal.ofReal_add (by linarith : 0 ≤ CL + C₁)
      ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (Acceleration.finite CL C₁).ne]
    exact le_add_self
  have hb := mul_le_mul_left hh (ENNReal.ofReal ε)
  rw [ENNReal.ofReal_mul (zero_le_one.trans hc)]
  exact ⟨h₁.trans hb,h₂.trans hb,h₃.trans hb,h₄.trans hb,h₅.trans hb,h₆.trans hb,h₇.trans hb⟩

theorem alpha_two : Estimate F g w 2 (vectorSize g α) K := by
  have h := Acceleration.base_two H hsmall w
  exact ⟨h.continuous,h.bound.trans (common H hsmall hfirst).1⟩

theorem alpha_four : Estimate F g w 4 (vectorSize g α) K := by
  have h := Acceleration.base_four H hsmall w
  exact ⟨h.continuous,h.bound.trans (common H hsmall hfirst).2.1⟩

theorem alpha_mixed : MixedEstimate F g w 4 (vectorSize g α) K :=
  (Acceleration.base_mixed H hsmall w).enlarge (common H hsmall hfirst).2.2.1

theorem alpha_derivative : Estimate F g w 2 (F.vectorPLength g w α) K := by
  have h := Acceleration.base_derivative H hsmall w
  exact ⟨h.continuous,h.bound.trans (common H hsmall hfirst).2.2.2.1⟩

theorem delta_two : Estimate F g w 2 (vectorSize g β) K := by
  have h := Acceleration.variation_two H hsmall hfirst
  exact ⟨h.continuous,h.bound.trans (common H hsmall hfirst).2.2.2.2.1⟩

theorem delta_four : Estimate F g w 4 (vectorSize g β) K := by
  have h := Acceleration.variation_four H hsmall hfirst
  exact ⟨h.continuous,h.bound.trans (common H hsmall hfirst).2.2.2.2.1⟩

theorem delta_mixed : MixedEstimate F g w 4 (vectorSize g β) K :=
  (Acceleration.variation_mixed H hfirst).enlarge (common H hsmall hfirst).2.2.2.2.2.1

theorem delta_derivative : Estimate F g w 2 (F.vectorPLength g w β) K := by
  have h := Acceleration.variation_derivative H hsmall hfirst
  exact ⟨h.continuous,h.bound.trans (common H hsmall hfirst).2.2.2.2.2.2⟩

end Curvature.Initial.ForcedStrip.SecondNormal
