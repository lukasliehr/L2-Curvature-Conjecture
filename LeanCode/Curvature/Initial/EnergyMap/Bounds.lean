import Curvature.Initial.EnergyMap.Cartesian

/-!
# From Cartesian to physical energy estimates

Lemma `st:fd091-1:energy`, step 3. Keep the four extended data
norms through the domain test. The inverse estimate is available
if either of the two second-order sizes is finite.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.EnergyMap
open Angular (Space)
open Sobolev (L2Class axis Hs)
open Sobolev.Homogeneous (Gradients)
open FIO (Scalar G H₁)
open FIO.Homogeneous (Dot First absolute Partials Hessian)
open FIO.Spectral (Energy energy_norm)
open FIO.Weights (pair pair_sq pair_surj)
open Inversion (values derivatives)

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

open EnergyComparison (E Eg Dg)
open Parabolic.Graph (Field)
open Inversion (Inputs Data Seed)
open CauchyRows (X X₂ Rows scale first cauchy annular tests smoothCore)

def cost (B : ℝ) := 4 * √2 * B

theorem upper {x y : ℝ≥0∞} (h : y ≤ 4 * x) : max x y ≤ 4 * x :=
  max_le (le_mul_of_one_le_left zero_le (by norm_num)) h

theorem lower {x y : ℝ≥0∞} (h : x / 4 ≤ y) : x ≤ 4 * min x y := by
  rw [mul_comm,← ENNReal.div_le_iff (by norm_num) (by norm_num)]
  refine le_min ?_ h
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
  exact le_mul_of_one_le_right zero_le (by norm_num)

theorem cost_eq {B : ℝ} (_hB : 1 ≤ B) :
    ENNReal.ofReal (cost B) = 4 * ENNReal.ofReal (√2 * B) := by
  rw [cost,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]

variable {g gbar : Field} {u : Seed} {R₀ B : ℝ} {D : Data g gbar u R₀} (a : Rows D B)

theorem output (x : X) (h : Eg g (synthesis a x) ≤ 4 * E (synthesis a x)) :
    max (E (synthesis a x)) (Eg g (synthesis a x)) ≤ ENNReal.ofReal (cost B) * ‖scale x‖ₑ := by
  refine (upper h).trans ?_
  rw [cost_eq a.one,mul_assoc,EnergyComparison.E_eq,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans a.one))]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (forward_le a x)) _

theorem input (z : Energy) (h : E z / 4 ≤ Eg g z) :
    ‖(synthesis a).symm z‖ₑ ≤ ENNReal.ofReal (cost B) * min (E z) (Eg g z) := by
  refine le_trans (b := ENNReal.ofReal (√2 * B) * E z) ?_ ?_
  · rw [EnergyComparison.E_eq,← ofReal_norm,← ofReal_norm,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans a.one))]
    exact ENNReal.ofReal_le_ofReal (inverse_le a z)
  rw [cost_eq a.one,mul_comm (4:ℝ≥0∞),mul_assoc]
  exact mul_le_mul_right (lower h) _

theorem output₂ (x : X₂)
    (h : Dg g (base (synthesis₂ a x)) ≤ 4 * EnergyComparison.D (base (synthesis₂ a x))) :
    max (EnergyComparison.D (base (synthesis₂ a x))) (Dg g (base (synthesis₂ a x))) ≤
      ENNReal.ofReal (cost B) * ‖CauchyRows.power x‖ₑ := by
  refine (upper h).trans ?_
  rw [cost_eq a.one,mul_assoc,D_base,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans a.one))]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (forward₂_le a x)) _

theorem norm_sum {v : FIO.H} {c : ℝ} (h : ∑ i, ‖v i‖ ≤ c) :
    (∑ i, ‖v i‖ₑ) ≤ ENNReal.ofReal c := by
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at he
  simpa only [ofReal_norm] using he

theorem inverse_size (w : E₂) :
    (∑ i, ‖CauchyRows.square (CauchyRows.power ((synthesis₂ a).symm w)) i‖ₑ) ≤
      ENNReal.ofReal (√2 * B) * EnergyComparison.D (base w) := by
  refine (norm_sum (v := CauchyRows.square (CauchyRows.power ((synthesis₂ a).symm w)))
    (inverse₂_le a w)).trans_eq ?_
  rw [D_base,ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans a.one)),
    ofReal_norm]

theorem input₂ (z : Energy) (h : EnergyComparison.D z / 4 ≤ Dg g z)
    (hf : EnergyComparison.D z < ⊤ ∨ Dg g z < ⊤) :
    ∃ x : X₂, CauchyRows.value x = (synthesis a).symm z ∧
      (∑ i, ‖CauchyRows.square (CauchyRows.power x) i‖ₑ) ≤
        ENNReal.ofReal (cost B) * min (EnergyComparison.D z) (Dg g z) := by
  have hd : EnergyComparison.D z < ⊤ := by
    refine (lower h).trans_lt (ENNReal.mul_lt_top (by norm_num) ?_)
    exact min_lt_iff.mpr hf
  obtain ⟨w,rfl⟩ := (base_iff z).mpr hd
  refine ⟨(synthesis₂ a).symm w,lift_inverse a w,(inverse_size a w).trans ?_⟩
  rw [cost_eq a.one,mul_comm (4:ℝ≥0∞),mul_assoc]
  exact mul_le_mul_right (lower h) _

end Curvature.Initial.EnergyMap
