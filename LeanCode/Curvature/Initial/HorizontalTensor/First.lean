import Curvature.Initial.HorizontalTensor.Derivative
import Curvature.Initial.HorizontalTensor.Coefficient

/-!
# Recovering the first horizontal Sobolev norm

Finiteness follows first from the individual boundedness of the
connection. For the uniform estimate use fourth-power interpolation
and Young's inequality without dividing by the size of the field.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalTensor
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open ForcedStrip
open ForcedStrip (Phase Types Slot AmbientTensor)
open ForcedStrip.Norms (Horizontal Represents size leafLp)
open ForcedStrip.Leaf (ComplexField Columns part combined pull tensorSize lpRow SmoothRow
  MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow FirstOrderGraph Completed)
open HorizontalCalculus (LeafData symbols)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

open HorizontalCalculus (smooth_pull)
open HorizontalCalculus.Component (length length_pos interpolationCost)
open Norms (count)

variable {u : ComplexField r t}

private theorem absorb {A B H L M Y K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hh : H ≤ L * (A+B) + M * Y)
    (hi : Y^4 ≤ K * A^2 * H^2) :
    H ≤ (2 * L + M^2 * √K) * (A+B) := by
  have h₁ : Y^2 ≤ √K * A * H := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hK,← pow_mul]
    exact hi
  have h₂ : (M*Y)^2 ≤ M^2 * √K * (A+B) * H := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
    have he := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M) (Real.sqrt_nonneg K)) hB) hH
    linarith only [he]
  have h₃ : 2 * (M*Y) ≤ M^2 * √K * (A+B) + H := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith only [h₂,sq_nonneg (M^2 * √K * (A+B) - H)]
  linarith only [hh,h₃]

include h

theorem preliminary (hu : SmoothRow F w s u) (hf : lpRow F g w s 2 u < ⊤)
    (hd : columnNorm F g w s (derivativeColumns F g w u) < ⊤) :
    hRow F w s 1 u ≤ ENNReal.ofReal (count r t) *
      (ENNReal.ofReal (length r t) * lpRow F g w s 2 u +
        ENNReal.ofReal (gradCost r t) * (4 * columnNorm F g w s (derivativeColumns F g w u) +
          eLpNorm (residual g F w s u) 2 volume)) := by
  have he := residual_finite h hu hf
  let R := ENNReal.ofReal (length r t) * lpRow F g w s 2 u +
    ENNReal.ofReal (gradCost r t) * (4 * columnNorm F g w s (derivativeColumns F g w u) +
      eLpNorm (residual g F w s u) 2 volume)
  have hh (i : Slot r t) : size 1 (pull F w s (u i)) ≤ R := by
    have hl := HorizontalCalculus.Component.le h u (by norm_num : (1:ℝ≥0∞) ≤ 2) i
    have hg := gradient_bound h hu i
    refine (scalar_first ((smooth_pull h (hu i)).of_le (by simp))
      (hl.trans_lt (by finiteness)) (hg.trans_lt (by finiteness))).trans (add_le_add hl hg)
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,ENNReal.ofReal_natCast]

theorem finite_first (hu : SmoothRow F w s u) (hf : lpRow F g w s 2 u < ⊤)
    (hd : columnNorm F g w s (derivativeColumns F g w u) < ⊤) : hRow F w s 1 u < ⊤ := by
  have hr := residual_finite h hu hf
  exact (preliminary h hu hf hd).trans_lt (by finiteness)

theorem intermediate (hu : SmoothRow F w s u) (hf : lpRow F g w s 2 u < ⊤)
    (hd : columnNorm F g w s (derivativeColumns F g w u) < ⊤) :
    hRow F w s 1 u ≤ ENNReal.ofReal (valueCost r t) *
      (lpRow F g w s 2 u + columnNorm F g w s (derivativeColumns F g w u)) +
      ENNReal.ofReal (productCost C r t) * lpRow F g w s 4 u := by
  have hc := zero_lt_one.trans_le h.one
  have hv := count_pos r t
  have hl := length_pos r t
  have hj := gradCost_pos r t
  have ha : lpRow F g w s 2 u ≤ lpRow F g w s 2 u +
      columnNorm F g w s (derivativeColumns F g w u) := le_self_add
  have hb : columnNorm F g w s (derivativeColumns F g w u) ≤ lpRow F g w s 2 u +
      columnNorm F g w s (derivativeColumns F g w u) := le_add_self
  refine (preliminary h hu hf hd).trans ((mul_le_mul_right (add_le_add
    (mul_le_mul_right ha _) (mul_le_mul_right (add_le_add
      (mul_le_mul_right hb _) (residual_four h hu)) _)) _).trans_eq ?_)
  rw [valueCost,productCost,ENNReal.ofReal_mul hv.le,ENNReal.ofReal_mul hv.le,
    ENNReal.ofReal_add hl.le (by positivity),ENNReal.ofReal_mul hj.le,ENNReal.ofReal_mul hj.le,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  ring

theorem first (hu : SmoothRow F w s u) (hf : lpRow F g w s 2 u < ⊤)
    (hd : columnNorm F g w s (derivativeColumns F g w u) < ⊤) :
    hRow F w s 1 u ≤ ENNReal.ofReal (cost C r t) *
      (lpRow F g w s 2 u + columnNorm F g w s (derivativeColumns F g w u)) := by
  have hm := finite_first h hu hf hd
  have hy : lpRow F g w s 4 u < ⊤ := (fourth h hu hm).trans_lt (by finiteness)
  have hi := HorizontalCalculus.Component.interpolation h u (smooth_measurable h.time hu) hm
  have hh := ENNReal.toReal_mono (by finiteness) (intermediate h hu hf hd)
  have hk := ENNReal.toReal_mono (by finiteness) hi
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_add hf.ne hd.ne,ENNReal.toReal_ofReal (valueCost_pos _ _).le,
    ENNReal.toReal_ofReal (productCost_pos h.one _ _).le] at hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal
    (interpolationCost_pos r t).le] at hk
  have he := absorb ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (interpolationCost_pos r t).le hh hk
  rw [← ENNReal.toReal_le_toReal hm.ne (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (zero_le_one.trans (cost_one ..)),ENNReal.toReal_add hf.ne hd.ne]
  exact he.trans (mul_le_mul_of_nonneg_right (first_cost ..) (by positivity))

end Curvature.Initial.HorizontalTensor
