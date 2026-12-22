import Curvature.Initial.CoreAgreement.Arrays
import Curvature.Initial.ForcedStrip.Second
import Curvature.Initial.ForcedStrip.FirstNormal.Derivative.Inputs

/-!
# All-level strip estimates for the core traces

The area norms of the ambient lapse gradient and of the tangential
gradient of each angular variation use the actual closed interval.
The latter two squared norms add before the square root is taken.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CoreTraces
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open CoreAgreement (direction)
open ForcedStrip
open ForcedStrip.Norms (leafLp timeSup)
open ForcedStrip.Low (vectorSize)
open Continuity (times)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

private theorem square_eq (v : Plane → ℝ) (μ : Measure Plane) :
    eLpNorm v 2 μ ^ 2 = ∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := μ) (p := 2) two_ne_zero

theorem square_sum (v : Fin 2 → Plane → ℝ) (hv : ∀ i, Measurable (v i))
    (μ : Measure Plane) :
    eLpNorm (fun y => √(∑ i, v i y ^ 2)) 2 μ ^ 2 =
      ∑ i, eLpNorm (v i) 2 μ ^ 2 := by
  have he (y : Plane) : ‖√(∑ i, v i y ^ 2)‖ₑ ^ 2 = ∑ i, ‖v i y‖ₑ ^ 2 := by
    simp only [← ofReal_norm,Real.norm_eq_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
      Real.sq_sqrt (by positivity : 0 ≤ ∑ i, v i y ^ 2),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp_rw [square_eq,he]
  exact lintegral_finsetSum _ (fun i _ => (hv i).enorm.pow_const 2)

theorem angular_sum {v : Fin 2 → Plane → ℝ} (hv : ∀ i, Measurable (v i))
    {μ : Measure Plane} {M : ℝ} (h : ∀ i, eLpNorm (v i) 2 μ ≤ ENNReal.ofReal M) :
    eLpNorm (fun y => √(∑ i, v i y ^ 2)) 2 μ ≤ ENNReal.ofReal (√2 * M) := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [square_sum v hv]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ zero_le (h i) 2).trans_eq ?_
  rw [Fin.sum_univ_two,← two_mul,ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]
  norm_num

def singleCost (CL : ℝ) := 12 * CL * First.constant CL

def cost (CL : ℝ) := max CL (√2 * singleCost CL)

variable {CL ε : ℝ}

theorem single_nonneg (hc : 1 ≤ CL) : 0 ≤ singleCost CL :=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hc)) (First.constant_pos hc).le

theorem cost_one (hc : 1 ≤ CL) : 1 ≤ cost CL := hc.trans (le_max_left ..)

variable {g k : Field} {F : Phase} {τ : Types} {w : Sphere}
    (H : Datum τ CL ε g k F) (hs : ε ≤ Second.threshold CL)

def tangent (F : Phase) (g : Field) (w : Sphere) (i : Fin 2) :=
  vectorSize g (F.dP g w (F.v w g (direction w i)))

def roundLength (F : Phase) (g : Field) (w : Sphere) (x : Ambient) :=
  √(∑ i, tangent F g w i x ^ 2)

include H

theorem strip_lapse (w : Sphere) (s : ℝ) (ht : s ∈ times 2) :
    leafLp F g w s 2 (vectorSize g (F.gradScalar g w (F.a g w))) ≤
      ENNReal.ofReal (cost CL * ε) :=
  ((le_iSup₂_of_le s ht le_rfl).trans (FirstNormal.grad_a_sup H w)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) H.ambient.positive.le))

theorem tangent_continuous (w : Sphere) (i : Fin 2) (s : ℝ) (ht : s ∈ times 2) :
    Continuous (F.pullScalar w (tangent F g w i) s) :=
  (FirstNormal.gradient_continuous H (H.inverse.regular_v H.ambient
    (direction w i))).comp_continuous (F.chart w ht).1.continuous
      (fun _ => F.mem w ⟨ht,trivial⟩)

include hs

theorem strip_single (w : Sphere) (i : Fin 2) (s : ℝ) (ht : s ∈ times 2) :
    leafLp F g w s 2 (tangent F g w i) ≤ ENNReal.ofReal (singleCost CL * ε) := by
  have hc := H.ambient.constant
  have hp := First.constant_pos hc
  have hm := FirstNormal.gradient_sup_aux H (First.small hc (Second.first hs)) (direction w i)
  have he := (First.estimate H (Second.first hs) (direction w i)).lapse
  refine ((le_iSup₂_of_le s ht le_rfl).trans hm).trans ((mul_le_mul_right he _).trans_eq ?_)
  rw [singleCost,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),← mul_assoc (12 * ENNReal.ofReal CL)]
  norm_num

theorem strip_angular (w : Sphere) (s : ℝ) (ht : s ∈ times 2) :
    leafLp F g w s 2 (roundLength F g w) ≤ ENNReal.ofReal (cost CL * ε) := by
  have he := H.ambient.positive.le
  have hv := angular_sum (v := fun i => F.pullScalar w (tangent F g w i) s)
    (fun i => (tangent_continuous H w i s ht).measurable)
    (fun i => strip_single H hs w i s ht)
  rw [← mul_assoc] at hv
  exact hv.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) he))

end Curvature.Initial.CoreTraces
