import Curvature.Optical.Massive.Multiplier.Slices
import Curvature.Sharp.SquareSum.Real

/-!
# Summing positive-order Sobolev blocks in time

In `st:ff110-1:arrays` each block loses only a geometric factor
against the full Sobolev norm. Sum the resulting bounds on the bulk
time norms. This gives one constant for every finite list, including
the empty list, for any strictly positive order.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Arrays

open Sharp (X Cutoff H scale block realBlock)
open Sobolev (L2Class Hs)
open Heat.Parameter (Time completed)
open Hodge (intervalMeasure)

variable {s T₀ : ℝ} (C : Cutoff)

def bulkCost (s : ℝ) : ℝ := (14:ℝ)^s * (1-(2:ℝ)^(-s))⁻¹

private theorem ratio_lt (hs : 0 < s) : (2:ℝ)^(-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)

theorem one_le_bulkCost (hs : 0 < s) : 1 ≤ bulkCost s := by
  apply one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hs.le)
  exact one_le_inv₀ (sub_pos.mpr (ratio_lt hs)) |>.mpr
    (sub_le_self _ (by positivity))

private theorem unweight {u v : ℝ≥0∞} (hs : 0 < s) (j : ℕ)
    (h : ENNReal.ofReal (scale j ^ s) * u ≤ ENNReal.ofReal ((14:ℝ)^|s|) * v) :
    u ≤ ENNReal.ofReal ((14:ℝ)^s * ((2:ℝ)^(-s))^j) * v := by
  have he : ((2:ℝ)^(-s))^j * scale j ^ s = 1 := by
    rw [scale,← Real.rpow_natCast_mul (by norm_num),← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_add (by norm_num)]
    ring_nf
    exact Real.rpow_zero _
  rw [abs_of_pos hs] at h
  have H := mul_le_mul_right h (ENNReal.ofReal (((2:ℝ)^(-s))^j))
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),he,ENNReal.ofReal_one,one_mul,
    ← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_comm _ ((14:ℝ)^s)] at H
  exact H

private theorem sum_bound {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    (hs : 0 < s) (v : Time T₀ → U) (E : ℕ → Time T₀ → V)
    (h : ∀ j t, ENNReal.ofReal (scale j ^ s) * ‖E j t‖ₑ ≤
      ENNReal.ofReal ((14:ℝ)^|s|) * ‖v t‖ₑ) :
    Z .two (fun j t => ‖E j t‖ₑ) ≤
      ENNReal.ofReal (bulkCost s) * eLpNorm v 2 (intervalMeasure T₀) := by
  have hg := (hasSum_geometric_of_lt_one (by positivity) (ratio_lt hs)).mul_left ((14:ℝ)^s)
  have he : (∑' j : ℕ, ENNReal.ofReal ((14:ℝ)^s * ((2:ℝ)^(-s))^j)) =
      ENNReal.ofReal (bulkCost s) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hg.summable,hg.tsum_eq]
    rfl
  rw [← he,← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [T_two,eLpNorm_enorm (E j)]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := Real.toNNReal ((14:ℝ)^s * ((2:ℝ)^(-s))^j))
    (.of_forall fun t => unweight hs j (h j t)) 2

variable {W : Type*} [NormedAddCommGroup W]

theorem real_bulk [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (hs : 0 < s)
    {v : Time T₀ → Hs.realSpace s 2 W} (hv : StronglyMeasurable[completed T₀] v) :
    (∀ j, StronglyMeasurable[completed T₀] (fun t => realBlock C j (v t))) ∧
    Z .two (fun j t => ‖realBlock C j (v t)‖ₑ) ≤
      ENNReal.ofReal (bulkCost s) * eLpNorm v 2 (intervalMeasure T₀) := by
  refine ⟨fun j => (realBlock C j).continuous.comp_stronglyMeasurable hv,
    sum_bound hs v (fun j t => realBlock C j (v t)) (fun j t => ?_)⟩
  have h := Sharp.realBlock_estimate C s j (v t)
  rw [Sharp.hSize_frequency] at h
  exact h

theorem complex_bulk [InnerProductSpace ℂ W] [CompleteSpace W] (hs : 0 < s)
    {v : Time T₀ → H s W} (hv : StronglyMeasurable[completed T₀] v) :
    (∀ j, StronglyMeasurable[completed T₀] (fun t => block C j (v t))) ∧
    Z .two (fun j t => ‖block C j (v t)‖ₑ) ≤
      ENNReal.ofReal (bulkCost s) * eLpNorm v 2 (intervalMeasure T₀) := by
  refine ⟨fun j => (block C j).continuous.comp_stronglyMeasurable hv,
    sum_bound hs v (fun j t => block C j (v t)) (fun j t => ?_)⟩
  have h := Sharp.block_estimate C s j (v t)
  rwa [Sharp.hSize_frequency] at h

end Curvature.Optical.Massive.Arrays
