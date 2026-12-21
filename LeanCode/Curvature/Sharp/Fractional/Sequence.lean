import Curvature.Sharp.Convolution
import Curvature.Sharp.DyadicTails
import Curvature.Sharp.Resolution.Finite
import Curvature.Sobolev.Coordinates

/-!
# Weighted convolution for the multiplier blocks

Theorem 23.23. Extend the data by zero to the negative indices.
All sequence estimates use extended norms, including sums that
precede the membership conclusion.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Sharp.Fractional
open Sobolev (L2Class Gradient HasWeakGradient)
open Sequence (ellTwo)
variable {s : ℝ} (C : Cutoff)

def decay (s : ℝ) (n : ℤ) := ENNReal.ofReal ((2:ℝ) ^ (-(1-s) * |(n:ℝ)|))
def ratio (s : ℝ) := (2:ℝ) ^ (-(1-s))
def mass (s : ℝ) := (1+ratio s)/(1-ratio s)
def extend (a : ℕ → ℝ≥0∞) (n : ℤ) := if 0 ≤ n then a n.toNat else 0

@[simp] theorem extend_nat (a : ℕ → ℝ≥0∞) (n : ℕ) : extend a n = a n := by simp [extend]

@[simp] theorem extend_neg (a : ℕ → ℝ≥0∞) (n : ℕ) : extend a (-(n+1)) = 0 := by
  rw [extend,if_neg (by omega)]

theorem extend_two (a : ℕ → ℝ≥0∞) : ellTwo (extend a) = ellTwo a := by
  unfold ellTwo
  rw [← tsum_nat_add_neg_add_one ENNReal.summable]
  simp only [extend_nat,extend_neg,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]

theorem ratio_lt (hs : s ∈ Ioo (0:ℝ) 1) : ratio s < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (sub_pos.mpr hs.2))

theorem ratio_pos (s : ℝ) : 0 < ratio s := Real.rpow_pos_of_pos (by norm_num) _

theorem mass_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < mass s :=
  div_pos (add_pos zero_lt_one (ratio_pos _)) (sub_pos.mpr (ratio_lt hs))

theorem decay_sum (hs : s ∈ Ioo (0:ℝ) 1) :
    (∑' n, decay s n) = ENNReal.ofReal (mass s) := by
  have he (n : ℕ) : decay s n + decay s (-(n+1)) =
      ENNReal.ofReal ((1+ratio s) * ratio s ^ n) := by
    have hu : decay s n = ENNReal.ofReal (ratio s ^ n) := by
      rw [decay,ratio,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),
        Real.rpow_mul_natCast (by norm_num)]
    have hv : decay s (-(n+1)) = ENNReal.ofReal (ratio s ^ (n+1)) := by
      rw [decay,ratio,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_neg,
        abs_of_nonneg (by positivity),← Nat.cast_add_one,Real.rpow_mul_natCast (by norm_num)]
    have hp := ratio_pos s
    rw [hu,hv,pow_succ',add_mul,one_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  have hp := ratio_pos s
  have h := (hasSum_geometric_of_lt_one hp.le (ratio_lt hs)).mul_left (1+ratio s)
  rw [← tsum_nat_add_neg_add_one ENNReal.summable]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable,
    h.tsum_eq,mass,div_eq_mul_inv]

theorem weighted_decay (hs : s ∈ Ioo (0:ℝ) 1) (k j : ℕ) :
    ENNReal.ofReal (scale k ^ s) * ENNReal.ofReal ((2:ℝ)^(-|(k:ℝ)-j|)) ≤
      decay s ((k:ℤ)-j) * ENNReal.ofReal (scale j ^ s) := by
  have he (n : ℕ) : scale n ^ s = (2:ℝ)^((n:ℝ)*s) := by
    rw [scale,Real.rpow_natCast_mul (by norm_num)]
  rw [decay,he,he,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
  push_cast
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self ((k:ℝ)-j)) hs.1.le]

theorem convolve (hs : s ∈ Ioo (0:ℝ) 1) {a b : ℕ → ℝ≥0∞} {D : ℝ≥0∞}
    (h : ∀ k : ℕ, b k ≤ D * convolution (decay s) (extend a) k) :
    ellTwo b ≤ D * ENNReal.ofReal (mass s) * ellTwo a := by
  have h₁ : ∀ k : ℤ, extend b k ≤ D * convolution (decay s) (extend a) k := by
    intro k
    rcases le_or_gt 0 k with hk|hk
    · simpa only [extend,if_pos hk,Int.toNat_of_nonneg hk] using h k.toNat
    simp [extend,not_le.mpr hk]
  rw [← extend_two b,ellTwo_count]
  refine (eLpNorm_mono_enorm (g := fun n => D * convolution (decay s) (extend a) n)
    (fun n => by simpa only [enorm_eq_self] using h₁ n)).trans ?_
  rw [extended_norm_scale (measurable_of_countable (convolution (decay s) (extend a))).aemeasurable,
    ← ellTwo_count,mul_assoc]
  have hc := convolution_le (decay s) (extend a)
  rw [decay_sum hs,extend_two] at hc
  exact mul_le_mul_right hc _

end Curvature.Sharp.Fractional
