import Curvature.Optical.Massive.Sobolev.Transfer

/-!
# Relating endpoint and interior list norms

For order zero and order one the interpolation convention uses the
original endpoint norm. In the interior it differs from the Fourier
norm by the positive square root of the normalization constant.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Sums
open Curvature.Interpolation (c c_pos)
open Sharp.Interpolation (real_size)
open Sharp.Euclidean (realSize realSize_physical)
open Sobolev (L2Class Hs)

variable {s : ℝ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]

open scoped Classical in
def factor (s : ℝ) : ℝ := if s ∈ Ioo (0:ℝ) 1 then √(c s) else 1

theorem factor_pos (s : ℝ) : 0 < factor s := by
  unfold factor
  split
  · exact Real.sqrt_pos.mpr (c_pos ‹_›)
  · exact zero_lt_one

theorem real_zero (x : L2Class 2 Y) : realSize 0 x = ‖x‖ₑ := by
  obtain ⟨v,rfl⟩ := Hs.realPhysical_zero_surjective x
  rw [realSize_physical,← ofReal_norm,← ofReal_norm,Hs.realPhysical_norm,
    Hs.physical_zero,LinearIsometryEquiv.norm_map]
  rfl

theorem real_one (x : L2Class 2 Y) :
    first (Hs.realPhysical zero_le_one) x = realSize 1 x := by
  by_cases hx : x ∈ Set.range (Hs.realPhysical zero_le_one)
  · obtain ⟨u,rfl⟩ := hx
    rw [realSize_physical,first_image _ (Hs.realPhysical_injective zero_le_one)]
  · exact (dif_neg hx).trans (top_unique (not_lt.mp (mt (size_finite_iff zero_le_one x).mp hx))).symm

theorem real_level (hs : s ∈ Icc (0:ℝ) 1) (x : L2Class 2 Y) :
    level (Hs.realPhysical zero_le_one) (Hs.realPhysical_injective zero_le_one) s x =
      ENNReal.ofReal (factor s) * realSize s x := by
  rcases hs.1.eq_or_lt with h|h
  · subst s
    simp [level,factor,real_zero]
  rcases hs.2.eq_or_lt with h'|h'
  · subst s
    simp [level,factor,real_one]
  have hi : s ∈ Ioo (0:ℝ) 1 := ⟨h,h'⟩
  rw [factor,if_pos hi,level,if_neg h.ne',if_neg h'.ne]
  exact real_size hi x

theorem adjustment_ge (s : ℝ) : 1 ≤ max (factor s) (factor s)⁻¹ := by
  rcases le_total 1 (factor s) with h|h
  · exact h.trans (le_max_left _ _)
  · exact (one_le_inv₀ (factor_pos s)).mpr h |>.trans (le_max_right _ _)

theorem forward_factor {a b : ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B)
    (h : ENNReal.ofReal (factor s) * a ≤ ENNReal.ofReal B * b) :
    a ≤ ENNReal.ofReal (B * max (factor s) (factor s)⁻¹) * b := by
  have hp := factor_pos s
  rw [ENNReal.ofReal_mul hB]
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _) _)
  rw [ENNReal.ofReal_inv_of_pos hp,mul_comm (ENNReal.ofReal B),mul_assoc]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top,one_mul]

theorem reverse_factor {a b : ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B)
    (h : a ≤ ENNReal.ofReal B * (ENNReal.ofReal (factor s) * b)) :
    a ≤ ENNReal.ofReal (B * max (factor s) (factor s)⁻¹) * b := by
  rw [ENNReal.ofReal_mul hB,mul_assoc]
  exact h.trans (mul_le_mul_right (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _)

end Curvature.Optical.Massive.Sums
