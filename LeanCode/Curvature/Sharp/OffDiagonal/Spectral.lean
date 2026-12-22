import Curvature.Sharp.OffDiagonal.Abstract
import Curvature.Sharp.Setting.Basic
import Curvature.Heat.Bands

/-!
# The real spectral resolution at order one half

Use the normalized quadratic interpolation seminorm on the whole
pivot, with infinity allowed. The explicit two spectral constants
are bounded by the same D as for the Fourier resolution.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Sharp.OffDiagonal
open Curvature.Interpolation (c)
attribute [local instance] InnerProductSpace.complexToReal

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {F : Heat.ClosedForm E V} (A : F.Conjugation) (C : Cutoff)

theorem spectral_contract (j : ℕ) (x : A.ambient.fixed) :
    ‖C.project A.op j x‖ₑ ≤ ‖x‖ₑ := by
  have hn : ‖C.band j‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun y => by
    rw [Real.norm_of_nonneg (show 0 ≤ C.band j y from (C.band_range j).1 y)]
    exact (C.band_range j).2 y
  exact enorm_le_iff_norm_le.mpr (((A.op _).le_of_opNorm_le
    ((A.norm_op_le _).trans hn) x).trans_eq (one_mul _))

theorem spectral_upper (j : ℕ) (x : A.ambient.fixed) :
    A.pair.size (1/2) (C.project A.op j x) ≤ up j * ‖C.project A.op j x‖ₑ := by
  have hd : √(c (1/2)) * (2:ℝ)^(5/4:ℝ) ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have he := ENNReal.ofReal_le_ofReal ((C.real_half A).project j x)
  rw [A.pair.seminorm_eq] at he
  refine he.trans ?_
  rw [up,← ofReal_norm,← ENNReal.ofReal_mul (mul_nonneg D_pos.le (by positivity))]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity)) (norm_nonneg _))

theorem spectral_lower (j : ℕ) (x : A.ambient.fixed) :
    ‖C.enlarge A.op j x‖ₑ ≤ down j * A.pair.size (1/2) x := by
  by_cases hx : A.pair.size (1/2) x < ⊤
  · have hd : 2 * c (1/2)^(-(1/2:ℝ)) ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    let y : A.pair.finite (1/2) := ⟨x,A.mem_pair x,hx⟩
    have hc := ENNReal.ofReal_le_ofReal ((C.real_half A).enlarge j y)
    rw [ofReal_norm,ENNReal.ofReal_mul' (show 0 ≤ A.pair.seminorm (1/2) y from
      ENNReal.toReal_nonneg),A.pair.seminorm_eq] at hc
    exact hc.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hd (by positivity))) _)
  · have hp : down j ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos D_pos (Real.rpow_pos_of_pos (by norm_num) _))).ne'
    rw [top_unique (not_lt.mp hx),ENNReal.mul_top hp]
    exact le_top

def spectral : Data A.ambient.fixed where
  size := A.pair.size (1/2)
  band := C.project A.op
  wide := C.enlarge A.op
  contract := spectral_contract A C
  symmetric j x y := (A.op_selfAdjoint (C.band j)).isSymmetric x y
  wide_symmetric j x y := (A.op_selfAdjoint (C.wide j)).isSymmetric x y
  restore j x := DFunLike.congr_fun (C.enlarge_project A.op j) x
  sum x := (C.real_sum A x).1
  upper := spectral_upper A C
  lower := spectral_lower A C

end Curvature.Sharp.OffDiagonal
