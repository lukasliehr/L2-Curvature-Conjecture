import Curvature.Sharp.OffDiagonal.Abstract
import Curvature.Sharp.Bands.Basic
import Curvature.Sharp.Kernels.Blocks
import Curvature.Sharp.Euclidean.Bands
import Curvature.Sharp.Euclidean.Tuples

/-!
# Real Fourier blocks in the half-order comparison

Use enlargement index one. Its loss is 2^(5/2) at order 1/2,
including for the low block.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Sharp.OffDiagonal
open Sobolev (L2Class embedL2)
open Euclidean (realSize)
open Heat.Parameter (Lists)

variable (C : Cutoff) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem wide_symmetric (j : ℕ) (u v : L2Class 2 E) :
    ⟪realWiden C 1 j u,v⟫_ℝ = ⟪u,realWiden C 1 j v⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [← Symbol.inner_embed,← Symbol.inner_embed,embed_realWiden,embed_realWiden,
    ← Lp.inner_fourier_eq (widen C 1 j (embedL2 u)) _,← Lp.inner_fourier_eq (embedL2 u) _,
    L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [widen_fourier C 1 j (embedL2 u),widen_fourier C 1 j (embedL2 v)] with ξ hu hv
  rw [hu,hv,← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]

theorem half_scale (j : ℕ) : scale j ^ (1/2:ℝ) = (2:ℝ)^((j:ℝ)/2) := by
  rw [scale,← Real.rpow_natCast_mul (by norm_num)]
  congr 1
  ring

theorem euclidean_le_D : (2:ℝ)^(5/2:ℝ) ≤ D := (le_max_right _ _).trans (le_max_right _ _)

theorem euclidean_upper (j : ℕ) (u : L2Class 2 E) :
    realSize (1/2) (realProject C j u) ≤ up j * ‖realProject C j u‖ₑ := by
  refine (realLocalized_estimate (1/2) (realProject_localized C j u)).trans ?_
  rw [show (((1:ℕ):ℝ)+4)*|(1/2:ℝ)| = 5/2 by norm_num,half_scale,up]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    euclidean_le_D (by positivity))) _

theorem euclidean_lower (j : ℕ) (u : L2Class 2 E) :
    ‖realWiden C 1 j u‖ₑ ≤ down j * realSize (1/2) u := by
  have he := widen_estimate C (1/2) 1 j (embedL2 u)
  rw [← embed_realWiden,← ofReal_norm,Sobolev.norm_embedL2,ofReal_norm,
    show (((1:ℕ):ℝ)+4)*|(1/2:ℝ)| = 5/2 by norm_num,half_scale] at he
  let a := (2:ℝ)^(-((j:ℝ)/2))
  have hi : ENNReal.ofReal a * ENNReal.ofReal ((2:ℝ)^((j:ℝ)/2)) = 1 := by
    unfold a
    rw [← ENNReal.ofReal_mul (by positivity),← Real.rpow_add (by norm_num),neg_add_cancel,
      Real.rpow_zero,ENNReal.ofReal_one]
  refine le_trans ?_ ((mul_le_mul_right he (ENNReal.ofReal a)).trans ?_)
  · rw [← mul_assoc,hi,one_mul]
  · rw [← mul_assoc,down,← ENNReal.ofReal_mul (by unfold a; positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right euclidean_le_D (by positivity)))) _

def euclidean (r : ℕ) : Data (Lists r) where
  size := realSize (1/2)
  band := realProject C
  wide := realWiden C 1
  contract j v := enorm_le_iff_norm_le.mpr (norm_realProject_le C j v)
  symmetric j v w := (realProject_selfAdjoint C j).isSymmetric v w
  wide_symmetric := wide_symmetric C
  restore j v := Euclidean.project_inBand C j v
  sum := realProject_hasSum C
  upper := euclidean_upper C
  lower := euclidean_lower C

end Curvature.Sharp.OffDiagonal
