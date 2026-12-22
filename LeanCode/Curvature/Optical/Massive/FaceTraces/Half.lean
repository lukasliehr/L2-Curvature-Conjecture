import Curvature.Optical.Massive.FaceTraces.Tensor
import Curvature.Optical.Massive.Arrays

/-!
# Multiplication on the half-order space

The real and complex block formulas agree. This lets the chart
estimate act on a real covector trace and a complex coefficient
without any complex linearity requirement on the bilinear estimate.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X Cutoff hSize scale)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class Hs Gradient HasWeakGradient)
open Slice (half)
attribute [local instance] InnerProductSpace.complexToReal

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (χ : Cutoff)

include χ in
theorem complex_half_le (u : H W) :
    hSize (1/2) (𝓕 u : H W) ≤ 20 * realSize (1/2) u := by
  let a := hSize (1/2) (𝓕 u : H W)
  have he : a ^ 2 ≤ 28 * EnergySpace.sum χ u := by
    have hh := (Sharp.project_square_sum χ (1/2) u).1
    simp only [Arrays.project_realification] at hh
    refine le_trans ?_ (mul_le_mul_right hh 28)
    rw [← mul_assoc,show 28 * ENNReal.ofReal ((1:ℝ)/2 * (14:ℝ)^(-2*|(1:ℝ)/2|)) = 1 by
      rw [show (-2*|(1:ℝ)/2|) = -1 by norm_num,Real.rpow_neg_one,
        ← ENNReal.ofReal_ofNat (n := 28),← ENNReal.ofReal_mul (by norm_num)]
      norm_num,one_mul]
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,mul_pow]
  exact (he.trans (mul_le_mul_right (EnergySpace.upper χ u) _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_left (by norm_num) _)

include χ in
theorem complex_half {u : H W} {B : ℝ} (hu : Arrays.Bound (1/2) u B) :
    ∃ v : Y W, Hs.physical half.1.le v = u ∧ ‖v‖ ≤ 20 * B := by
  have hb := hu.nonneg
  obtain ⟨_,v,hv,he⟩ := hu
  have hh := complex_half_le χ u
  rw [← Lp.ext he,Sharp.Euclidean.realSize_physical] at hh
  obtain ⟨w,hw⟩ := Slice.Transfer.physical_mem _ (hh.trans_lt (by finiteness))
  rw [Slice.Transfer.physical_size _ hw,← ofReal_norm,← ofReal_norm] at hh
  refine ⟨w,hw.trans (Lp.ext he),?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 20),ENNReal.ofReal_ofNat]
  exact hh.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hv) _)

omit [FiniteDimensional ℂ W] in
theorem factor_size {v : V W} {g : H (G W)}
    (hi : MemLp (Hs.physical zero_le_one v) ⊤ volume)
    (hg : HasWeakGradient ⊤ (Hs.physical zero_le_one v) g) :
    (Multiplier.size (Hs.physical zero_le_one v) g).toReal ≤
      lpNorm (Hs.physical zero_le_one v) ⊤ volume + ‖v‖ := by
  have he := Hs.norm_one_sq hg
  have hh : ‖g‖ ≤ ‖v‖ := le_of_sq_le_sq
    (by linarith [sq_nonneg ‖Hs.physical zero_le_one v‖]) (norm_nonneg _)
  rw [Multiplier.size,ENNReal.toReal_add hi.2.ne (Lp.memLp g).2.ne,toReal_eLpNorm hi.1,
    ← Lp.norm_def]
  exact add_le_add le_rfl hh

def tensorCost (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :=
  20 * Arrays.cost (finrank ℝ W) (finrank ℝ X)

omit [FiniteDimensional ℂ W] [CompleteSpace W] in
theorem tensorCost_pos : 0 < tensorCost W := by
  have hh := (Arrays.cost_bounds (finrank ℝ W) (finrank ℝ X)).1
  unfold tensorCost
  positivity

private theorem norm_le_one {E F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (B : E →L[ℝ] F →L[ℝ] U) (he : ∀ v x, ‖B v x‖ = ‖x‖ * ‖v‖) : ‖B‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun v x => ?_
  rw [he,one_mul,mul_comm]

include χ in
theorem tensor_half (z : Z) (v : V W) {g : H (G W)}
    (hi : MemLp (Hs.physical zero_le_one v) ⊤ volume)
    (hg : HasWeakGradient ⊤ (Hs.physical zero_le_one v) g) :
    ∃ w : Y (G W), Hs.physical half.1.le w = tensor z v ∧
      ‖w‖ ≤ tensorCost W * (lpNorm (Hs.physical zero_le_one v) ⊤ volume + ‖v‖) * ‖z‖ := by
  have hz : Arrays.Bound (1/2) (value z) ‖z‖ := ⟨half.1.le,z,le_rfl,EventuallyEq.rfl⟩
  let B : W →L[ℝ] X →L[ℝ] G W := tensorPoint
  have hB := norm_le_one B (fun v x => simple_norm v x)
  have he := Arrays.half_product χ B hi (Lp.memLp g) hg hz
  obtain ⟨w,hw,hb⟩ := complex_half χ (u := tensor z v) (he.congr (tensor_ae z v).symm)
  refine ⟨w,hw,hb.trans ?_⟩
  have hc : 0 ≤ Arrays.cost (finrank ℝ W) (finrank ℝ X) :=
    zero_le_one.trans (Arrays.cost_bounds _ _).1
  rw [tensorCost,mul_assoc (20:ℝ),mul_assoc (20:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 20)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_le_mul (mul_le_of_le_one_right hc hB) (factor_size hi hg)
    ENNReal.toReal_nonneg hc

end Curvature.Optical.Massive.FaceTraces
