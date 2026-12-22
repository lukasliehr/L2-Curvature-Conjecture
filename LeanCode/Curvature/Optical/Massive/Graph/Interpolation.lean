import Curvature.Optical.Massive.Blocks.Sobolev
import Curvature.Optical.Massive.Sobolev.Levels

/-!
# Complex interpolation of the massive block frame maps

The graph and component maps agree at the endpoint of order one.
Apply the quadratic interpolation estimate in each direction and
keep the Fourier normalization factor at order one half. This part
of `st:fd110-1:graph` works with any common endpoint constant.
-/

open Filter MeasureTheory Module Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X hSize)
open Sharp.Interpolation (complexPair complex_size complex_finite_iff)
open Sobolev (L2Class)
open Curvature.Interpolation (Pair inclusion)
open Sums (factor)

variable {C : ℝ}

def halfCost (C : ℝ) := C * max (factor (1/2)) (factor (1/2))⁻¹

theorem halfCost_one (hc : 1 ≤ C) : 1 ≤ halfCost C :=
  one_le_mul_of_one_le_of_one_le hc (Sums.adjustment_ge _)

private theorem compare_pair {E Y V Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (i : V →L[ℂ] E) (j : Z →L[ℂ] Y) (hi : Function.Injective i) (hj : Function.Injective j)
    (U : E ≃L[ℂ] Y) (W : V ≃L[ℂ] Z)
    (hc : 1 ≤ C) (h₀ : ∀ u, ‖U u‖ ≤ C * ‖u‖) (h₁ : ∀ v, ‖W v‖ ≤ C * ‖v‖)
    (he : ∀ v, j (W v) = U (i v)) (u : E) :
    (inclusion j.toLinearMap hj).size (1/2) (U u) ≤
      ENNReal.ofReal C * (inclusion i.toLinearMap hi).size (1/2) u := by
  have hh : Pair.Transfers (inclusion i.toLinearMap hi) (inclusion j.toLinearMap hj)
      C C u (U u) := by
    intro x v hx
    change x + i v = u at hx
    refine ⟨U x,W v,?_,h₀ x,h₁ v⟩
    change U x + j (W v) = U u
    rw [he,← map_add,hx]
  simpa only [max_self] using hh.size_max (Pair.mem_inclusion _ u)
    (zero_le_one.trans hc) (1/2)

private theorem compare_fourier {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (i : V →L[ℂ] E) (hi : Function.Injective i)
    (read : E ≃L[ℂ] L2Class 2 W) (lift : V ≃L[ℂ] Sobolev.Hs 1 2 W)
    (hc : 1 ≤ C) (hread : ∀ u, ‖read u‖ ≤ C * ‖u‖)
    (hinv : ∀ v, ‖read.symm v‖ ≤ C * ‖v‖)
    (hlift : ∀ u, ‖lift u‖ ≤ C * ‖u‖) (hliftinv : ∀ v, ‖lift.symm v‖ ≤ C * ‖v‖)
    (he : ∀ v, Sobolev.Hs.physical zero_le_one (lift v) = read (i v)) (u : E) :
    (complexPair W).size (1/2) (read u) ≤ ENNReal.ofReal C *
      (inclusion i.toLinearMap hi).size (1/2) u ∧
    (inclusion i.toLinearMap hi).size (1/2) u ≤
      ENNReal.ofReal C * (complexPair W).size (1/2) (read u) := by
  have he' (v : Sobolev.Hs 1 2 W) :
      i (lift.symm v) = read.symm (Sobolev.Hs.physical zero_le_one v) := by
    apply read.injective
    rw [← he,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  have hf := compare_pair (E := E) (Y := L2Class 2 W) (V := V) (Z := Sobolev.Hs 1 2 W)
    i (Sobolev.Hs.physical zero_le_one)
    hi (Sobolev.Hs.physical_injective zero_le_one)
    read lift hc hread hlift he u
  have hh := compare_pair (E := L2Class 2 W) (Y := E) (V := Sobolev.Hs 1 2 W) (Z := V)
    (Sobolev.Hs.physical zero_le_one) i
    (Sobolev.Hs.physical_injective zero_le_one) hi
    read.symm lift.symm hc hinv hliftinv he' (read u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hh
  exact ⟨hf,hh⟩

namespace Block

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W] (D : Block W) (P : Plane)
    (h : D.Metric) (read : Area P W ≃L[ℂ] L2Class 2 W)
    (lift : D.gradGraph P ≃L[ℂ] Sobolev.Hs 1 2 W)
    (hc : 1 ≤ C) (hread : ∀ u, ‖read u‖ ≤ C * ‖u‖)
    (hinv : ∀ v, ‖read.symm v‖ ≤ C * ‖v‖)
    (hlift : ∀ u, ‖lift u‖ ≤ C * ‖u‖) (hliftinv : ∀ v, ‖lift.symm v‖ ≤ C * ‖v‖)
    (he : ∀ v, Sobolev.Hs.physical zero_le_one (lift v) = read (D.include₁ P v))

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

include lift hc hread hinv hlift hliftinv he

theorem compare_half_pairs (u : Area P W) :
    (complexPair W).size (1/2) (read u) ≤ ENNReal.ofReal C * D.HsSize P h (1/2) u ∧
    D.HsSize P h (1/2) u ≤ ENNReal.ofReal C * (complexPair W).size (1/2) (read u) := by
  exact compare_fourier (V := D.gradGraph P) (E := Area P W) (W := W)
    (D.include₁ P) (D.include₁_injective P h) read lift hc hread hinv hlift hliftinv he u

theorem compare_half (u : Area P W) :
    hSize (1/2) (𝓕 (read u) : L2Class 2 W) ≤
      ENNReal.ofReal (halfCost C) * D.HsSize P h (1/2) u ∧
    D.HsSize P h (1/2) u ≤
      ENNReal.ofReal (halfCost C) * hSize (1/2) (𝓕 (read u) : L2Class 2 W) := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  have hh := D.compare_half_pairs P h read lift hc hread hinv hlift hliftinv he u
  have hs : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have hn : (complexPair W).size (1/2) (read u) =
      ENNReal.ofReal (factor (1/2)) * hSize (1/2) (𝓕 (read u) : L2Class 2 W) := by
    rw [factor,if_pos hs,complex_size hs]
  rw [hn] at hh
  exact ⟨Sums.forward_factor (zero_le_one.trans hc) hh.1,
    Sums.reverse_factor (zero_le_one.trans hc) hh.2⟩

theorem mem_half_iff (u : Area P W) :
    u ∈ D.Hs P h (1/2) ↔
      read u ∈ Set.range (Sobolev.Hs.physical (show (0:ℝ) ≤ 1/2 by norm_num)) := by
  have hh := D.compare_half_pairs P h read lift hc hread hinv hlift hliftinv he u
  rw [D.mem_Hs,← complex_finite_iff (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)]
  exact ⟨fun h => hh.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h),
    fun h => hh.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

end Block
end Curvature.Optical.Massive
