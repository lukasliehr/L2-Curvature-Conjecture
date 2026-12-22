import Curvature.Sharp.IntegratedProduct.Path

/-!
# The integrated product theorem

Theorem `sc:sharp:integrated-product`. The bound is three times the
constant in the stationary and integrated single-block estimates at
width one. The continuous time path is the actual ray integral at
every time, and the recovered slab class represents the given data.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class)
open Fourier.ProductL2 (slice)

variable {T : ℝ} (C : Cutoff)
namespace IntegratedProduct

def kernel (i : ℤ) := ENNReal.ofReal ((2:ℝ)^(-|(i:ℝ)|))

theorem kernel_sum : (∑' i, kernel i) = 3 := by
  have he (n : ℕ) : kernel n + kernel (-(n+1)) =
      ENNReal.ofReal ((1+(1/2:ℝ)) * (1/2:ℝ)^n) := by
    have hu : kernel n = ENNReal.ofReal ((1/2:ℝ)^n) := by
      rw [kernel,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),
        Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div,inv_pow]
    have hv : kernel (-(n+1)) = ENNReal.ofReal ((1/2:ℝ)^(n+1)) := by
      rw [kernel,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_neg,
        abs_of_nonneg (by positivity),← Nat.cast_add_one,Real.rpow_neg (by norm_num),
        Real.rpow_natCast,one_div,inv_pow]
    rw [hu,hv,pow_succ',add_mul,one_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (1+1/2)
  rw [← tsum_nat_add_neg_add_one ENNReal.summable]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable,hs.tsum_eq]
  norm_num

theorem column (j : ℕ) : (∑' k : ℕ, kernel ((k:ℤ)-j)) ≤ 3 := by
  rw [← kernel_sum]
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : ℕ => (k:ℤ)-j)
    (fun _ _ h => Int.ofNat_injective (sub_left_inj.mp h)) kernel

theorem projection (v : Multiplier T) {f : ℕ → SlabL2 T} {g : SlabL2 T}
    (hl : ∀ j, SlabLocalized T 1 j (f j)) (hs : HasSum f g) (k : ℕ) :
    ‖projectPath C k (v.action g)‖ₑ ≤
      ∑' j : ℕ, ENNReal.ofReal (kernelConstant 1 ^ 2) * kernel ((k:ℤ)-j) * v.M * ‖f j‖ₑ := by
  rw [ContinuousMap.enorm_eq_iSup_enorm]
  refine iSup_le fun t => ?_
  let L : SlabL2 T →L[ℂ] L2Class 2 ℂ :=
    project C k ∘L ContinuousMap.evalCLM ℂ t ∘L v.action
  refine (L.hasSum hs).enorm_le_of_bounded ENNReal.summable.hasSum (fun j => ?_)
  rw [kernel,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact v.block_pointwise C le_rfl (hl j) k t

theorem sum (hT : 0 < T) (v : Multiplier T) {f : ℕ → SlabL2 T} {g : SlabL2 T}
    (hl : ∀ j, SlabLocalized T 1 j (f j)) (hs : HasSum f g) :
    B C (pathData (v.action g)) ≤ 3 * ENNReal.ofReal (kernelConstant 1 ^ 2) * v.M *
      ∑' j, ‖f j‖ₑ := by
  rw [pathData_B C hT]
  refine (ENNReal.tsum_le_tsum (projection C v hl hs)).trans ?_
  rw [ENNReal.tsum_comm,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,
    mul_comm (3:ℝ≥0∞)]
  exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right (column j) _) _) _

end IntegratedProduct

theorem integrated_product (hT : 0 < T) (v : Multiplier T) (h : D T ℂ) (hh : P C h < ⊤) :
    ∃ g : SlabL2 T, (∀ᵐ t ∂time T, l2 ℂ (slice volume g t) = h t) ∧ ‖g‖ₑ ≤ P C h ∧
      (∀ t : Icc 0 T, ⇑(v.action g t) =ᵐ[volume]
        fun x => ∫ s in Icc 0 t.val, v.val (s,x) * g (s,x) ∂time T) ∧
      B C (pathData (v.action g)) ≤ 3 * ENNReal.ofReal (kernelConstant 1 ^ 2) * v.M * P C h := by
  obtain ⟨f,g,hl,he,hs,hg,ha⟩ := IntegratedProduct.slab_reconstruct C h hh
  refine ⟨g,ha,hg,v.path_ae g,(IntegratedProduct.sum C hT v hl hs).trans_eq ?_⟩
  rw [tsum_congr he,P_eq]

end Curvature.Sharp
