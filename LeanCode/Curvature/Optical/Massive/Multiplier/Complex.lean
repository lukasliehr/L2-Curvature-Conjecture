import Curvature.Sharp.Fractional
import Curvature.Sharp.Lists.Projection
import Curvature.Optical.Massive.Columns

/-!
# Scalar multipliers on a complex Hilbert list

For `st:ff110-1:multiplier` sum squares in an orthonormal basis
before summing the input frequencies. This preserves the scalar
constant even when the list is empty. The block estimate uses
strong L² reconstruction, with an extended sum on its right.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Multiplier

open Sharp (X Cutoff H hSize project kernelConstant coordinateLp)
open Sobolev (L2Class Hs Gradient HasWeakGradient)

def size {𝕜 : Type*} [NormedAddCommGroup 𝕜] (m : X → 𝕜) (g : X → Gradient 2 𝕜) :=
  eLpNorm m ⊤ volume + eLpNorm g 2 volume

def decay (k j : ℕ) := ENNReal.ofReal ((2:ℝ)^(-|(k:ℝ)-(j:ℝ)|/2))

def cost : ℝ := 1 + Sharp.Fractional.cost (1/2) + kernelConstant 1 ^ 2 * (3+2*√2)

theorem one_le_cost : 1 ≤ cost := by
  have hc := Sharp.Fractional.cost_pos (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)
  unfold cost
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hc.le) (by positivity)

theorem cost_pos : 0 < cost := zero_lt_one.trans_le one_le_cost

theorem half_cost : Sharp.Fractional.cost (1/2) ≤ cost :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem column_cost : kernelConstant 1 ^ 2 * (3+2*√2) ≤ cost := by
  have hc := Sharp.Fractional.cost_pos (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)
  exact le_add_of_nonneg_left (by positivity)

theorem block_cost : kernelConstant 1 ^ 2 ≤ cost :=
  (le_mul_of_one_le_right (sq_nonneg _) (by linarith [Real.sqrt_nonneg 2] :
    (1:ℝ) ≤ 3+2*√2)).trans column_cost

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E)
    {m : X → ℂ} {g : X → Gradient 2 ℂ} (C : Cutoff)

theorem coord_sq (u : L2Class 2 E) :
    ‖u‖ₑ ^ 2 = ∑ i, ‖coordinateLp b i u‖ₑ ^ 2 := by
  have hh := Sharp.hSize_sq b 0 u (Lp.aestronglyMeasurable _)
  simp only [hSize,Real.rpow_zero,one_smul,← Lp.enorm_def] at hh
  refine hh.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Lp.enorm_def,eLpNorm_congr_ae (Sharp.coordinateLp_apply b i u)]

theorem coord_product {u v : L2Class 2 E} (he : ⇑v =ᵐ[volume] fun x => m x • u x) (i : ι) :
    ⇑(coordinateLp b i v) =ᵐ[volume] fun x => m x * coordinateLp b i u x := by
  filter_upwards [Sharp.coordinateLp_apply b i v,Sharp.coordinateLp_apply b i u,he]
    with x hv hu hx
  rw [hv,hu,hx,map_smul,PiLp.smul_apply,smul_eq_mul]

def complexOp (hm : MemLp m ⊤ volume) : L2Class 2 E →L[ℂ] L2Class 2 E :=
  (ContinuousLinearMap.lsmul ℂ (E := E) ℂ).holderL volume ⊤ 2 2 (hm.toLp _)

theorem complexOp_ae (hm : MemLp m ⊤ volume) (u : L2Class 2 E) :
    ⇑(complexOp hm u) =ᵐ[volume] fun x => m x • u x := by
  have h := (ContinuousLinearMap.lsmul ℂ (E := E) ℂ).coeFn_holder (r := 2) (hm.toLp _) u
  filter_upwards [h,hm.coeFn_toLp] with x hx h'
  exact hx.trans (congrArg (· • u x) h')

variable [FiniteDimensional ℂ E]
local instance : CompleteSpace E := FiniteDimensional.complete ℂ E

theorem coord_fourier (u : L2Class 2 E) (i : ι) :
    (𝓕 (coordinateLp b i u) : L2Class 2 ℂ) =ᵐ[volume]
      fun ξ => b.repr ((𝓕 u : L2Class 2 E) ξ) i := by
  rw [Sharp.coordinate_fourier]
  exact Sharp.coordinateLp_apply _ _ _

include C in
theorem half_complex (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume)
    (hw : HasWeakGradient ⊤ m g) {u v : L2Class 2 E}
    (he : ⇑v =ᵐ[volume] fun x => m x • u x) :
    hSize (1/2) (𝓕 v : L2Class 2 E) ≤
      ENNReal.ofReal cost * size m g * hSize (1/2) (𝓕 u : L2Class 2 E) := by
  let e := stdOrthonormalBasis ℂ E
  apply (ENNReal.pow_le_pow_left_iff (two_ne_zero : (2:ℕ) ≠ 0)).mp
  rw [Sharp.hSize_sq e _ _ (Lp.aestronglyMeasurable _),mul_pow,
    Sharp.hSize_sq e _ _ (Lp.aestronglyMeasurable _),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow,← Sharp.hSize_congr _ (coord_fourier e v i),
    ← Sharp.hSize_congr _ (coord_fourier e u i)]
  refine pow_le_pow_left' ?_ _
  exact (Sharp.Fractional.size_bound C (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)
    hm hg hw (coord_product e he i)).trans
      (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal half_cost) _) _)

theorem blocks_term (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume)
    (hw : HasWeakGradient ⊤ m g) (u : L2Class 2 E) (k j : ℕ) :
    ‖project C k (complexOp hm (project C j u))‖ₑ ≤
      ENNReal.ofReal (kernelConstant 1 ^ 2) * size m g * decay k j * ‖project C j u‖ₑ := by
  let e := stdOrthonormalBasis ℂ E
  apply (ENNReal.pow_le_pow_left_iff (two_ne_zero : (2:ℕ) ≠ 0)).mp
  rw [coord_sq e,mul_pow,coord_sq e,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow,Sharp.coordinate_project]
  refine pow_le_pow_left' ?_ _
  have hl : Sharp.Localized 1 j (coordinateLp e i (project C j u)) := by
    rw [Sharp.coordinate_project]
    exact Sharp.project_localized C _ _
  have hh := Sharp.Fractional.off_diagonal C hm hg hw
    (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1) le_rfl hl k
    (coord_product e (complexOp_ae hm _) i)
  rwa [show -(1/2:ℝ) * |(k:ℝ)-j| = -|(k:ℝ)-j|/2 by ring] at hh

theorem blocks_complex (hm : MemLp m ⊤ volume) (hg : MemLp g 2 volume)
    (hw : HasWeakGradient ⊤ m g) {u v : L2Class 2 E}
    (he : ⇑v =ᵐ[volume] fun x => m x • u x) (k : ℕ) :
    ‖project C k v‖ₑ ≤ ENNReal.ofReal (kernelConstant 1 ^ 2) * size m g *
      ∑' j, decay k j * ‖project C j u‖ₑ := by
  have hs := (project C k).hasSum ((complexOp hm).hasSum (Sharp.project_hasSum C u))
  rw [Lp.ext (he.trans (complexOp_ae hm u).symm),← ENNReal.tsum_mul_left]
  refine hs.enorm_le_of_bounded ENNReal.summable.hasSum fun j => ?_
  rw [← mul_assoc]
  exact blocks_term C hm hg hw u k j

end Curvature.Optical.Massive.Multiplier
