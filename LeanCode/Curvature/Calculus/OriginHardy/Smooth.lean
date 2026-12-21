import Curvature.Sobolev.Three
import Curvature.Measure.CompactIntegrals

/-!
# Regularized Hardy inequality

Part 2, `st:x3-007:origin-hardy`. Complete the square in each
direction before integrating the divergence. This works over the
underlying real inner product of a complex target as well.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Domain 3 → E}

namespace OriginHardy

def regularized (ε : ℝ) (f : Domain 3 → E) (x : Domain 3) : E :=
  (Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ • f x

def flux (ε : ℝ) (f : Domain 3 → E) (i : Fin 3) (x : Domain 3) : ℝ :=
  ‖f x‖ ^ 2 * (x i * (‖x‖ ^ 2 + ε)⁻¹)

variable {ε : ℝ}

theorem flux_derivative (he : 0 < ε) (hf : ContDiff ℝ 1 f) (i : Fin 3) (x : Domain 3) :
    let r := ‖x‖ ^ 2 + ε
    let u := f x
    let v := classicalGradient f x i
    fderiv ℝ (flux ε f i) x (axis i) =
      2 * ⟪u,v⟫ * (x i / r) + ‖u‖ ^ 2 * (1/r - 2 * (x i / r) ^ 2) := by
  let L : Domain 3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hr := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.add_const ε)
  have hi := (hasDerivAt_inv (show ‖x‖ ^ 2 + ε ≠ 0 by positivity)).comp_hasFDerivAt x hr
  have hu := (hf.differentiable one_ne_zero x).hasFDerivAt.norm_sq
  have hd := DFunLike.congr_fun (hu.mul (L.hasFDerivAt.mul hi)).fderiv (axis i)
  refine hd.trans ?_
  dsimp only [L,classicalGradient]
  norm_num [ContinuousLinearMap.comp_apply, nsmul_eq_mul, innerSL_apply_apply,axis,
    EuclideanSpace.inner_single_right]
  rw [← inv_pow]
  ring

private theorem complete_square (v u : E) (a : ℝ) :
    0 ≤ 4 * ‖v‖ ^ 2 + 4 * ⟪u,v⟫ * a + a ^ 2 * ‖u‖ ^ 2 := by
  have h := sq_nonneg ‖a • u + (2 : ℝ) • v‖
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith

theorem pointwise (he : 0 < ε) (hf : ContDiff ℝ 1 f) (x : Domain 3) :
    ‖regularized ε f x‖ ^ 2 ≤ 2 * (∑ i, fderiv ℝ (flux ε f i) x (axis i))
      + 4 * ‖classicalGradient f x‖ ^ 2 := by
  let r := ‖x‖ ^ 2 + ε
  have hr : 0 < r := by unfold r; positivity
  have ht (i : Fin 3) :
      ‖f x‖ ^ 2 * (2/r - 5 * ((x i) ^ 2 / r ^ 2)) ≤
        2 * fderiv ℝ (flux ε f i) x (axis i) + 4 * ‖classicalGradient f x i‖ ^ 2 := by
    rw [flux_derivative he hf]
    have h := complete_square (classicalGradient f x i) (f x) (x i / r)
    dsimp only [r] at *
    simp only [div_eq_mul_inv,← inv_pow] at h ⊢
    linarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← gradient_norm_sq] at hs
  have hx : ∑ i, (x i) ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  rw [hx] at hs
  refine le_trans ?_ hs
  change ‖(Real.sqrt r)⁻¹ • f x‖ ^ 2 ≤ _
  rw [norm_smul,mul_pow,Real.norm_of_nonneg (by positivity),inv_pow,Real.sq_sqrt hr.le,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  field_simp
  unfold r
  linarith

theorem mem (he : 0 < ε) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    MemLp (regularized ε f) 2 := by
  have hc : Continuous (fun x : Domain 3 => (Real.sqrt (‖x‖ ^ 2 + ε))⁻¹) :=
    ((continuous_id.norm.pow 2).add continuous_const).sqrt.inv₀ (fun x => by change Real.sqrt (‖x‖ ^ 2 + ε) ≠ 0; positivity)
  exact (hc.smul hf.continuous).memLp_of_hasCompactSupport hk.smul_left

private theorem integral_partial (he : 0 < ε) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f)
    (i : Fin 3) :
    Integrable (fun x => fderiv ℝ (flux ε f i) x (axis i)) ∧
      (∫ x, fderiv ℝ (flux ε f i) x (axis i)) = 0 := by
  have h₁ : ContDiff ℝ 1 (flux ε f i) :=
    (hf.norm_sq ℝ).mul ((EuclideanSpace.proj i : Domain 3 →L[ℝ] ℝ).contDiff.mul
      (((contDiff_id.norm_sq ℝ).add contDiff_const).inv (fun x => by dsimp; positivity)))
  have h₂ : HasCompactSupport (flux ε f i) :=
    (hk.comp_left (g := fun z => ‖z‖ ^ 2) (by simp)).mul_right
  exact Wave.integral_compact_directional (by simp [axis]) h₂
    ((h₁.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (fun x => (h₁.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt _)

theorem bound (he : 0 < ε) (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    eLpNorm (regularized ε f) 2 volume ≤ 2 * eLpNorm (classicalGradient f) 2 volume := by
  have h₁ := mem he hf hk
  have h₂ := classicalGradient_memLp hf hk 2
  let D (i : Fin 3) (x : Domain 3) := fderiv ℝ (flux ε f i) x (axis i)
  have hi (i) : Integrable (D i) := (integral_partial he hf hk i).1
  have hs : Integrable (fun x => ∑ i, D i x) := integrable_finsetSum _ (fun i _ => hi i)
  have hz : (∫ x, ∑ i, D i x) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_eq_zero fun i _ => (integral_partial he hf hk i).2
  have h := integral_mono ((memLp_two_iff_integrable_sq_norm h₁.1).mp h₁)
    ((hs.const_mul 2).add (((memLp_two_iff_integrable_sq_norm h₂.1).mp h₂).const_mul 4))
    (pointwise he hf)
  simp only [Pi.add_apply] at h
  rw [integral_add (hs.const_mul _) (((memLp_two_iff_integrable_sq_norm h₂.1).mp h₂).const_mul _),
    integral_const_mul,hz,mul_zero,zero_add,integral_const_mul] at h
  rw [← ENNReal.toReal_le_toReal h₁.2.ne (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,eLpNorm_two_sq h₁,eLpNorm_two_sq h₂]
  norm_num
  exact h

end OriginHardy

end Curvature.Sobolev
