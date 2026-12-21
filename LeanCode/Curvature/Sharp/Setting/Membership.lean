import Curvature.Sharp.Setting.Weight

/-!
# Physical L¹ and L² data in a common negative-order space

Definition 23.1 (2). The L¹ map stores the weighted integral
transform, and the L² map lowers the order-zero Fourier realization.
The maps are bounded with the exact constants for vector inputs.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

abbrev L1Class (E : Type*) [NormedAddCommGroup E] := Lp E 1 (volume : Measure X)

namespace Membership

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def weighted (f : L1Class E) (ξ : X) := weight ξ ^ (-(2:ℝ)) • 𝓕 (f : X → E) ξ

theorem weighted_bound (f : L1Class E) (ξ : X) :
    ‖weighted f ξ‖ ≤ ‖f‖ * ‖weight ξ ^ (-(2:ℝ))‖ := by
  rw [weighted,norm_smul,mul_comm _ ‖weight _ ^ _‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Sobolev.fourier_integral]
  exact Sobolev.norm_kernel_integral_le _ _ _

theorem weight_mem : MemLp (fun ξ : X => weight ξ ^ (-(2:ℝ))) 2 :=
  Sobolev.inverse_weight_memLp (by norm_num)

theorem weighted_mem (f : L1Class E) : MemLp (weighted f) 2 := by
  have hm := Sobolev.weighted_measurable (-(2:ℝ))
    (Sobolev.continuous_fourier_pair f).1.aestronglyMeasurable
  exact weight_mem.of_le_mul (c := ‖f‖) hm (.of_forall (weighted_bound f))

def store (f : L1Class E) : L2Class 2 E := (weighted_mem f).toLp _

theorem store_ae (f : L1Class E) : ⇑(store f) =ᵐ[volume] weighted f :=
  (weighted_mem f).coeFn_toLp

def linear (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    L1Class E →ₗ[ℂ] L2Class 2 E where
  toFun := store
  map_add' f g := by
    apply Lp.ext
    have hh := (Real.Lp.fourierTransformCLM X E).map_add f g
    filter_upwards [store_ae (f+g),store_ae f,store_ae g,Lp.coeFn_add (store f) (store g)]
      with ξ hx hf hg ha
    rw [ha,Pi.add_apply,hx,hf,hg]
    have he : 𝓕 (⇑(f+g)) ξ = 𝓕 (f : X → E) ξ + 𝓕 (g : X → E) ξ :=
      DFunLike.congr_fun hh ξ
    rw [weighted,weighted,weighted,he,smul_add]
  map_smul' c f := by
    apply Lp.ext
    have hh := (Real.Lp.fourierTransformCLM X E).map_smul c f
    filter_upwards [store_ae (c • f),store_ae f,Lp.coeFn_smul c (store f)] with ξ hx hf hs
    rw [RingHom.id_apply,hs,Pi.smul_apply,hx,hf]
    have he : 𝓕 (⇑(c • f)) ξ = c • 𝓕 (f : X → E) ξ := DFunLike.congr_fun hh ξ
    rw [weighted,weighted,he,smul_comm]

theorem bound (f : L1Class E) : ‖linear E f‖ ≤ (4*π)^(-(1/2:ℝ)) * ‖f‖ := by
  let w := weight_mem.toLp _
  have he : ‖w‖ = (4*π)^(-(1/2:ℝ)) := (Lp.norm_toLp _ weight_mem).trans weight_norm
  rw [← he,mul_comm]
  change ‖store f‖ ≤ _
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [store_ae f,weight_mem.coeFn_toLp] with ξ hξ hw
  change w ξ = _ at hw
  rw [hξ,hw]
  exact weighted_bound f ξ

end Membership

def l1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    L1Class E →L[ℂ] H (-2) E :=
  (Hs.store (-2) 2 E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (Membership.linear E).mkContinuous _ Membership.bound

def l2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    L2Class 2 E →L[ℂ] H (-2) E :=
  Hs.lower (by norm_num : (-2:ℝ) ≤ 0) ∘L
    (Hs.zeroEquiv 2 E).symm.toContinuousLinearEquiv.toContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem l1_norm (f : L1Class E) : ‖l1 E f‖ ≤ (4*π)^(-(1/2:ℝ)) * ‖f‖ :=
  Membership.bound f

theorem frequency_l1 (f : L1Class E) :
    (l1 E f).frequency =ᵐ[volume] 𝓕 (f : X → E) := by
  filter_upwards [Membership.store_ae f] with ξ hξ
  apply smul_right_injective E (Real.rpow_pos_of_pos (Sobolev.weight_pos ξ) (-(2:ℝ))).ne'
  exact (Hs.recover (l1 E f) ξ).trans hξ

variable [CompleteSpace E]

theorem l2_norm (g : L2Class 2 E) : ‖l2 E g‖ ≤ ‖g‖ :=
  (Hs.norm_lower_le (by norm_num : (-2:ℝ) ≤ 0) ((Hs.zeroEquiv 2 E).symm g)).trans_eq
    (LinearIsometryEquiv.norm_map _ _)

theorem frequency_l2 (g : L2Class 2 E) :
    (l2 E g).frequency =ᵐ[volume] (𝓕 g : L2Class 2 E) := by
  have hh := Hs.fourier_physical le_rfl ((Hs.zeroEquiv 2 E).symm g)
  rw [Hs.physical_zero,LinearIsometryEquiv.apply_symm_apply] at hh
  exact (Hs.frequency_lower (by norm_num : (-2:ℝ) ≤ 0) _).trans hh.symm

theorem sum_norm (f : L1Class E) (g : L2Class 2 E) :
    ‖l1 E f + l2 E g‖ ≤ (4*π)^(-(1/2:ℝ)) * ‖f‖ + ‖g‖ :=
  (norm_add_le _ _).trans (add_le_add (l1_norm f) (l2_norm g))

end Curvature.Sharp
