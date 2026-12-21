import Curvature.Sharp.Setting.Membership
import Curvature.Sobolev.RealInteger

/-!
# Real inputs in the common frequency realization

For Definition 23.1, the conjugate of the opposite frequency is
the original frequency for real data. We use the fixed-point
space in the isometric complexification, at every finite dimension.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

open Sobolev (embedL2)
open Sobolev.Complexified (embed conjugate)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def embedL1 : L1Class E →L[ℝ] L1Class (Complexified E) :=
  embed.toContinuousLinearMap.compLpL 1 volume

theorem embedL1_ae (f : L1Class E) :
    ⇑(embedL1 f) =ᵐ[volume] fun x => embed (f x) :=
  embed.toContinuousLinearMap.coeFn_compLpL f

@[simp] theorem norm_embedL1 (f : L1Class E) : ‖embedL1 f‖ = ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
  filter_upwards [embedL1_ae f] with x hx
  rw [hx,LinearIsometry.norm_map]

theorem fourier_real_l1 (f : L1Class E) (ξ : X) :
    conjugate E (𝓕 (embedL1 f : X → Complexified E) (-ξ)) =
      𝓕 (embedL1 f : X → Complexified E) ξ := by
  let L := (conjugate E).toContinuousLinearMap
  let u := (embedL1 f : X → Complexified E)
  change L (𝓕 u (-ξ)) = 𝓕 u ξ
  rw [← Real.fourierInv_eq_fourier_neg,Sobolev.fourierInv_integral,
    ← L.integral_comp_comm (Sobolev.integrable_kernel_smul (L1.integrable_coeFn (embedL1 f)) _ _),
    Sobolev.fourier_integral]
  apply integral_congr_ae
  filter_upwards [embedL1_ae f] with x hx
  change conjugate E (Sobolev.kernel (2*π) x ξ • embedL1 f x) =
    Sobolev.kernel (-2*π) x ξ • embedL1 f x
  rw [hx,Complexified.conjugate_smul,Sobolev.kernel_conj,Complexified.conjugate_embed]

theorem real_l1_mem (f : L1Class E) :
    l1 (Complexified E) (embedL1 f) ∈ Hs.realSpace (-2) 2 E :=
  (Hs.mem_realSpace_iff_ae _ (frequency_l1 _)).mpr (.of_forall (fourier_real_l1 f))

theorem real_l2_mem (f : L2Class 2 E) :
    l2 (Complexified E) (embedL2 f) ∈ Hs.realSpace (-2) 2 E := by
  apply Hs.lower_mem_realSpace (f := (Hs.zeroEquiv 2 (Complexified E)).symm (embedL2 f))
    (by norm_num : (-2:ℝ) ≤ 0)
  apply (Hs.mem_realSpace_iff_physical le_rfl _).mpr
  rw [Hs.physical_zero,LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [Sobolev.embedL2_ae f] with x hx
  exact ⟨f x,hx.symm⟩

def realL1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    L1Class E →L[ℝ] Hs.realSpace (-2) 2 E :=
  ((l1 (Complexified E)).restrictScalars ℝ ∘L embedL1).codRestrict _ real_l1_mem

def realL2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    L2Class 2 E →L[ℝ] Hs.realSpace (-2) 2 E :=
  ((l2 (Complexified E)).restrictScalars ℝ ∘L embedL2).codRestrict _ real_l2_mem

theorem realL1_norm (f : L1Class E) : ‖realL1 E f‖ ≤ (4*π)^(-(1/2:ℝ)) * ‖f‖ :=
  (l1_norm (embedL1 f)).trans_eq (by rw [norm_embedL1])

theorem realL2_norm (g : L2Class 2 E) : ‖realL2 E g‖ ≤ ‖g‖ :=
  (l2_norm (embedL2 g)).trans_eq (Sobolev.norm_embedL2 g)

theorem real_sum_norm (f : L1Class E) (g : L2Class 2 E) :
    ‖realL1 E f + realL2 E g‖ ≤ (4*π)^(-(1/2:ℝ)) * ‖f‖ + ‖g‖ :=
  (norm_add_le _ _).trans (add_le_add (realL1_norm f) (realL2_norm g))

end Curvature.Sharp
