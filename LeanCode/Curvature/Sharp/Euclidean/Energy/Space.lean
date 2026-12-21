import Curvature.Sharp.Euclidean.Energy.Extended
import Curvature.Sharp.Setting.Slices.Space

/-!
# Real order-one sections

The time section lies in the fixed real subspace for almost
every time. Its physical field is the continuous representative
and the spatial weak gradient is the given slab gradient.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Sharp.RealEnergy

open Sobolev (L2Class Hs Complexified Gradient embedL2)
open Fourier.ProductL2 (slice slice_mem coe_slice)

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : RealEnergy T E)

theorem real_of_physical {s : ℝ} (hs : 0 ≤ s)
    {f : H s (Complexified E)} {v : L2Class 2 E}
    (h : Hs.physical hs f = embedL2 v) : f ∈ Hs.realSpace s 2 E := by
  apply (Hs.mem_realSpace_iff_physical hs f).mpr
  rw [h]
  filter_upwards [Sobolev.embedL2_ae v] with x hx using ⟨v x,hx.symm⟩

theorem space_exists :
    ∃ f : ℝ → Hs.realSpace 1 2 E, AEStronglyMeasurable f (time T) ∧
      (fun t => (f t).val) =ᵐ[time T] u.complex.space := by
  refine Subspace.measurable _ u.complex.space_measurable ?_
  filter_upwards [u.complex.space_value,show ∀ᵐ t ∂time T, t ∈ Icc 0 T from
    ae_restrict_mem measurableSet_Icc] with t he ht
  exact real_of_physical zero_le_one (he.trans (u.embed_value ht).symm)

def space : ℝ → Hs.realSpace 1 2 E := u.space_exists.choose

theorem space_mem : MemLp u.space 2 (time T) := by
  refine ⟨u.space_exists.choose_spec.1,?_⟩
  refine (eLpNorm_congr_norm_ae (g := u.complex.space) ?_).trans_lt u.complex.space_mem.2
  filter_upwards [u.space_exists.choose_spec.2] with t ht
  change ‖(u.space t).val‖ = ‖u.complex.space t‖
  exact congrArg norm (show (u.space t).val = u.complex.space t from ht)

theorem space_value : ∀ᵐ t ∂time T, Hs.realPhysical zero_le_one (u.space t) = u.value t := by
  filter_upwards [u.space_exists.choose_spec.2,u.complex.space_value,
    show ∀ᵐ t ∂time T, t ∈ Icc 0 T from ae_restrict_mem measurableSet_Icc] with t he h ht
  apply Sobolev.embedL2_injective
  rw [Hs.embedL2_realPhysical,show (u.space t).val = u.complex.space t from he,h,u.embed_value ht]

theorem space_norm : ∀ᵐ t ∂time T, ‖u.space t‖^2 =
    ‖u.value t‖^2 + ‖slice volume u.dx t‖^2 := by
  filter_upwards [u.space_value,u.gradient,slice_mem u.dx_measurable u.dx_mem] with t he hg hs
  rw [← he] at hg ⊢
  apply Hs.real_norm_one_sq
  refine ⟨hg.1,fun i => (hg.2 i).congr EventuallyEq.rfl (ae_restrict_of_ae ?_)⟩
  exact (coe_slice hs).symm.mono fun _ eq => congrArg (fun w : Gradient 2 E => w i) eq

end Curvature.Sharp.RealEnergy
