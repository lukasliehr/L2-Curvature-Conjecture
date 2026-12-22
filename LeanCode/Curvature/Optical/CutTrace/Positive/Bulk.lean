import Curvature.Optical.CutTrace.Positive.First
import Curvature.Sharp.Single.Local

/-!
# An integrable bound for the spatial Sobolev norm

Use the sum of the two unweighted slice lengths as a majorant. Both
are strongly measurable up to a time null set by the Bochner slice
theorem. The value on a bad slice has no role in this estimate.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab RealEnergy)
open Sharp.Frame (Leaf ListSpace SlabField Word Smooth Regular spatialGradient orderOne
  orderOne_nonneg)
open Sobolev (L2Class axis Hs classicalGradient)
open Planar (Base Geometry strip)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal

variable {K s t η : ℝ} {p q : ℕ}

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 750000

open Fourier.ProductL2 (slice slice_eq)

variable {A : Geometry K s} {F : SlabField p q}

theorem slices (h : MemLp (A.entries F) 2 (slab s)) :
    MemLp (sliceNorm A F) 2 (time s) ∧ eLpNorm (sliceNorm A F) 2 (time s) = A.two F := by
  obtain ⟨hm,he⟩ := Planar.mem_time_slices h
  have ha : (fun t => ‖slice volume (A.entries F) t‖) =ᵐ[time s] sliceNorm A F := by
    filter_upwards [Sharp.memLp_slices h] with t ht
    rw [slice_eq ht,Lp.norm_def,eLpNorm_congr_ae ht.coeFn_toLp]
    rfl
  refine ⟨hm.norm.ae_eq ha,?_⟩
  rw [← eLpNorm_congr_ae ha,eLpNorm_norm,he,A.two_eq]

theorem spatial_mem (hf : Smooth s F) (u : A.Bulk F) :
    MemLp (A.entries (spatial A F)) 2 (slab s) :=
  u.space_mem.ae_eq ((u.classical hf).2.mono fun z hz =>
    congrArg (Sharp.Frame.components (A.e z.1 z.2) p (q+1)) hz)

theorem control_bound (hf : Smooth s F) (u : A.Bulk F) :
    MemLp (control A F) 2 (time s) ∧
    eLpNorm (control A F) 2 (time s) ≤ ENNReal.ofReal (orderOne K (p+q) * √K) *
      (A.two F + A.two u.dx) := by
  obtain ⟨h₁,e₁⟩ := slices u.value_mem
  obtain ⟨h₂,e₂⟩ := slices (spatial_mem hf u)
  let c := orderOne K (p+q) * √K
  have hc : 0 ≤ c := mul_nonneg (orderOne_nonneg _ _) (Real.sqrt_nonneg _)
  have he : control A F = c • (sliceNorm A F + sliceNorm A (spatial A F)) := rfl
  rw [he,A.two_congr (show u.dx =ᵐ[slab s] spatial A F from (u.classical hf).2)]
  refine ⟨(h₁.add h₂).const_smul c,?_⟩
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg hc,← e₁,← e₂]
  exact mul_le_mul_right (eLpNorm_add_le h₁.1 h₂.1 (by norm_num)) _

theorem almost_first (hf : Smooth s F) (u : A.Bulk F) :
    ∀ᵐ t ∂time s, ∃ a : Hs.realSpace 1 2 (ListSpace (p+q)),
      ⇑(Hs.realPhysical zero_le_one a) =ᵐ[volume] (fun x => A.entries F (t,x)) ∧
      ‖a‖ ≤ control A F t := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,Sharp.memLp_slices u.value_mem,
    Sharp.memLp_slices (spatial_mem hf u)] with t ht hv hw
  exact leaf_first A hf ht hv.2 hw.2

end Curvature.Optical.CutTrace
