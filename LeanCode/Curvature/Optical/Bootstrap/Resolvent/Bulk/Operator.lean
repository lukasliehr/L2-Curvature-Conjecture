import Curvature.Optical.Bootstrap.Resolvent.Bulk.Maps
import Curvature.Optical.Massive.Besov

/-!
# The fixed real operator on the slab

For `st:fd112-2:resolvent` the real input map includes the block
normalization. The same bulk operator works for every choice of
fields. Its extended Fourier bound does not require the mixed
norm of its input to be finite.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Massive (Xq)
open Massive.EnergyProduct (restrict)
open Massive.Besov (Bulk Conclusion areaR)
open Sobolev (Gradient)
open Fourier.ProductL2 (slice)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

variable {s : ℝ} {O G W : Type*} [NormedAddCommGroup O] [NormedAddCommGroup G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

section Maps

variable [NormedSpace ℝ O] [NormedSpace ℝ G]
    (j : O →L[ℝ] W) (π : Gradient 2 W →L[ℝ] G) (R : Bulk s W →L[ℂ] Bulk s (Gradient 2 W))

def bulkMap : Slab s O →L[ℝ] Slab s G :=
  (π.compLpL 2 _).comp ((slabR R).comp (j.compLpL 2 _))

theorem bulkMap_apply (u : Slab s O) :
    bulkMap j π R u = π.compLpL 2 _ (slabR R (j.compLpL 2 _ u)) := rfl

theorem joint_bulkMap (u : Slab s O) :
    joint s G (bulkMap j π R u) = π.compLpL 2 _ (R (j.compLpL 2 _ (joint s O u))) := by
  rw [bulkMap_apply,joint_compLpL,joint_slabR,joint_compLpL]

theorem bulkMap_ae (u : Slab s O) :
    ⇑(bulkMap j π R u) =ᵐ[slab s] projected π (R (j.compLpL 2 _ (joint s O u))) := by
  rw [bulkMap_apply,← joint_compLpL]
  exact projected_ae π _

end Maps

variable [FiniteDimensional ℂ W] [CompleteSpace W] {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {χ : Cutoff} {C₀ h η C L : ℝ} {D : Massive.Block W} {F : Massive.Family C₀ h η s}
    {M : ∀ t, Massive.Graph.Models D (F.slice t) C} {J : W →ₗᵢ[ℝ] Y}
    {R : Bulk s W →L[ℂ] Bulk s (Gradient 2 W)}

theorem slabR_slice (hR : Conclusion χ F M L J R) (u : Slab s W) :
    (fun t : Time s => slice volume (slabR R u) t.val) =ᵐ[intervalMeasure s]
      fun t => areaR (M t) (slice volume u t.val) := by
  refine (joint_slice (slabR R u)).symm.trans ?_
  rw [joint_slabR]
  exact ((hR.slice_eq _ _).mp rfl).trans
    ((joint_slice u).mono fun t ht => congrArg (areaR (M t)) ht)

theorem slabR_bound (hR : Conclusion χ F M L J R) (hL : 0 ≤ L) : ‖slabR R‖ ≤ L := by
  refine (slabR R).opNorm_le_bound hL fun u => ?_
  rw [← (joint s _).norm_map (slabR R u),joint_slabR]
  exact (hR.l2 _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

section Bounds

variable [NormedSpace ℝ O] [NormedSpace ℝ G]

theorem bulkMap_slice (hR : Conclusion χ F M L J R) (j : O →L[ℝ] W)
    (π : Gradient 2 W →L[ℝ] G) (u : Slab s O) :
    (fun t : Time s => slice volume (bulkMap j π R u) t.val) =ᵐ[intervalMeasure s]
      fun t => π.compLpL 2 volume
        (areaR (M t) (j.compLpL 2 volume (slice volume u t.val))) := by
  rw [bulkMap_apply]
  refine (slab_slice_map π _).trans ?_
  filter_upwards [slabR_slice hR (j.compLpL 2 _ u),slab_slice_map j u] with t ht ht'
  simp only [ht,ht']

theorem bulkMap_bound (hR : Conclusion χ F M L J R) (hL : 0 ≤ L)
    (j : O →L[ℝ] W) (π : Gradient 2 W →L[ℝ] G) : ‖bulkMap j π R‖ ≤ ‖π‖ * L * ‖j‖ := by
  rw [bulkMap,mul_assoc]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul π.norm_compLpL_le ?_ (norm_nonneg _) (norm_nonneg π))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (slabR_bound hR hL) j.norm_compLpL_le (norm_nonneg _) hL)

end Bounds

variable [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

theorem bulkMap_fourier [InnerProductSpace ℝ O] [FiniteDimensional ℝ O]
    (hR : Conclusion χ F M L J R) (hL : 0 ≤ L)
    (j : O →L[ℝ] W) (π : Gradient 2 W →L[ℝ] G) (u : Slab s O) :
    Xq χ .two (restrict s (bulkMap j π R u)) ≤
      ENNReal.ofReal (‖π‖ * L * ‖j‖) * Xq χ .two (restrict s u) := by
  rw [← joint_Xq χ (bulkMap j π R u),← joint_Xq χ u,joint_bulkMap]
  refine (bulk_Xq_map χ π _).trans ((mul_le_mul_right
    ((hR.fourier _).trans (mul_le_mul_right (bulk_Xq_map χ j _) _)) _).trans_eq ?_)
  rw [← ofReal_norm,← ofReal_norm,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (norm_nonneg π)]
  ac_rfl

theorem projected_error_Xq (hR : Conclusion χ F M L J R) (π : Gradient 2 W →L[ℝ] G)
    (E : Bulk s (Gradient 2 W)) (g : Bulk s W) :
    Xq χ .two (restrict s (projected π (E + R g))) ≤
      ‖π‖ₑ * (Xq χ .two E + ENNReal.ofReal L * Xq χ .two g) :=
  (projected_Xq χ π _).trans (mul_le_mul_right
    ((bulk_Xq_add χ _ _).trans (add_le_add le_rfl (hR.fourier g))) _)

end Curvature.Optical.Bootstrap.Resolvent
