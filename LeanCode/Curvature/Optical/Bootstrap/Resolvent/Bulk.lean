import Curvature.Optical.Bootstrap.Resolvent.Bulk.Operator
import Curvature.Optical.Bootstrap.Resolvent.Bulk.Forcing

/-!
# Resolvent decomposition on product L² classes

For `st:fd112-2:resolvent` combine the time correction, the known
forcing and the fixed real bulk operator. Keep the error on its
joint Borel representative, with the mixed norm computed on the
same real list. The correction estimate controls the mixed norm
of the error, independently of the size of the time derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff)
open Massive (Xq)
open Massive.EnergyProduct (restrict)
open Massive.Besov (Bulk Conclusion)
open Sobolev (Gradient)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

variable {s : ℝ} {O G W : Type*} [NormedAddCommGroup O] [NormedAddCommGroup G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

section Identity

variable [NormedSpace ℝ O] [NormedSpace ℝ G]

theorem projected_error_toLp (π : Gradient 2 W →L[ℝ] G)
    (err : Slab s (Gradient 2 W)) (g : Bulk s W) (R : Bulk s W →L[ℂ] Bulk s (Gradient 2 W)) :
    (projected_mem π (joint s _ err + R g)).toLp _ =
      π.compLpL 2 _ (err + slabR R ((joint s W).symm g)) := by
  rw [projected_toLp]
  apply congrArg (π.compLpL 2 _)
  apply (joint s _).injective
  rw [LinearIsometryEquiv.apply_symm_apply,map_add,joint_slabR,
    LinearIsometryEquiv.apply_symm_apply]

theorem projected_decomposition (j : O →L[ℝ] W) (π : Gradient 2 W →L[ℝ] G)
    (R : Bulk s W →L[ℂ] Bulk s (Gradient 2 W)) (d b : Slab s O) (g : Bulk s W)
    {u err : Slab s (Gradient 2 W)} (hd : slabR R (j.compLpL 2 _ d) = u + err) :
    π.compLpL 2 _ (slabR R (j.compLpL 2 _ d + (joint s W).symm g + j.compLpL 2 _ b)) =
      π.compLpL 2 _ u + (projected_mem π (joint s _ err + R g)).toLp _ + bulkMap j π R b := by
  rw [projected_error_toLp,bulkMap_apply,map_add (slabR R),map_add (slabR R),hd,
    add_assoc u,map_add (π.compLpL 2 _),map_add (π.compLpL 2 _)]

end Identity

variable [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [FiniteDimensional ℂ W]
    [CompleteSpace W] {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {χ : Cutoff} {C₀ h η C L : ℝ} {D : Massive.Block W}
    {F : Massive.Family C₀ h η s} {M : ∀ t, Massive.Graph.Models D (F.slice t) C}
    {J : W →ₗᵢ[ℝ] Y} {R : Bulk s W →L[ℂ] Bulk s (Gradient 2 W)}

theorem projected_slab_error_Xq (hR : Conclusion χ F M L J R) (π : Gradient 2 W →L[ℝ] G)
    (err : Slab s (Gradient 2 W)) (g : Bulk s W) :
    Xq χ .two (restrict s (projected π (joint s _ err + R g))) ≤
      ‖π‖ₑ * (Xq χ .two (restrict s err) + ENNReal.ofReal L * Xq χ .two g) := by
  rw [← joint_Xq χ err]
  exact projected_error_Xq hR π _ g

end Curvature.Optical.Bootstrap.Resolvent
