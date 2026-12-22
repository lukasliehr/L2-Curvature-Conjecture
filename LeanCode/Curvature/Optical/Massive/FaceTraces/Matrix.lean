import Curvature.Optical.Massive.Flat.Derivative
import Curvature.Sobolev.VectorDistribution.Complex

/-!
# Constant fibre maps on the physical Sobolev realization

Commuting a matrix with the scalar test integral identifies its
action on the fixed L² representatives at every nonnegative order.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution

variable {W E : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem matrix_physical {s : ℝ} (hs : 0 ≤ s) (A : W →L[ℂ] E) (u : Hs s 2 W) :
    Hs.physical hs (Flat.matrix s A u) = A.compLpL 2 volume (Hs.physical hs u) := by
  let v := Hs.physical hs u
  let h := (Lp.memLp v).locallyIntegrable (by norm_num)
  let h' := (Lp.memLp (Hs.physical hs (Flat.matrix s A u))).locallyIntegrable (by norm_num)
  let k := (Lp.memLp (A.compLpL 2 volume v)).locallyIntegrable (by norm_num)
  have he : L1Loc.ofFunction ℂ h' = L1Loc.ofFunction ℂ k := by
    apply L1Loc.injection_injective
    refine Subtype.ext (funext fun φ => ?_)
    rw [← complexInjection_physical,Flat.matrix_test,complexInjection_apply,Hs.action_physical hs,
      L1Loc.injection_ofFunction]
    have hi := h.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
    change A (∫ x, φ x • v x) = _
    rw [← A.integral_comp_comm hi]
    refine integral_congr_ae ?_
    filter_upwards [A.coeFn_compLpL v] with x hx
    rw [hx,map_smul]
  apply Lp.ext
  exact (L1Loc.repr_ofFunction ℂ h').symm.trans (he.symm ▸ L1Loc.repr_ofFunction ℂ k)

end Curvature.Optical.Massive.FaceTraces
