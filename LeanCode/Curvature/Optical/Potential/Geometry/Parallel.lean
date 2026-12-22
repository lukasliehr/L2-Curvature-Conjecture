import Curvature.Optical.Potential.Geometry.Smooth
import Curvature.Optical.ParallelFrame.Connection

/-!
# Parallel columns in a product chart

For `st:fd096-1:acceleration-potential` no specific initial pair is
prescribed. Apply the vector-slot rule of the section time connection
to the given pair. In ambient coordinates the projected time derivative
vanishes on the whole closed interval.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.BroadFace.Chart

open ClosedData
open Sharp (X)
open Sharp.Frame (Basis₂)
open Sharp.Frame.SlabField (vector)
open Transported.Along (tangent)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s Λ : ℝ} (H : Chart s Λ E M) {χ : OpenPartialHomeomorph M E} {z : ℝ × X}

local notation "S" => 𝓘(ℝ,E)
local notation "D" => cylinder 0 s X

theorem derivativeZ_chart (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (u : X) :
    H.transport.derivativeZ χ z u =
      fderivWithin ℝ (H.transport.ZIn χ) D z (1,0) u +
      H.n z • H.d.Γ χ (H.transport.ΦIn χ z) (H.d.LIn χ (H.transport.ΦIn χ z))
        (H.transport.ZIn χ z u) := by
  have hd := ((H.transport.smooth_ZIn hχ (H.on_face hz) hx).regular hz).differentiableWithinAt
    (by simp)
  rw [Transported.derivativeZ,Transported.Along.cov,
    H.transport.time_ΦIn hχ (H.on_face hz) hx,map_smul,smul_apply,
    fderivWithin_clm_apply (unique H.d.lt z hz) hd (differentiableWithinAt_const u)]
  simp only [fderivWithin_const_apply,add_apply,ContinuousLinearMap.comp_apply,zero_apply,
    map_zero,zero_add,ContinuousLinearMap.flip_apply]

variable (e : ℝ → X → Basis₂)
    (he : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × X => e z.1 z.2 i) (cylinder 0 s X))
    (hpar : ∀ z ∈ cylinder 0 s X, ∀ i, H.Dt (vector (fun y => e y.1 y.2 i)) z = 0)

include he hpar

theorem parallel_components (hz : z ∈ D) (i : Fin 2) :
    fderivWithin ℝ (fun y : ℝ × X => e y.1 y.2 i) D z (1,0) +
      H.A z (e z.1 z.2 i) = 0 := by
  have hd := time_derivative ((he i).differentiableOn (by simp) _ hz)
  have hh := ParallelFrame.dt_vector (u := fun y => e y.1 y.2 i) (x := z.2)
    H.d.lt hz.1 H.A hd
  exact hh.symm.trans (congrArg (Tensor.vectorEquiv X) (hpar z hz i) |>.trans (map_zero _))

theorem parallel_columnIn (hχ : χ ∈ maximalAtlas S ∞ M) (hz : z ∈ D)
    (hx : H.x z ∈ χ.source) (i : Fin 2) :
    H.d.projIn χ (H.transport.ΦIn χ z)
      (fderivWithin ℝ (H.columnIn e χ i) D z (1,0) +
        H.n z • H.d.Γ χ (H.transport.ΦIn χ z)
          (H.d.LIn χ (H.transport.ΦIn χ z)) (H.columnIn e χ i z)) = 0 := by
  have hd := ((H.transport.smooth_ZIn hχ (H.on_face hz) hx).regular hz).differentiableWithinAt
    (by simp)
  have he' := (he i).differentiableOn (by simp) _ hz
  have hZ (u : X) :
      H.d.projIn χ (H.transport.ΦIn χ z) (H.transport.derivativeZ χ z u) =
      H.transport.ZIn χ z (H.A z u) := H.transport.projected_derivativeZ hχ (H.on_face hz) hx u
  unfold columnIn
  rw [fderivWithin_clm_apply (unique H.d.lt z hz) hd he',add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_assoc,
    ← H.derivativeZ_chart hχ hz hx,map_add,hZ,H.proj_Z hχ hz hx,← map_add,
    H.parallel_components e he hpar hz,map_zero]

end Curvature.Optical.BroadFace.Chart
