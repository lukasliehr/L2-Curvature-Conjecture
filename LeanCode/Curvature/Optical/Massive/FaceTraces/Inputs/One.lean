import Curvature.Optical.Massive.Slice.Morrey.Product
import Curvature.Sobolev.RealSobolev

/-!
# Real and complex order-one realizations of the same block

A real energy record treats the complex block as a real component
space. At order one both Fourier norms are exactly the graph norm
for the same weak derivatives. This gives a continuous isometry
on the entire space and hence a measurable choice on time slices.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces.Inputs

open Sharp (X Cutoff time slab)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W]

theorem realize (u : Hs.realSpace 1 2 W) :
    ∃ v : Hs 1 2 W, Hs.physical zero_le_one v = Hs.realPhysical zero_le_one u ∧ ‖v‖ = ‖u‖ := by
  obtain ⟨g,hg⟩ := Hs.real_exists_gradient u
  obtain ⟨v,hv,_⟩ := Slice.Morrey.realize (Lp.memLp _) (Lp.memLp _) hg
  have he : Hs.physical zero_le_one v = Hs.realPhysical zero_le_one u := Lp.ext hv
  refine ⟨v,he,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  have h : Sobolev.HasWeakGradient ⊤ (Hs.physical zero_le_one v) g := by rw [he]; exact hg
  rw [Hs.norm_one_sq h,Hs.real_norm_one_sq hg,he]

def one : Hs.realSpace 1 2 W →ₗᵢ[ℝ] Hs 1 2 W where
  toFun u := (realize u).choose
  map_add' u v := by
    apply Hs.physical_injective zero_le_one
    rw [(realize (u+v)).choose_spec.1,map_add,map_add,
      (realize u).choose_spec.1,(realize v).choose_spec.1]
  map_smul' c u := by
    apply Hs.physical_injective zero_le_one
    rw [RingHom.id_apply,(Hs.physical zero_le_one).map_smul_of_tower,
      (realize u).choose_spec.1,(realize (c • u)).choose_spec.1,map_smul]
  norm_map' u := (realize u).choose_spec.2

theorem one_physical (u : Hs.realSpace 1 2 W) :
    Hs.physical zero_le_one (one u) = Hs.realPhysical zero_le_one u := (realize u).choose_spec.1

end Curvature.Optical.Massive.FaceTraces.Inputs
