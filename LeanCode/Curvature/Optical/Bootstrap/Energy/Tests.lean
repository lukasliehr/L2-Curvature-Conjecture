import Curvature.Optical.Bootstrap.Energy.Dense
import Curvature.Optical.Hodge.Analysis.Energy
import Curvature.Sharp.Frame.Core

/-!
# Compact lists as a dense core for the two real graphs

For `st:fd112-2:frame` lift the very same compact list into
the Hodge graph and the planar graph. The Hodge endpoint norm
is computed by the value and the derivative on the frame.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Energy

open Sharp (X)
open Sharp.Frame (Leaf ListSpace)
open Sharp.Frame.Leaf (Test)
open scoped Sharp.Frame.Leaf

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t K : ℝ} (H : Hodge.Setting s E M) (ht : t ∈ Icc 0 s) {r : ℕ}

include ht in
theorem mem_test (f : Test r) : MemLp f 2 (H.area t) := by
  letI := H.area_finite ht
  exact f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

theorem mem_gradient (f : Test r) : MemLp (H.grad ht f) 2 (H.area t) := by
  letI := H.area_finite ht
  exact (H.grad_smooth ht f.contDiff).continuous.memLp_of_hasCompactSupport
    (H.grad_compact ht f.hasCompactSupport)

set_option backward.isDefEq.respectTransparency false

def lift (f : Test r) : H.graph ht ℝ r := by
  let z : WithLp 2 (H.H0 t ℝ r × H.G0 t ℝ r) :=
    WithLp.toLp 2 ((mem_test H ht f).toLp _,(mem_gradient H ht f).toLp _)
  have he : z ∈ H.core ht ℝ r := ⟨f,f.contDiff,f.hasCompactSupport,
    (mem_test H ht f).coeFn_toLp,(mem_gradient H ht f).coeFn_toLp⟩
  exact ⟨z,subset_closure he⟩

theorem lift_ae (f : Test r) : ⇑(H.include₁ ht ℝ r (lift H ht f)) =ᵐ[H.area t] f :=
  (mem_test H ht f).coeFn_toLp

theorem lift_grad (f : Test r) :
    ⇑(H.gradient₁ ht ℝ r (lift H ht f)) =ᵐ[H.area t] H.grad ht f :=
  (mem_gradient H ht f).coeFn_toLp

theorem lift_norm (f : Test r) :
    ‖lift H ht f‖ ^ 2 = (eLpNorm f 2 (H.area t)).toReal^2 +
      (eLpNorm (H.grad ht f) 2 (H.area t)).toReal^2 := by
  rw [H.graph_norm,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (lift_ae H ht f),
    eLpNorm_congr_ae (lift_grad H ht f)]

theorem lift_dense : DenseRange (lift (r := r) H ht) := by
  intro u
  apply closure_subtype.mpr
  have hh : u.val ∈ closure (H.core ht ℝ r : Set _) := u.property
  refine closure_mono ?_ hh
  rintro w ⟨f,hf,hk,he,hg⟩
  let φ : Test r := ⟨f,hf,hk,subset_univ _⟩
  refine ⟨lift H ht φ,mem_range_self φ,?_⟩
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext (Lp.ext ((lift_ae H ht φ).trans he.symm))
    (Lp.ext ((lift_grad H ht φ).trans hg.symm))

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000

theorem planar_dense (L : Leaf K) : DenseRange (L.lift (r := r)) := by
  intro u
  obtain ⟨f,hf⟩ := L.approximate u
  exact mem_closure_of_tendsto hf (.of_forall fun i => mem_range_self (f i))

end Curvature.Optical.Bootstrap.Energy
