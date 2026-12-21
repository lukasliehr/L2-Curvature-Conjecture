import Curvature.Sharp.Setting.Slices.Value

/-!
# Changing slab representatives

Every weak energy triple admits jointly strongly measurable
representatives. The continuous time section is independent of
their values on null sets.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)
open Fourier.ProductL2 (slice slice_mem coe_slice)
open Fourier.TimeSlices (window length WeakTime Represents)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Energy
variable {T : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {v dt : ℝ × X → F} {dx : ℝ × X → Gradient 2 F}

theorem of_classes (hT : 0 < T)
    (hv : MemLp v 2 (slab T)) (hd : MemLp dt 2 (slab T)) (hg : MemLp dx 2 (slab T))
    (ht : HasWeakDeriv volume (openSlab T) [(1,0)] v dt)
    (hx : ∀ i, HasWeakDeriv volume (openSlab T) [(0,axis i)] v (fun z => dx z i)) :
    ∃ u : Energy T F, u.v =ᵐ[slab T] v ∧ u.dt =ᵐ[slab T] dt ∧ u.dx =ᵐ[slab T] dx := by
  have he := hv.1.ae_eq_mk
  have hf := hd.1.ae_eq_mk
  have hj := hg.1.ae_eq_mk
  refine ⟨⟨hT,_,_,_,hv.1.stronglyMeasurable_mk,hd.1.stronglyMeasurable_mk,
    hg.1.stronglyMeasurable_mk,hv.ae_eq he,hd.ae_eq hf,hg.ae_eq hj,?_,?_⟩,
    he.symm,hf.symm,hj.symm⟩
  · exact ht.congr (by rw [← slab_open]; exact he) (by rw [← slab_open]; exact hf)
  · intro i
    refine (hx i).congr (by rw [← slab_open]; exact he) ?_
    rw [← slab_open]
    exact hj.mono fun _ h => congrArg (fun z : Gradient 2 F => z i) h

variable [FiniteDimensional ℂ F]
attribute [local instance] complete sepE sep

theorem value_congr {u w : Energy T F} (he : u.v =ᵐ[slab T] w.v) :
    EqOn u.value w.value (Icc 0 T) := by
  refine u.value_unique w.value_continuous (w.value_ae.trans ?_)
  filter_upwards [Measure.ae_ae_of_ae_prod he,slice_mem u.v_measurable u.v_mem] with t ht hu
  have hh : (fun y => u.v (t,y)) =ᵐ[volume] fun y => w.v (t,y) := ht
  exact Fourier.ProductL2.slice_of_ae (hh.symm.trans (coe_slice hu).symm)

end Energy
end Curvature.Sharp
