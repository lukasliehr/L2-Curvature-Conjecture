import Curvature.Sharp.Setting.Basic
import Curvature.Sharp.Subspace
import Curvature.Fourier.TimeSlices.Representative
import Curvature.Sobolev.Gradient

/-!
# Weak slab energy data

For Definition 23.1(5) the weak identities use the open slab.
Norms use the closed time interval. Null endpoints do not change
the product measure.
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


def openSlab (T : ℝ) : Opens (ℝ × X) :=
  ⟨Ioo 0 T ×ˢ univ,isOpen_Ioo.prod isOpen_univ⟩

theorem time_open (T : ℝ) : time T = length 0 T :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

theorem slab_open (T : ℝ) :
    slab T = (volume : Measure (ℝ × X)).restrict (openSlab T) := by
  rw [slab,time_open,length]
  change _ = (volume.prod volume).restrict (Ioo 0 T ×ˢ (univ : Set X))
  rw [← Measure.prod_restrict,Measure.restrict_univ]

structure Energy (T : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  pos : 0 < T
  v : ℝ × X → E
  dt : ℝ × X → E
  dx : ℝ × X → Gradient 2 E
  v_measurable : StronglyMeasurable v
  dt_measurable : StronglyMeasurable dt
  dx_measurable : StronglyMeasurable dx
  v_mem : MemLp v 2 (slab T)
  dt_mem : MemLp dt 2 (slab T)
  dx_mem : MemLp dx 2 (slab T)
  time_weak : HasWeakDeriv volume (openSlab T) [(1,0)] v dt
  space_weak : ∀ i, HasWeakDeriv volume (openSlab T) [(0,axis i)] v (fun z => dx z i)

end Curvature.Sharp
