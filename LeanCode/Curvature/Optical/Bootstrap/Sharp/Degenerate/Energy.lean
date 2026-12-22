import Curvature.Optical.Bootstrap.Degenerate
import Curvature.Optical.Bootstrap.Resolvent.Comparison

/-!
# The zero primitive in the two energy conventions

For the degenerate branches of `st:a16-sharp:main`, exhibit zero
weak derivatives in both coordinate systems. The trace is taken
from the actual continuous component path, so its value is zero
also at the initial endpoint.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab)
open Sharp.Frame (Leaf SlabField ListSpace)
open Sobolev (L2Class)
open Angular (Space)
open Heat (Profiles)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal

variable {K s : ℝ} (P : Planar.Geometry K s) (H : Hodge.Setting s Space Space)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 400000

theorem zero_entries (r : ℕ) : P.entries (0 : SlabField 0 r) = 0 := by
  funext z
  simp [Planar.Geometry.entries]

theorem zero_time_derivative (r : ℕ) : Planar.WeakTime s P.B (0 : SlabField 0 r) 0 := by
  intro i j
  simp only [Pi.zero_apply,map_zero,sub_zero]
  exact ⟨locallyIntegrableOn_zero,locallyIntegrableOn_zero,fun _ => by simp⟩

theorem zero_space_derivative (r : ℕ) : Planar.WeakSpace s P.P (0 : SlabField 0 r) 0 := by
  intro a i j
  simp only [Pi.zero_apply,map_zero,sub_zero]
  exact ⟨locallyIntegrableOn_zero,locallyIntegrableOn_zero,fun _ => by simp⟩

def zeroBulk (r : ℕ) : P.Bulk (0 : SlabField 0 r) where
  dt := 0
  dx := 0
  time_weak := zero_time_derivative P r
  space_weak := zero_space_derivative P r
  value_mem := by rw [zero_entries]; exact MemLp.zero
  time_mem := by rw [zero_entries]; exact MemLp.zero
  space_mem := by rw [zero_entries]; exact MemLp.zero

theorem zero_value (r : ℕ) {t : ℝ} (ht : t ∈ Icc 0 s) : (zeroBulk P r).value t = 0 := by
  refine (zeroBulk P r).value_unique (V := fun _ => 0) continuousOn_const ?_ ht
  rw [zero_entries]
  exact .of_forall fun _ => Lp.coeFn_zero _ _ _

theorem zero_initial (r : ℕ) : (zeroBulk P r).initial =ᵐ[volume] 0 := by
  have he := Lp.coeFn_zero (ListSpace (0+r)) 2 (volume : Measure X)
  filter_upwards [he] with x hx
  rw [Planar.Geometry.Bulk.initial,zero_value P r (left_mem_Icc.mpr P.time.1.le),hx]
  exact map_zero _

theorem zero_trace (r : ℕ) : (zeroBulk P r).trace = 0 := by
  rw [Planar.Geometry.Bulk.trace,zero_value P r (left_mem_Icc.mpr P.time.1.le),map_zero]

theorem zero_planar_energy (r : ℕ) : P.energy (0 : SlabField 0 r) = 0 := by
  rw [P.energy_of_bulk (zeroBulk P r),Planar.Geometry.Bulk.size,
    Planar.Geometry.Bulk.traceSize,zero_trace,Interpolation.Pair.size_zero]
  change P.two (0 : SlabField 0 r) + P.two (0 : SlabField 0 (r+1)) +
    P.two (0 : SlabField 0 r) + 0 = 0
  simp only [P.two_eq,zero_entries,eLpNorm_zero,add_zero]

def zeroData (r : ℕ) : H.EnergyData (0 : PlaneEvent → ListSpace r) where
  dt := 0
  dx := 0
  mem := MemLp.zero
  time_mem := MemLp.zero
  space_mem := MemLp.zero
  time_weak := Degenerate.zero_derivative
  space_weak := by intro Z; simp

theorem zero_path (r : ℕ) {t : ℝ} (ht : t ∈ Icc 0 s) : (zeroData H r).value t = 0 :=
  (zeroData H r).timeValue.unique
    (w' := fun _ => 0) ⟨continuousOn_const,.of_forall fun _ => Lp.coeFn_zero _ _ _⟩ H.time.1 ht

theorem zero_cap_size (r : ℕ) : H.capSize (0 : L2Class 2 (ListSpace r)) = 0 := by
  have h : ⇑(0 : L2Class 2 (ListSpace r)) =ᵐ[H.area 0] 0 :=
    (H.area_ae H.initial).mpr (Lp.coeFn_zero _ _ _)
  have hm := (show MemLp (0 : X → ListSpace r) 2 (H.area 0) from MemLp.zero).ae_eq h.symm
  have he : hm.toLp _ = 0 := Lp.ext (hm.coeFn_toLp.trans (h.trans (Lp.coeFn_zero _ _ _).symm))
  rw [Hodge.Setting.capSize,dif_pos hm,he,Hodge.Setting.HsSize,Interpolation.Pair.size_zero]

theorem zero_energy (r : ℕ) : H.energy (0 : PlaneEvent → ListSpace r) = 0 := by
  rw [(H.sizes (zeroData H r)).2,Hodge.Setting.EnergyData.size,zero_path H r H.initial,
    zero_cap_size,Hodge.Setting.EnergyData.bulk]
  simp [zeroData]

theorem zero_fractional {M : ℝ≥0∞} (L : Leaf K M) (r : ℕ) :
    Planar.fractional L (1/2) (0 : Field r) = 0 := by
  have hl : L.list (0 : Field r) = 0 := by
    funext x
    simp [Sharp.Frame.Leaf.list]
  have hm : MemLp (L.list (0 : Field r)) 2 L.P.μ := by rw [hl]; exact MemLp.zero
  have he : hm.toLp _ = 0 :=
    Lp.ext (hm.coeFn_toLp.trans ((EventuallyEq.of_eq hl).trans (Lp.coeFn_zero _ _ _).symm))
  rw [Planar.fractional,dif_pos hm,he,Interpolation.Pair.size_zero]

end Curvature.Optical.Bootstrap.SharpEstimate
