import Curvature.Sharp.Setting.Slices.Basic
import Curvature.Fourier.TimeSlices.Slices

/-!
# Continuous time sections of the slab energy space

Carry the time and spatial weak identities to the same choice
of time representative. No endpoint values are prescribed.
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
variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (u : Energy T E)

local instance complete : CompleteSpace E := FiniteDimensional.complete ℂ E
local instance sepE : SeparableSpace E := by
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  infer_instance
local instance sep : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
  (Fourier.separable_euclidean_L2 2 ℝ).1


theorem weak_time :
    WeakTime 0 T (slice volume u.v) (slice volume u.dt) := by
  have hf := u.v_mem
  have hg := u.dt_mem
  rw [slab,time_open] at hf hg
  exact (Fourier.TimeSlices.weak_time_slices hf hg u.v_measurable u.dt_measurable).mp u.time_weak

theorem time_exists :
    ∃ U, Represents 0 T (slice volume u.v) (slice volume u.dt) U := by
  have hf := (Fourier.ProductL2.mem_slice u.v_measurable u.v_mem).1
  have hg := (Fourier.ProductL2.mem_slice u.dt_measurable u.dt_mem).1
  rw [time_open] at hf hg
  exact Fourier.TimeSlices.representative u.pos (hf.integrable (by norm_num))
    (hg.integrable (by norm_num)) u.weak_time

def value : ℝ → L2Class 2 E := u.time_exists.choose

theorem represents : Represents 0 T (slice volume u.v) (slice volume u.dt) u.value :=
  u.time_exists.choose_spec

theorem value_ae : u.value =ᵐ[time T] slice volume u.v := by
  rw [time_open]
  exact u.represents.ae

theorem value_joint : ∀ᵐ t ∂time T, ⇑(u.value t) =ᵐ[volume] fun x => u.v (t,x) := by
  filter_upwards [u.value_ae,slice_mem u.v_measurable u.v_mem] with t ht hs
  rw [ht]
  exact coe_slice hs

theorem value_continuous : ContinuousOn u.value (Icc 0 T) := u.represents.continuous

theorem value_unique {U : ℝ → L2Class 2 E} (hU : ContinuousOn U (Icc 0 T))
    (he : U =ᵐ[time T] slice volume u.v) : EqOn u.value U (Icc 0 T) := by
  rw [time_open] at he
  exact u.represents.unique u.pos hU he

theorem value_increment (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    u.value t - u.value s = ∫ r in s..t, slice volume u.dt r :=
  u.represents.increment s hs t ht

theorem gradient :
    ∀ᵐ t ∂time T, HasWeakGradient ⊤ (u.value t) (fun x => u.dx (t,x)) := by
  have hh (i : Fin 2) : ∀ᵐ t ∂time T, HasWeakDeriv volume ⊤ [axis i]
      (fun x => u.v (t,x)) (fun x => u.dx (t,x) i) := by
    have hf := u.v_mem
    have hg : MemLp (fun z => u.dx z i) 2 (slab T) := u.dx_mem.eval_piLp i
    have hm := (PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable u.dx_measurable
    rw [slab,time_open] at hf hg
    rw [time_open]
    exact (Fourier.TimeSlices.weak_space_slices (I := window 0 T) hf hg u.v_measurable hm
      (axis i)).mp (u.space_weak i)
  filter_upwards [ae_all_iff.mpr hh,u.value_joint] with t ht hv
  exact ⟨((Lp.memLp (u.value t)).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    fun i => (ht i).congr (ae_restrict_of_ae hv.symm) EventuallyEq.rfl⟩

end Energy
end Curvature.Sharp
