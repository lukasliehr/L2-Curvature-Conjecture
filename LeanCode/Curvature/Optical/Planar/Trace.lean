import Curvature.Optical.Planar.Weak
import Curvature.Optical.Planar.Trace.Slices

/-!
# The time trace of planar bulk data

For (N3) of `st:planar:norms`, take the continuous representative in
the fixed Lebesgue L² space of component lists. Weak time derivatives
determine its increments. In the smooth case every actual slice,
including the initial one, represents the same class. The initial
horizontal field is recovered by the inverse frame map.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Planar.Geometry.Bulk

open Sharp (X slab)
open Sharp.Frame (basis Word ListSpace Smooth SlabField components)
open Fourier.ProductL2 (slice)
open Fourier.TimeSlices (Represents)
open Sobolev (L2Class)

variable {K T t : ℝ} {p q : ℕ} {A : Geometry K T} {F : SlabField p q}
    (u : A.Bulk F)

theorem weak_slices :
    Fourier.TimeSlices.WeakTime 0 T (slice volume (A.entries F))
      (slice volume (A.entries u.dt)) :=
  Planar.weak_slices u.value_mem u.time_mem u.weak_entries

theorem time_exists :
    ∃ U, Represents 0 T (slice volume (A.entries F)) (slice volume (A.entries u.dt)) U :=
  time_representation A.time.1 u.value_mem u.time_mem u.weak_entries

def value : ℝ → L2Class 2 (ListSpace (p+q)) := u.time_exists.choose

theorem represents :
    Represents 0 T (slice volume (A.entries F)) (slice volume (A.entries u.dt)) u.value :=
  u.time_exists.choose_spec

theorem timeValue : Hodge.TimeValue T (A.entries F) u.value :=
  timeValue_of_represents u.value_mem u.represents

theorem value_continuous : ContinuousOn u.value (Icc 0 T) := u.represents.continuous

theorem value_ae : u.value =ᵐ[Sharp.time T] slice volume (A.entries F) := by
  rw [Sharp.time_open]
  exact u.represents.ae

theorem value_joint : ∀ᵐ t ∂Sharp.time T, ⇑(u.value t) =ᵐ[volume] fun x => A.entries F (t,x) :=
  u.timeValue.ae

theorem value_unique {V : ℝ → L2Class 2 (ListSpace (p+q))}
    (hc : ContinuousOn V (Icc 0 T))
    (he : ∀ᵐ t ∂Sharp.time T, ⇑(V t) =ᵐ[volume] fun x => A.entries F (t,x)) :
    EqOn u.value V (Icc 0 T) :=
  u.timeValue.unique ⟨hc,he⟩ A.time.1

theorem value_congr {F' : SlabField p q} (v : A.Bulk F') (he : F =ᵐ[slab T] F') :
    EqOn u.value v.value (Icc 0 T) :=
  (u.timeValue.congr (v := A.entries F')
    (he.mono fun z hz => congrArg (components (A.e z.1 z.2) p q) hz)).unique v.timeValue A.time.1

theorem increment {r : ℝ} (hr : r ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    u.value t - u.value r = ∫ s in r..t, slice volume (A.entries u.dt) s :=
  u.represents.increment r hr t ht

theorem value_memLp : MemLp u.value 2 (Sharp.time T) :=
  (mem_time_slices u.value_mem).1.ae_eq u.value_ae.symm

theorem derivative_memLp : MemLp (slice volume (A.entries u.dt)) 2 (Sharp.time T) :=
  (mem_time_slices u.time_mem).1

theorem value_classical (hf : Smooth T F) (ht : t ∈ Icc 0 T) :
    ⇑(u.value t) =ᵐ[volume] fun x => A.entries F (t,x) :=
  u.timeValue.classical A.time.1 (A.smooth_entries hf).continuousOn ht

include u in
theorem classical_slice (hf : Smooth T F) (ht : t ∈ Icc 0 T) :
    MemLp (fun x => A.entries F (t,x)) 2 volume :=
  (Lp.memLp (u.value t)).ae_eq (u.value_classical hf ht)

theorem value_eq (hf : Smooth T F) (ht : t ∈ Icc 0 T) :
    u.value t = (u.classical_slice hf ht).toLp _ :=
  Lp.ext ((u.value_classical hf ht).trans (u.classical_slice hf ht).coeFn_toLp.symm)

def initial (x : X) : Tensor X p q := (components (A.e 0 x) p q).symm (u.value 0 x)

theorem initial_read (x : X) :
    components (A.e 0 x) p q (u.initial x) = u.value 0 x :=
  LinearEquiv.apply_symm_apply _ _

theorem initial_classical (hf : Smooth T F) : u.initial =ᵐ[volume] fun x => F (0,x) := by
  filter_upwards [u.value_classical hf (left_mem_Icc.mpr A.time.1.le)] with x hx
  apply (components (A.e 0 x) p q).injective
  exact (u.initial_read x).trans hx

end Curvature.Optical.Planar.Geometry.Bulk
