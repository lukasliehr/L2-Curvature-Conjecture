import Curvature.Optical.Planar.Bands.Time
import Curvature.Sharp.Lists.Energy

/-!
# Extended slab energy of complex lists

For `st:planar:norms` (N5) the real energy is
`Sharp.Euclidean.energy`. For complex lists use the weak slab
energy, keeping the trace of the unique continuous representative.
Both definitions assign infinity outside their domains.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Planar.Bands

open Sharp (Energy X slab openSlab)
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv)

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : ℝ × X → E}

def InComplexEnergy (T : ℝ) (u : ℝ × X → E) : Prop :=
  ∃ w : Energy T E, u =ᵐ[slab T] w.v

theorem inComplexEnergy_iff (hT : 0 < T) :
    InComplexEnergy T u ↔ MemLp u 2 (slab T) ∧
      ∃ (dt : ℝ × X → E) (dx : ℝ × X → Gradient 2 E),
        MemLp dt 2 (slab T) ∧ MemLp dx 2 (slab T) ∧
        HasWeakDeriv volume (openSlab T) [(1,0)] u dt ∧
        ∀ i, HasWeakDeriv volume (openSlab T) [(0,axis i)] u (fun z => dx z i) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w.v_mem.ae_eq hw.symm,w.dt,w.dx,w.dt_mem,w.dx_mem,?_⟩
    rw [Sharp.slab_open] at hw
    exact ⟨w.time_weak.congr hw.symm .rfl,fun i => (w.space_weak i).congr hw.symm .rfl⟩
  · rintro ⟨hu,dt,dx,ht,hx,ht',hx'⟩
    obtain ⟨w,he,_⟩ := Energy.of_classes hT hu ht hx ht' hx'
    exact ⟨w,he.symm⟩

variable [FiniteDimensional ℂ E]
attribute [local instance] Energy.complete Energy.sepE Energy.sep

theorem initial_congr {f g : Energy T E} (h : f.v =ᵐ[slab T] g.v) : f.initial = g.initial := by
  apply Hs.physical_injective (by norm_num)
  rw [f.initial_eq,g.initial_eq]
  exact Energy.value_congr h (left_mem_Icc.mpr f.pos.le)

theorem E_congr {f g : Energy T E} (h : f.v =ᵐ[slab T] g.v) : f.E = g.E := by
  have he : g.v =ᵐ[volume.restrict (openSlab T)] f.v := by rw [← Sharp.slab_open]; exact h.symm
  obtain ⟨ht,hx⟩ := f.derivative_unique (g.time_weak.congr he .rfl)
    (fun i => (g.space_weak i).congr he .rfl)
  rw [Energy.E,Energy.E,eLpNorm_congr_ae ht,eLpNorm_congr_ae hx,eLpNorm_congr_ae h,initial_congr h]

open scoped Classical in
def complexEnergy (T : ℝ) (u : ℝ × X → E) :=
  if h : InComplexEnergy T u then ENNReal.ofReal h.choose.E else ⊤

theorem complexEnergy_of_ae {w : Energy T E} (h : u =ᵐ[slab T] w.v) :
    complexEnergy T u = ENNReal.ofReal w.E := by
  have hu : InComplexEnergy T u := ⟨w,h⟩
  rw [complexEnergy,dif_pos hu,E_congr (hu.choose_spec.symm.trans h)]

theorem complexEnergy_eq {w : Energy T E} (h : u =ᵐ[slab T] w.v) :
    complexEnergy T u = eLpNorm w.dt 2 (slab T) + eLpNorm w.dx 2 (slab T) +
      eLpNorm u 2 (slab T) + ‖w.initial‖ₑ := by
  rw [complexEnergy_of_ae h,w.E_enorm,eLpNorm_congr_ae h]

theorem complexEnergy_outside (h : ¬InComplexEnergy T u) : complexEnergy T u = ⊤ := dif_neg h

theorem complexEnergy_finite : complexEnergy T u < ⊤ ↔ InComplexEnergy T u := by
  by_cases hu : InComplexEnergy T u
  · exact iff_of_true ((complexEnergy_of_ae hu.choose_spec).trans_lt ENNReal.ofReal_lt_top) hu
  · simp [hu,complexEnergy_outside hu]

theorem complexEnergy_congr (he : u =ᵐ[slab T] v) :
    complexEnergy T u = complexEnergy T v := by
  by_cases h : InComplexEnergy T u
  · rw [complexEnergy_of_ae h.choose_spec,complexEnergy_of_ae (he.symm.trans h.choose_spec)]
  · rw [complexEnergy_outside h,complexEnergy_outside]
    exact fun ⟨w,hw⟩ => h ⟨w,he.trans hw⟩

theorem complex_trace (h : InComplexEnergy T u) :
    ∃ (v : ℝ → L2Class 2 E) (f : Sharp.H (1/2) E), ContinuousOn v (Icc 0 T) ∧
      (∀ᵐ t ∂Sharp.time T, ⇑(v t) =ᵐ[volume] fun x => u (t,x)) ∧
      Hs.physical (by norm_num) f = v 0 := by
  obtain ⟨w,he⟩ := h
  refine ⟨w.value,w.initial,w.value_continuous,?_,w.initial_eq⟩
  filter_upwards [w.value_joint,Measure.ae_ae_of_ae_prod he] with t ht he'
  exact ht.trans (EventuallyEq.symm he')

end Curvature.Optical.Planar.Bands
