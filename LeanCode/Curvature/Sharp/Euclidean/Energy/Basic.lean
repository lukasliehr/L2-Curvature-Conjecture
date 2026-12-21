import Curvature.Sharp.Setting.Slices.Basic
import Curvature.Sharp.Euclidean.Derivative
import Curvature.Sobolev.RealSobolev

/-!
# Real slab energy inputs

The weak fields may be specified using arbitrary measurable
representatives. The chosen strong representatives only enter
the construction of continuous sections and initial traces.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs Complexified Gradient axis HasWeakDeriv HasWeakGradient)
open Sobolev.Complexified (embed)

structure RealEnergy (T : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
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

namespace RealEnergy

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem of_weak (hp : 0 < T) {v dt : ℝ × X → E} {dx : ℝ × X → Gradient 2 E}
    (hv : MemLp v 2 (slab T)) (ht : MemLp dt 2 (slab T)) (hx : MemLp dx 2 (slab T))
    (hdt : HasWeakDeriv volume (openSlab T) [(1,0)] v dt)
    (hdx : ∀ i, HasWeakDeriv volume (openSlab T) [(0,axis i)] v (fun z => dx z i)) :
    ∃ u : RealEnergy T E, v =ᵐ[slab T] u.v ∧ dt =ᵐ[slab T] u.dt ∧ dx =ᵐ[slab T] u.dx := by
  have he := hv.1.ae_eq_mk
  have hf := ht.1.ae_eq_mk
  have hg := hx.1.ae_eq_mk
  refine ⟨⟨hp,_,_,_,hv.1.stronglyMeasurable_mk,ht.1.stronglyMeasurable_mk,
    hx.1.stronglyMeasurable_mk,hv.ae_eq he,ht.ae_eq hf,hx.ae_eq hg,?_,?_⟩,he,hf,hg⟩
  · exact hdt.congr (by rw [← slab_open]; exact he) (by rw [← slab_open]; exact hf)
  · intro i
    refine (hdx i).congr (by rw [← slab_open]; exact he) ?_
    rw [← slab_open]
    exact hg.mono fun _ eq => congrArg (fun w : Gradient 2 E => w i) eq

variable [FiniteDimensional ℝ E] (u : RealEnergy T E)

def complex : Energy T (Complexified E) where
  pos := u.pos
  v := embed ∘ u.v
  dt := embed ∘ u.dt
  dx := Sobolev.embedGradient ∘ u.dx
  v_measurable := embed.continuous.comp_stronglyMeasurable u.v_measurable
  dt_measurable := embed.continuous.comp_stronglyMeasurable u.dt_measurable
  dx_measurable := by
    have hc : Continuous (Sobolev.embedGradient (d := 2) (E := E)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => Complexified E)).comp (continuous_pi fun i =>
        embed.continuous.comp (PiLp.continuous_apply 2 _ i))
    exact hc.comp_stronglyMeasurable u.dx_measurable
  v_mem := Complexified.memLp_embed_iff.mpr u.v_mem
  dt_mem := Complexified.memLp_embed_iff.mpr u.dt_mem
  dx_mem := memLp_piLp_iff.mpr fun i => Complexified.memLp_embed_iff.mpr (u.dx_mem.eval_piLp i)
  time_weak := Sobolev.weakDeriv_embed_iff.mpr u.time_weak
  space_weak := fun i => Sobolev.weakDeriv_embed_iff.mpr (u.space_weak i)

theorem unique (w : RealEnergy T E) (he : u.v =ᵐ[slab T] w.v) :
    u.dt =ᵐ[slab T] w.dt ∧ u.dx =ᵐ[slab T] w.dx := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [slab_open] at he ⊢
  refine ⟨(u.time_weak.congr he EventuallyEq.rfl).unique w.time_weak,?_⟩
  have hh := ae_all_iff.mpr fun i =>
    ((u.space_weak i).congr he EventuallyEq.rfl).unique (w.space_weak i)
  filter_upwards [hh] with z hz using PiLp.ext fun i => hz i

end RealEnergy
end Curvature.Sharp
