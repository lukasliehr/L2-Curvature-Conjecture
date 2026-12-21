import Curvature.Geometry.ParameterRegularity.Commute

/-!
# Interior parameter directions along a map

For `st:fd010-1:parameter-calculus` and `st:fd010-1:normal-second-form`,
identify the spatial and temporal directions used by the ambient connection
calculus. The mixed assertions require no second time derivative.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parameter
open Sobolev (Domain axis)
open AlongMap (part RegularAt MixedAt of_contDiffAt)

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {U : Set (Domain d)} {f : ℝ × Domain d → E} {x : ℝ × Domain d}

theorem line_space_iff (i : Fin d) (v : E) :
    HasLineDerivAt ℝ f v x (0,axis i) ↔
      HasLineDerivAt ℝ (fun y => f (x.1,y)) v x.2 (axis i) := by
  obtain ⟨t,y⟩ := x
  simp [HasLineDerivAt, Prod.mk_add_mk]

theorem part_space (i : Fin d) (f : ℝ × Domain d → E) : part (0,axis i) f = space i f := by
  funext z
  obtain ⟨t,y⟩ := z
  simp [part,space,lineDeriv,Prod.mk_add_mk]

theorem Regular.part_time (h : Regular I U f) :
    EqOn (part (1,0) f) (time I f) (interior I ×ˢ U) := by
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  have hd := (h.base.hasTime t (interior_subset ht) y hy).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  apply HasLineDerivAt.lineDeriv
  have h₀ : HasDerivAt (fun s => f (s,y)) (time I f (t,y)) (t+0) := by simpa using hd
  simpa [HasLineDerivAt,Prod.mk_add_mk] using h₀.comp_const_add t 0

theorem Regular.mixed_space (h : Regular I U f) (i j : Fin d) (hx : x ∈ interior I ×ˢ U) :
    MixedAt (0,axis i) (0,axis j) f x := by
  have ho := (isOpen_interior.prod h.openSpace).mem_nhds hx
  refine ⟨of_contDiffAt _ (h.joint.contDiffAt ho),of_contDiffAt _ (h.joint.contDiffAt ho),?_,?_⟩
  · rw [part_space]
    exact of_contDiffAt _ ((h.space j).joint.contDiffAt ho)
  · rw [part_space]
    exact of_contDiffAt _ ((h.space i).joint.contDiffAt ho)

theorem Regular.mixed_time [CompleteSpace E] (h : Regular I U f) (i : Fin d)
    (hx : x ∈ interior I ×ˢ U) : MixedAt (1,0) (0,axis i) f x := by
  have ho := (isOpen_interior.prod h.openSpace).mem_nhds hx
  have hn : I ×ˢ U ∈ 𝓝 x := mem_of_superset ho (prod_mono interior_subset Subset.rfl)
  refine ⟨of_contDiffAt _ (h.joint.contDiffAt ho),of_contDiffAt _ (h.joint.contDiffAt ho),?_,?_⟩
  · rw [part_space]
    exact of_contDiffAt _ ((h.space i).joint.contDiffAt ho)
  · apply RegularAt.congr (f := time I f) _ (h.part_time.eventuallyEq_of_mem ho)
    refine ⟨h.base.continuousTime.continuousAt hn,?_,?_⟩
    · filter_upwards [hn] with z hz
      exact ((line_space_iff (f := time I f) (x := z) i _).mpr
        (h.space_time i hz.1 hz.2)).lineDifferentiableAt
    · rw [part_space]
      exact ((h.space i).base.continuousTime.continuousAt hn).congr_of_eventuallyEq
        ((h.commute [i]).eventuallyEq_of_mem hn)

end Curvature.Parameter
