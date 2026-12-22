import Curvature.Heat.Parameter
import Curvature.Sharp.Frame.Slab

/-!
# Measurable calculus on a smooth sharp trace slab

For `st:sharp-b:bands-supply`, the spatial derivatives on the two
closed faces are supplied by the slab smoothness assumption.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Heat.Parameter

open Sharp.Frame (Slab)
open Plane (X)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000

variable {T : ℝ} {r : ℕ}

/-- Smooth slabs supply the four joint continuity assertions, using the
spatial derivative on the closed slab even at its two time faces. -/
theorem slab_joint {c : ℝ} (A : Slab c T) :
    Joint (K := fun _ => c) (M := fun _ => ENNReal.ofReal c)
      (fun t : Time T => A.leaf t t.property) := by
  let j := fun z : Time T × X => ((z.1 : ℝ),z.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm (z : Time T × X) : j z ∈ Icc 0 T ×ˢ (univ : Set X) := ⟨z.1.property,mem_univ _⟩
  exact ⟨A.metric.continuousOn.comp_continuous hj hm,
    (Slab.spatial (f := fun t => (A.P t).g) A.time.1 A.metric).continuousOn.comp_continuous hj hm,
    fun i => (A.smooth i).continuousOn.comp_continuous hj hm,
    fun i => (Slab.spatial (f := fun t x => A.e t x i) A.time.1
      (A.smooth i)).continuousOn.comp_continuous hj hm⟩

theorem slab_calculus {c : ℝ} (A : Slab c T) (g : Symbol)
    {u : Time T → Lists r} (hu : StronglyMeasurable[completed T] u) :
    StronglyMeasurable[completed T] (fun t => op (A.leaf t t.property) r g (u t)) ∧
    Measurable[completed T,_] (fun t =>
      ‖(((A.leaf t t.property).bundle r).realForm (A.P t)).op g
        ((S (A.leaf t t.property) r).symm (u t))‖) :=
  measurable_calculus A.time (slab_joint A) g hu

end Curvature.Heat.Parameter
