import Curvature.Heat.Parameter.Frame
import Curvature.Heat.Parameter.Selection

/-!
# Measurable calculus in a varying geometric pivot

The fixed-input argument uses compact lists only. The result on dense
inputs extends to strongly measurable lists by pointwise continuity,
first in each individual leaf and then along the Bernstein sequence.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Heat.Parameter

open Sharp.Frame (Leaf)
open Sharp.Frame.Leaf (Test)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000

variable {I : Type*} [TopologicalSpace I] [SecondCountableTopology I]
    [MeasurableSpace I] [OpensMeasurableSpace I]
    {K : I → ℝ} {M : I → ℝ≥0∞}
    {L : ∀ t, Leaf (K t) (M t)} {r : ℕ}

namespace Joint
variable (h : Joint L)
include h

theorem coord_test (f : Test r) :
    StronglyMeasurable (fun t => op (L t) r coord (testClass f)) := by
  let R (t : I) (w : (L t).Space r) := (L t).read r ((L t).include₁ r w)
  have hc : ∀ t, Continuous (R t) :=
    fun t => ((L t).read r).continuous.comp ((L t).include₁ r).continuous
  have hm := minimize_distance (V := fun t => (L t).Space r)
    (fun v t => energy (L t) f v) (h.energy_continuous f)
    testClass (fun t v => (L t).lift v) (fun t => minimizer (L t) f)
    (fun t => (L t).approximate _) R hc (fun t => read_lift (L t))
    (fun t => minimum (L t) f) (fun t => minimizer_identity (L t) f)
  have he : (fun t => R t (minimizer (L t) f)) =
      (fun t => op (L t) r coord (testClass f)) := funext fun t => minimizer_value (L t) f
  exact he ▸ hm

variable [Nonempty I]

theorem resolvent {u : I → Lists r} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => op (L t) r coord (u t)) :=
  of_dense (testClass_dense (L (Classical.arbitrary I)) r)
    (fun t => op (L t) r coord) (fun t => (op (L t) r coord).continuous)
    h.coord_test hu

omit [SecondCountableTopology I] in
theorem pivot {u : I → Lists r} (hu : StronglyMeasurable u) :
    Measurable (fun t => ‖(S (L t) r).symm (u t)‖) := by
  refine (of_dense (testClass_dense (L (Classical.arbitrary I)) r)
    (fun t x => ‖(S (L t) r).symm x‖) (fun t => (S (L t) r).symm.continuous.norm)
    (fun f => ?_) hu).measurable
  have he : (fun t => ‖(S (L t) r).symm (testClass f)‖) =
      fun t => √(pivotSq (L t) f) := funext fun t => pivot_test (L t) f
  rw [he]
  exact (h.pivot_continuous f).sqrt.stronglyMeasurable

theorem calculus (g : Symbol) {u : I → Lists r} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => op (L t) r g (u t)) ∧
    Measurable (fun t =>
      ‖(((L t).bundle r).realForm (L t).P).op g ((S (L t) r).symm (u t))‖) := by
  have hm := of_resolvent (fun t => op (L t) r) (fun t => op_continuous (L t) r)
    (fun hv => h.resolvent hv) g hu
  refine ⟨hm,?_⟩
  have he : (fun t => ‖(S (L t) r).symm (op (L t) r g (u t))‖) =
      (fun t => ‖(((L t).bundle r).realForm (L t).P).op g ((S (L t) r).symm (u t))‖) :=
    funext fun t => congrArg norm ((S (L t) r).symm_apply_apply _)
  exact he ▸ h.pivot hm

end Joint
end Curvature.Heat.Parameter
