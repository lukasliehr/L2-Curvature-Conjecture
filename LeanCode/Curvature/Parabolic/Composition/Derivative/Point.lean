import Curvature.Parabolic.Composition.Derivative.Chain
import Curvature.Parabolic.Composition.Param

/-!
# Pointwise derivative of a coefficient family

For `sc:parabolic:composition`, the auxiliary extension off the
parameter domain is immaterial on a neighborhood of each point
under consideration. Evaluate the operator built from the rows
of parameter and jet derivatives.
-/

open Filter MeasureTheory Metric Set
open scoped Real Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Composition.Param

open Sobolev (Domain Hs)
open Sobolev.Product (H4)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {G : Domain d → X × Z → ℝ} {P : Set (Domain d)}
    {y₀ y₁ : X} {r : ℝ} (h : Param G P y₀ y₁ r)

theorem point (z : Domain d × H4 Z) (hz : z.1 ∈ P) (x : X) :
    HasFDerivAt (fun w => rep (h.value w) x)
      ((eval x).comp (Derivative.field (fun i => (h.param i).value z)
        (fun j => (h.jet (.inr j)).value z)
        (fun j => der (.inr j) (G z.1) (y₁,0)))) z := by
  have hd (w : X × Z) := ((h.at_point hz w).differentiableAt (by simp)).hasFDerivAt
  refine (Derivative.evaluated (z := z) (x := x) (y₁ := y₁)
    (hd (x,rep z.2 x)) (hd (y₁,0)) ?_ ?_).congr_of_eventuallyEq ?_
  · intro i
    rw [(h.param i).value_apply hz,h.dparam_eq hz,h.dparam_eq hz]
  · intro j
    rw [(h.jet (.inr j)).value_apply hz,sub_add_cancel,h.der_eq hz]
    rfl
  filter_upwards [(continuous_fst.continuousAt (x := z)).eventually
    (h.isOpen.mem_nhds hz)] with w hw
  exact h.value_apply (z := w) hw x

end Curvature.Parabolic.Composition.Param
