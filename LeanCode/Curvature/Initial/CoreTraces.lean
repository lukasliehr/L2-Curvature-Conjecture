import Curvature.Initial.CoreTraces.Area
import Curvature.Initial.CoreTraces.Strip

/-!
# Core leaf estimates for the auxiliary and physical graphs

In `st:fd089-2:selected-graphs`, the auxiliary lapse gradient and
the tangential derivative of the angular lapse for the physical
metric are measured on the very same selected graph. The transfer
uses identities on an open set before restricting the measure.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CoreTraces
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Inversion (Seed)
open Bounds (GraphData)
open CoreAgreement (Match direction)
open SelectedCartesian (core)
open ShellPointwise (area gradLength dPa)
open ForcedStrip

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

variable {g h k : Field} {u : Seed} {F : Phase} {τ : Types} {CL ε : ℝ}
    (H : Datum τ CL ε g k F) (hs : ε ≤ Second.threshold CL)
    (d : GraphData h u) (hm : Match g F d.toRegular)
    (hQ : ∀ w, (d.coords w).Q = F.Q w) (w : Sphere)

include hm

theorem grad_eq : EqOn (gradLength d.toRegular (d.a w))
    (Low.vectorSize g (F.gradScalar g w (F.a g w))) core := by
  intro x hx
  change Continuity.length (h x) (d.cartesian.grad (d.a w) x) = _
  rw [hm.metric hx,hm.scalar (hm.lapse w) w hx]
  rfl

include H

theorem angular_eq : EqOn (dPa d.toRegular w) (roundLength F g w) core := by
  intro x hx
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : d.tangential w (fun y => SelectedCartesian.da d.toRegular w y i) x =
      F.dP g w (F.v w g (direction w i)) x :=
    hm.dPv H (direction w i) hx
  change Continuity.length (h x) (d.tangential w _ x) ^ 2 = _
  rw [hm.metric hx,hd]
  rfl

include hQ hs

theorem estimates (s : ℝ) :
    eLpNorm (gradLength d.toRegular (d.a w)) 2 ((area d w s).restrict core) ≤
        ENNReal.ofReal (cost CL * ε) ∧
    eLpNorm (dPa d.toRegular w) 2 ((area d w s).restrict core) ≤
        ENNReal.ofReal (cost CL * ε) :=
  ⟨transfer d hm hQ w (grad_eq d hm w) (strip_lapse H w) s,
    transfer d hm hQ w (angular_eq H d hm w) (strip_angular H hs w) s⟩

theorem lapse (s : ℝ) :
    eLpNorm (gradLength d.toRegular (d.a w)) 2 ((area d w s).restrict core) ≤
      ENNReal.ofReal (cost CL * ε) :=
  (estimates H hs d hm hQ w s).1

theorem angular (s : ℝ) :
    eLpNorm (dPa d.toRegular w) 2 ((area d w s).restrict core) ≤
      ENNReal.ofReal (cost CL * ε) :=
  (estimates H hs d hm hQ w s).2

theorem lapse_trace :
    ShellPointwise.trace d w (gradLength d.toRegular (d.a w)) core ≤ ENNReal.ofReal (cost CL * ε) :=
  iSup_le (lapse H hs d hm hQ w)

theorem angular_trace :
    ShellPointwise.trace d w (dPa d.toRegular w) core ≤ ENNReal.ofReal (cost CL * ε) :=
  iSup_le (angular H hs d hm hQ w)

end Curvature.Initial.CoreTraces
