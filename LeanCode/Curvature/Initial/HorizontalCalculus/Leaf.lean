import Curvature.Initial.HorizontalCalculus.Costs
import Curvature.Initial.HorizontalCalculus.Area
import Curvature.Initial.HorizontalCalculus.Approximation
import Curvature.Initial.HorizontalCalculus.Musical
import Curvature.Initial.HorizontalCalculus.Result
import Curvature.Initial.HorizontalDerivatives
import Curvature.Initial.HorizontalTensor
import Curvature.Initial.HorizontalGraph

/-!
# Assembly of the leaf estimates

The common constant controls every item in (P3). In the
first-order estimates keep the two branches separate. General
inputs use the closed graph, and smooth fields with finite
right-hand side use the direct estimates.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.Leaf (MeasurableRow ComplexField pull hSize hRow Columns Completed
  FirstOrderGraph lpRow columnNorm)

def budget (T : Types) (C d : ℝ) :=
  Costs.bound T C d (HorizontalDerivatives.cost C)

def constant (T : Types) (C₀ d : ℝ) := budget T (HorizontalGraph.constant C₀) d

theorem constant_one (T : Types) (C₀ d : ℝ) : 1 ≤ constant T C₀ d :=
  (Costs.lower (show Costs.bound T (HorizontalGraph.constant C₀) d
    (HorizontalDerivatives.cost (HorizontalGraph.constant C₀)) ≤ constant T C₀ d from le_rfl)).1

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s)
variable {T : Types} {CL : ℝ} (hCL : budget T C d ≤ CL)

include h hCL in
theorem onLeaf
    (hex : ∀ {r t} (u : ComplexField r t), MeasurableRow F w s u → hRow F w s 1 u < ⊤ →
      ∃ z, Completed F g w s u z)
    (hfirst : ∀ {r t} {u : ComplexField r t} {z : Columns r t}, Completed F g w s u z →
      lpRow F g w s 2 u < ⊤ → columnNorm F g w s z < ⊤ →
      hRow F w s 1 u ≤ ENNReal.ofReal (HorizontalTensor.cost C r t) *
        (lpRow F g w s 2 u + columnNorm F g w s z))
    (hderiv : ∀ {r t} {u : ComplexField r t} {z : Columns r t}, Completed F g w s u z →
      hRow F w s 1 u < ⊤ →
      columnNorm F g w s z ≤ ENNReal.ofReal (HorizontalTensor.cost C r t) * hRow F w s 1 u) :
    OnLeaf T CL g F w s := by
  unfold budget at hCL
  obtain ⟨_,hd,_,hs⟩ := Costs.lower hCL
  obtain ⟨hgrad,hdiv,hclass,hhess⟩ := HorizontalDerivatives.result h hd
  refine ⟨?_,fun φ _ hf => scalar_sup h hs φ hf,fun _ => hex,?_,?_,?_,?_,hgrad,hdiv,hclass,hhess⟩
  · intro r t ht u hu
    exact Component.result h u hu (Costs.rank hCL ht).1
  · intro r t ht u z hz hu hd
    refine le_trans ?_
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Costs.rank hCL ht).2.2) _)
    rcases hz with ⟨hv,rfl⟩|hz
    · exact HorizontalTensor.first h hv hu hd
    exact hfirst hz hu hd
  · intro r t ht u z hz hu
    refine le_trans ?_
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Costs.rank hCL ht).2.2) _)
    rcases hz with ⟨hv,rfl⟩|hz
    · exact HorizontalTensor.derivative h hv hu
    exact hderiv hz hu
  · intro r t ht
    exact paired h (Costs.rank hCL ht).2.1
  · intro r t u v a b hi hj hk D ρ hρ m hm hf
    exact plan_map h hm hf (zero_le_one.trans (HorizontalTensor.cost_one ..))
      (HorizontalTensor.coefficient h hm hf) hρ D (Costs.plan hCL hi hj hk)

end Curvature.Initial.HorizontalCalculus
