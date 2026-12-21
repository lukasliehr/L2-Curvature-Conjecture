import Curvature.Regional.Balance.Phase.Basic
import Curvature.Regional.ChartMeasures.Leaf
import Curvature.Registration.Family.Measures.Transfer

/-!
# Full-face measure in a relative comparison chart

Lemma 120.15 (`st:a20-low-transfer-masks:balance`). Extend the inverse
chart by a point strictly above the cut so that its preimage of the
compact region is exactly the image of that region. Then apply the
fixed-level area transfer, allowing either sign of the reference slab.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Regional.Balance.Chart
open Registration
open Bel (ChartPoint ChartSpace Region)
open Angular (Sphere)

variable {terminal : Bool} {R : UnitSlab terminal} {B : Region}
    (A : Chart R B) (P : UnitPhase R) (θ : Sphere)

open scoped Classical in
def phaseLink : UnitPhase.Face.Link R B where
  Y := A.Y
  read := A.e.target.piecewise A.e.invFun (fun _ => (B.final + 1,0))
  K := B.omega
  compact := B.compact
  sub := B.omega_subset
  smooth := A.smooth
  metric := A.metric
  clock := A.clock
  lapse := fun z hz => (A.lapse z hz).symm
  measurable := A.inverse.continuousOn.measurable_piecewise continuousOn_const
    A.target_open.measurableSet
  left z hz := by
    rw [piecewise_eq_of_mem _ _ _ (A.mem_target hz)]
    exact A.e.left_inv' (A.mem_source hz)
  right p hp := by
    by_cases h : p ∈ A.e.target
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact A.e.right_inv' h
    · rw [piecewise_eq_of_notMem _ _ _ h] at hp
      have hh : B.final + 1 ≤ B.final := hp.2.2.1
      linarith
  leaf := A.leafChart
  leaf_source := fun _ => Subset.rfl
  leaf_smooth := A.leafChart_smooth
  leaf_inverse := A.leafChart_inverse
  leaf_apply := fun r _ hx => A.leafChart_apply r hx

theorem phase_map (v : ℝ) :
    (((A.phase P θ).measure v).restrict (B.omega ∩ (A.phase P θ).level v)).map A.Y =
      ((P.μL θ v).restrict (Subtype.val ⁻¹' A.D)).map Subtype.val :=
  UnitPhase.Face.transfer P θ v A.phaseLink (Q := A.phase P θ) (fun _ _ => rfl)

end Curvature.Regional.Balance.Chart
