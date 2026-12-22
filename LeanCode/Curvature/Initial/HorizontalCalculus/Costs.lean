import Curvature.Initial.HorizontalCalculus.Pairing
import Curvature.Initial.HorizontalCalculus.Plan
import Curvature.Initial.HorizontalCalculus.Time
import Curvature.Initial.HorizontalTensor.Coefficient

/-!
# One bound for the prescribed tensor types

Take the maxima before the graph is given. All three tensor
types in a contraction are from the fixed finite list. An extra
parameter is reserved for the derivative estimates.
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

namespace Costs

abbrev Rank := ℕ × ℕ

def all (T : Types) (f : Rank → ℝ) :=
  T.members.sup' ⟨_,T.scalar⟩ f

theorem member {T : Types} {i : Rank} (hi : i ∈ T.members) (f : Rank → ℝ) :
    f i ≤ all T f := Finset.le_sup' f hi

def rankCost (C : ℝ) (i : Rank) :=
  max (Component.cost i.1 i.2) (max (pairCost C i.1 i.2) (HorizontalTensor.cost C i.1 i.2))

def weightCost (C : ℝ) (i j k : Rank) :=
  planCost C (HorizontalTensor.cost C i.1 i.2) i.1 i.2 j.1 j.2 k.1 k.2

def bound (T : Types) (C d D : ℝ) :=
  max (max 1 (max D (max (Time.cost C d) (4 * PlanarMultipliers.embed))))
    (max (all T (rankCost C))
      (all T (fun i => all T fun j => all T (weightCost C i j))))

variable {T : Types} {C d D CL : ℝ} (h : bound T C d D ≤ CL)

include h

theorem lower : 1 ≤ CL ∧ D ≤ CL ∧ Time.cost C d ≤ CL ∧ 4 * PlanarMultipliers.embed ≤ CL := by
  simpa only [max_le_iff] using (max_le_iff.mp h).1

theorem rank {r t : ℕ} (ht : (r,t) ∈ T.members) :
    Component.cost r t ≤ CL ∧ pairCost C r t ≤ CL ∧ HorizontalTensor.cost C r t ≤ CL := by
  have he := (member ht (rankCost C)).trans (max_le_iff.mp (max_le_iff.mp h).2).1
  simpa only [rankCost,max_le_iff] using he

theorem plan {r t u v a b : ℕ} (hi : (r,t) ∈ T.members) (hj : (u,v) ∈ T.members)
    (hk : (a,b) ∈ T.members) :
    planCost C (HorizontalTensor.cost C r t) r t u v a b ≤ CL :=
  (member hk (weightCost C (r,t) (u,v))).trans
    ((member hj (fun j => all T (weightCost C (r,t) j))).trans
      ((member hi (fun i => all T fun j => all T (weightCost C i j))).trans
        (max_le_iff.mp (max_le_iff.mp h).2).2))

end Costs

end Curvature.Initial.HorizontalCalculus
