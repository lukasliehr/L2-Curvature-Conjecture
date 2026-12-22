import Curvature.Initial.Incoming.Tensors
import Curvature.Initial.LowBounds.Measures
import Curvature.Initial.ForcedStrip.Norms.Representative
import Curvature.Initial.ForcedStrip.FirstNormal.Half.Plans
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Metric

/-!
# Components and length of the original second fundamental form

Identify the rotated graph components of k in the ordered Cartesian slots,
and compare the scalar magnitudes on the entire closed graph.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripSecond
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open RicciCoordinates (Mat field)
open Local (rotate)
open Continuity (times box region frame tensorLength)
open ForcedStrip
open ForcedStrip.Norms (leafLp stripLp componentsH components magnitude timeSup count)
open ForcedStrip.Low (kArray secondSize)
open Sobolev (axis)
open StripParabolic.Transport (position)
open FirstOrder (tensorCost)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))

local notation "Q" => F.Q w
local notation "g'" => rotate (F.Q w) g
local notation "k'" => rotate (F.Q w) k
local notation "f'" => u.solution.f
local notation "E" => ENNReal.ofReal (tensorCost 1 0 2 C * C * ε)

open Continuity.GeometricRotation (tensor tensor_length)
open FirstNormal.Half (twoSlots)

theorem rotated_entry (P : Mat 3) (k : Field) (x : Ambient) (I : ForcedStrip.Slot 0 2) :
    Norms.change Pᵀ Pᵀ (kArray k (euclideanOperator P x)) I =
      field (rotate P k) x (axis (I.2 0)) (axis (I.2 1)) := by
  rw [Norms.change_apply,← twoSlots.sum_comp,Fintype.sum_prod_type,tensor,
    field,RicciCoordinates.form_apply]
  have ha (i j : Fin 3) : euclideanOperator P (axis j) i = P i j := by
    simp [euclideanOperator_apply,axis]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Norms.matrix_apply,twoSlots,Fin.prod_univ_two,Low.kArray_apply,ha,mul_comm]

include H he

theorem magnitude_eq (z : Label) (hz : z ∈ box 2) :
    magnitude g (kArray k) (F.X w z) = (tensorLength g' k' ∘ Φ f') z := by
  rw [Function.comp_apply,tensor_length (F.orthogonal w) H.prepared.positive,
    ← position he hz,tensorLength,Continuity.norm₂]
  rw [← FirstNormal.covTwo_k k (F.X w z),← FirstNormal.covTwo_frame (H.prepared.positive _),
    Real.sqrt_sq (Norms.length_nonneg ..)]
  rfl

theorem bulk :
    stripLp F g w 4 (magnitude g (kArray k)) ≤ E := by
  rw [LowBounds.strip_eq H he (magnitude_eq H he)]
  exact (Incoming.k_estimate H.toNormalizedPrefix).four

theorem leaf {s : ℝ} (hs : s ∈ times 2) :
    leafLp F g w s 4 (magnitude g (kArray k)) ≤ E :=
  (le_iSup₂_of_le s hs le_rfl).trans
    ((LowBounds.trace_eq H he (magnitude_eq H he) 4).trans_le
      (Incoming.k_estimate H.toNormalizedPrefix).M₄)

theorem half_component {s : ℝ} (hs : s ∈ times 2) (I : ForcedStrip.Slot 0 2) :
    Norms.leafH F w s (1/2) (components
      (fun x => Norms.change Qᵀ Qᵀ (kArray k x)) I) ≤ E := by
  change Norms.size (1/2) (fun y =>
    (Norms.change Qᵀ Qᵀ (kArray k (F.X w (s,y))) I : ℂ)) ≤ E
  have he' (y : Plane) := position he (show (s,y) ∈ box 2 from ⟨hs,trivial⟩)
  simp_rw [he',rotated_entry]
  exact (Incoming.k_estimate H.toNormalizedPrefix).half s hs (0,I)

end Curvature.Initial.StripSecond
