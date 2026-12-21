import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Divergence
import Curvature.Initial.ForcedStrip.LapseMultipliers

/-!
# From leaf area to the order-zero divergence bound

For `st:initial-angular:r-forcing`, convert Cartesian order-zero
sizes into leaf area norms. The comparison is uniform for all
levels and independent of the particular tangent field.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

open Continuity (times)
open Phase (coordinate)
open Norms (leafH leafLp componentsH components mixedH mixedComponents mixedLp timeMeasure)
open VectorTrace (regular_component)
open Low (vectorSize)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {s ρ : ℝ} {V : Ambient → Ambient} (H : Datum τ CL ε g k F) (hs : s ∈ times 2)
    (hV : Regular (F.S w) V) (ht : ∀ x ∈ F.S w, F.du w x (V x) = 0)

open LapseMultipliers (vector vectorIndex vector_length)

include H hs hV

theorem coordinate_zero (hsmall : CL*ε ≤ 1/2) :
    componentsH F w s 0 (coordinate V) ≤ 36 * leafLp F g w s 2 (vectorSize g V) := by
  let A := vector ∘ V
  have ha (i : Slot 1 0) : Continuous (F.pullScalar w (components A i) s) :=
    (Leaf.smooth_of_regular (regular_component hV (vectorIndex i)) s).pull_continuous hs
  have he : Norms.magnitude g A = vectorSize g V :=
    funext fun x => vector_length (H.ambient.data.positive x) _
  have hu : Norms.lowerCost 1 0 CL ε ≤ 36 := by
    have hc : Fintype.card (Slot 1 0) = 3 :=
      (Fintype.card_congr vectorIndex).trans (Fintype.card_fin _)
    rw [Norms.lowerCost,hc,mul_comm (Norms.factor CL ε)]
    refine (mul_le_mul_right (LapseMultipliers.vector_cost H hsmall) _).trans_eq ?_
    norm_num
  have hr := (Norms.tensor_comparison H.ambient hs (H.low.slope_bound w s hs) ha).2
  rw [he] at hr
  refine le_trans ?_ (hr.trans (mul_le_mul_left hu _))
  exact (vectorIndex.sum_comp (fun j => leafH F w s 0 (coordinate V j))).symm.le

include ht

theorem divergence_L2 (hsmall : CL*ε ≤ 1/2) :
    leafH F w s (-3/2) (F.divP g w V) ≤
      ENNReal.ofReal CL * 36 * leafLp F g w s 2 (vectorSize g V) := by
  rw [mul_assoc]
  exact (divergence_lower H hs hV ht (by norm_num : (0:ℝ) ∈ Icc (-1/2) (3/2))).trans
    (mul_le_mul_right (coordinate_zero H hs hV hsmall) _)

omit hs in
theorem divergence_L2_mixed (hsmall : CL*ε ≤ 1/2) :
    mixedH F w 2 (-3/2) (F.divP g w V) ≤
      ENNReal.ofReal CL * 36 * mixedLp F g w 2 2 (vectorSize g V) := by
  have hd : AEMeasurable (fun s => leafH F w s (-3/2) (F.divP g w V)) timeMeasure :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (Measurable.scalar (divP_smooth H hV).continuousOn _).measurable
  have hv := VectorTrace.Mixed.leaf_measurable H
    (LapseMultipliers.size_continuous H hV.smooth.continuousOn)
    (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)
  exact Norms.time_le 2 _ hd hv (fun _ hs => divergence_L2 H hs hV ht hsmall)

end Curvature.Initial.ForcedStrip.Forcing
