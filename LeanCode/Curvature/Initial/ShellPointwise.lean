import Curvature.Initial.ShellPointwise.Point
import Curvature.Initial.ShellPointwise.Trace
import Curvature.Initial.CoreTraces

/-!
# Global angular and leaf estimates on selected graphs

Lemma 66.7 (`st:fd089-2:selected-graphs`). Combine the two
restrictions using the same metric and graph at every level.
The logarithmic gradient estimate follows at the lower lapse
threshold obtained from the pointwise estimates.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellPointwise
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (frame)
open SelectedCartesian (da dN core core_open mem_outer)
open Bounds (GraphData Regular)
open RicciCoordinates (Mat form)
open Sobolev (axis classicalGradient)
open ShellOuter (Control)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {C η : ℝ} {g k : Field} {u : Seed} {r : Regular g u}
    {w : Sphere} {x : Ambient}

open ForcedStrip (Datum Types Phase)
open CoreAgreement (Match)
variable {τ : Types} {CL : ℝ} {F : Phase} {g₀ k₀ : Field}
    (H : Datum τ CL η g₀ k₀ F) (hs : η ≤ ForcedStrip.Second.threshold CL)
    (d : GraphData g u) (hm : Match g₀ F d.toRegular)
    (hQ : ∀ w, (d.coords w).Q = F.Q w) (h : Control d.toRegular k C η)
    (w : Sphere)

def traceCost (CL C : ℝ) := CoreTraces.cost CL + 12 * C

theorem traceCost_one (hCL : 1 ≤ CL) (hC : 1 ≤ C) : 1 ≤ traceCost CL C :=
  (CoreTraces.cost_one hCL).trans (le_add_of_nonneg_right (by positivity))

include H hs hm hQ h

theorem gradient :
    d.M w 2 (gradLength d.toRegular (d.a w)) ≤ ENNReal.ofReal (traceCost CL C * η) := by
  refine (combine d w (CoreTraces.lapse_trace H hs d hm hQ w)
    (exterior_gradient d h w)).trans ?_
  have hi := mul_nonneg (zero_le_one.trans (CoreTraces.cost_one H.ambient.constant))
    H.ambient.positive.le
  rw [traceCost,add_mul,mul_assoc 12,ENNReal.ofReal_add hi
    (mul_nonneg (by norm_num) h.nonneg),mul_assoc 6]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by norm_num) h.nonneg))

theorem angular :
    d.M w 2 (dPa d.toRegular w) ≤ ENNReal.ofReal (traceCost CL C * η) := by
  refine (combine d w (CoreTraces.angular_trace H hs d hm hQ w)
    (exterior_angular d h w)).trans_eq ?_
  have hi := mul_nonneg (zero_le_one.trans (CoreTraces.cost_one H.ambient.constant))
    H.ambient.positive.le
  rw [traceCost,add_mul,mul_assoc 12,ENNReal.ofReal_add hi (mul_nonneg (by norm_num) h.nonneg)]

theorem logarithm (ha : ∀ x, 1/2 ≤ d.a w x) :
    d.M w 2 (gradLength d.toRegular (d.phase w).logA) ≤
      ENNReal.ofReal (2 * traceCost CL C * η) := by
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact (log_le d w ha).trans (mul_le_mul_right (gradient H hs d hm hQ h w) _)

theorem log_bound (hsmall : cost CL C * η ≤ 1/2) :
    d.M w 2 (gradLength d.toRegular (d.phase w).logA) ≤
      ENNReal.ofReal (2 * traceCost CL C * η) :=
  logarithm H hs d hm hQ h w fun x => (lapse_bounds H hs hm h hsmall w x).1

end Curvature.Initial.ShellPointwise
