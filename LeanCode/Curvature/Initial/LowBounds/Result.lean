import Curvature.Initial.LowBounds.Trace
import Curvature.Initial.LowConnection

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LowBounds
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  gradA cartesian scalarGrad Na projection covVector length frame)
open SpatialBounds (partialLength vLength vSharp DqLength NvLength thetaSize firstLength secondLength)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open ForcedStrip (Phase Low)
open ForcedStrip.Norms (stripLp stripSup leafLp timeSup mixedLp mixedH magnitude)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


/-- The spatial part of (L1) and the full (L2)–(L4) bounds, together
with the pointwise graph estimate, the all-slice trace of the second
form and the Cartesian bound on the horizontal drift coefficients. -/
structure Result (A ε : ℝ) (g : Field) (F : Phase) (w : Sphere) : Prop where
  lapse : Low.spatialLapse F g w ≤ ENNReal.ofReal (A * ε)
  theta : Low.thetaSize F g w ≤ ENNReal.ofReal (A * ε)
  normal : Low.normalSize F g w ≤ ENNReal.ofReal (A * ε)
  height : ∀ z ∈ box 2, ‖slope (F.f w) z‖ + |F.f w z - z.1| ≤ A * ε
  drift : Low.driftSize F g w ≤ ENNReal.ofReal (A * ε)
  connection : Low.connectionSize F g w ≤ ENNReal.ofReal (A * ε)
  metric : ∀ s ∈ times 2, ∀ y, ‖F.gamma g w s y - 1‖ ≤ A * ε
  metric_derivative : ∀ s ∈ times 2,
    Low.metricDerivativeSize F g w s ≤ ENNReal.ofReal (A * ε)
  theta_trace : timeSup (fun s => leafLp F g w s 2 (magnitude g (F.thetaArray g w))) ≤
    ENNReal.ofReal (A * ε)
  pointwise : ∀ z ∈ box 2, ‖slope (F.f w) z‖ + |F.f w z - z.1| +
    ‖F.gamma g w z.1 z.2 - 1‖ ≤ A * ε
  horizontal : horizontalSize F g w ≤ ENNReal.ofReal (A * ε)

def constant (C CL CG : ℝ) :=
  max 1 (max (7 * CL) (max (5 * CG) (max (LowConnection.constant C) (driftCost C CL CG))))

theorem constant_one (C CL CG : ℝ) : 1 ≤ constant C CL CG := le_max_left ..

variable {C ε d CL CG : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))
local notation "Q" => F.Q w
local notation "R" => euclideanOperator (F.Q w)
local notation "g'" => rotate (F.Q w) g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "N'" => Parabolic.Graph.normal g' f'
local notation "a'" => Continuity.a g' f' dt'
local notation "π'" => projection g' f'
local notation "σ'" => SpatialBounds.Bounds 2 c' (F.Q w) g f' dt' ε d CL CG


include H he

theorem result (h : σ') : Result (constant C CL CG) ε g F w := by
  let A := constant C CL CG
  have ha : 7 * CL ≤ A := (le_max_left ..).trans (le_max_right ..)
  have hb : 5 * CG ≤ A := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hc : max (LowConnection.constant C) (driftCost C CL CG) ≤ A :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hd := (le_max_right ..).trans hc
  have he₀ := h.size_nonnegative
  have hg : CG ≤ A := by linarith only [hb,h.geometric_positive]
  have hl : CL ≤ A := by linarith only [ha,h.local_positive]
  have hm {c : ℝ} (hh : c ≤ A) : ENNReal.ofReal (c * ε) ≤ ENNReal.ofReal (A * ε) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh he₀)
  refine ⟨(spatial H he h).trans (hm ha),
    (theta H he h).trans (hm (by linarith only [ha,h.local_positive])),
    (normal H he h).trans (hm hb),
    fun _ hz => (height H he h hz).trans (mul_le_mul_of_nonneg_right hg he₀),
    (drift H he h).trans (hm hd),
    (LowConnection.connection H he).trans (hm ((le_max_left ..).trans hc)),
    fun _ hs y => (metric H he h hs y).trans (mul_le_mul_of_nonneg_right hg he₀),
    fun _ hs => (metric_derivative H he h hs).trans (hm hg),
    (theta_trace H he h).trans (hm hl),fun z hz => ?_,(horizontal H he h).trans (hm hd)⟩
  refine (add_le_add (height H he h hz) (metric H he h hz.1 z.2)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by change CG + CG ≤ A; linarith only [hb,h.geometric_positive]) he₀

end Curvature.Initial.LowBounds
