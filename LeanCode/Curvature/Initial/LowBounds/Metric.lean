import Curvature.Initial.LowBounds.Normal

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


open SpatialBounds (metricSup Bγ gammaChange gammaConnection planeSup)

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


include H

theorem point_errors (h : σ') {z : Label} (hz : z ∈ box 2) :
    ‖slope f' z‖ + |f' z - z.1| ≤ CG * ε ∧ |dt' z - 1| ≤ CG * ε := by
  have hp := h.geometry.pointwise z hz
  simp only [SpatialBounds.pointError] at hp
  have hl : 0 ≤ |form (g' (Φ f' z)) (N' z) (axis 2) - 1| +
      ∑ i : Fin 2, |form (g' (Φ f' z)) (N' z) (axis i.castSucc)| := by positivity
  have hw := abs_nonneg (Parabolic.Graph.weight g' f' z - 1)
  constructor <;> linarith only [hp,hl,hw,norm_nonneg (slope f' z),abs_nonneg (dt' z - 1),
    abs_nonneg (f' z - z.1)]

include he

theorem metric (h : σ') {s : ℝ} (hs : s ∈ times 2) (y : Plane) :
    ‖F.gamma g w s y - 1‖ ≤ CG * ε := by
  have hγ : metricSup g' f' 2 ≤ ENNReal.ofReal (CG * ε) := (Incoming.split h.geometry.geometric).2
  have hm := (le_iSup₂_of_le (s,y) (show (s,y) ∈ box 2 from ⟨hs,trivial⟩) le_rfl).trans hγ
  rw [HorizontalGraph.gamma_eq H he hs]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h.geometric_positive.le h.size_nonnegative)).mp
  rw [ofReal_norm]
  exact hm

theorem height (h : σ') {z : Label} (hz : z ∈ box 2) :
    ‖slope (F.f w) z‖ + |F.f w z - z.1| ≤ CG * ε := by
  obtain ⟨s,y⟩ := z
  rw [HorizontalGraph.slope_eq he hz.1 y,he hz]
  exact (point_errors H h hz).1

theorem metric_derivative (h : σ') {s : ℝ} (hs : s ∈ times 2) :
    Low.metricDerivativeSize F g w s ≤ ENNReal.ofReal (CG * ε) := by
  have hi (p : ℝ≥0∞) : eLpNorm (Low.metricDerivative F g w s) p volume ≤
      planeSup 2 p (Bγ g' f') := by
    refine le_iSup₂_of_le s hs (eLpNorm_mono_real (fun y => ?_))
    rw [Low.metricDerivative,HorizontalGraph.gamma_eq H he hs,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact le_add_of_nonneg_right (show 0 ≤ gammaConnection g' f' (s,y) from Real.sqrt_nonneg _)
  exact (add_le_add (hi 2) (hi 4)).trans (Incoming.split h.geometry.metric_bounds).2

end Curvature.Initial.LowBounds
