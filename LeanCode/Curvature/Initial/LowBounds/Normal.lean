import Curvature.Initial.LowBounds.Spatial
import Curvature.Initial.LapseCoefficients.Projection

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


open Incoming (split)
open SpatialBounds (normalError)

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

theorem sup_eq {B : Label → ℝ} (hc : ContinuousOn B (box 2)) :
    bulk 2 g' f' ⊤ B = ⨆ z ∈ box 2, ‖B z‖ₑ := by
  have hh := hc.comp H.measures.continuous_inverse (fun _ hx => Parabolic.Graph.labels_mem hx)
  refine (FirstOrder.norm_map H.measures hh ⊤).trans ?_
  refine Eq.trans ?_ (GraphTail.chart_sup H.measures.span hc H.measures.rho_continuous
    (fun z hz => (by norm_num : (0:ℝ) < 1/2).trans_le (H.measures.rho_bounds z hz).1)
    H.measures.a_continuous (fun z hz => StripParabolic.lapse_pos H.measures hz))
  exact eLpNorm_congr_ae (((ae_restrict_mem (GraphMeasures.measurable_box 2)).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le).mono fun _ hz => congrArg B (H.prefix.inverse hz))

theorem error_bound (h : σ') {z : Label} (hz : z ∈ box 2) :
    normalError g' f' z ≤ CG * ε := by
  have hc : ContinuousOn (normalError g' f') (box 2) :=
    LapseRecovery.norm_continuous (LapseBridge.chart H) H.prefix
      (((H.prefix.smooth_normal H.measures.metric H.measures.definite).continuousOn.mono
        (Continuity.box_mono H.prefix.le_cap)).sub continuousOn_const)
  have hn := h.geometry.geometric
  unfold SpatialBounds.geometricSum at hn
  have hb : bulk 2 g' f' ⊤ (normalError g' f') ≤ ENNReal.ofReal (CG * ε) :=
    (split (split hn).1).2
  rw [sup_eq H hc] at hb
  have hv := (le_iSup₂_of_le z hz le_rfl).trans hb
  rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ normalError g' f' z from
    Real.sqrt_nonneg _)] at hv
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h.geometric_positive.le h.size_nonnegative)).mp hv

include he

theorem normal_pointwise (h : σ') {z : Label} (hz : z ∈ box 2) :
    ‖F.N g w (F.X w z) - w.val‖ ≤ 2 * (CG * ε) := by
  rw [normal_eq H he hz,← F.last w,← map_sub,Local.norm_map (F.orthogonal w)]
  exact (LapseCoefficients.euclidean (H.measures.bounds (Φ f' z)) _).trans
    (mul_le_mul_of_nonneg_left (error_bound H h hz) (by norm_num))

theorem normal (h : σ') : Low.normalSize F g w ≤ ENNReal.ofReal (5 * CG * ε) := by
  have hs : stripSup F w (fun x => ‖F.N g w x - w.val‖) ≤ 2 * ENNReal.ofReal (CG * ε) := by
    refine iSup₂_le ?_
    rintro _ ⟨z,hz,rfl⟩
    change ‖‖F.N g w (F.X w z) - w.val‖‖ₑ ≤ _
    rw [← ofReal_norm,norm_norm]
    exact (ENNReal.ofReal_le_ofReal (normal_pointwise H he h hz)).trans_eq (by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat])
  rw [Low.normalSize,strip_eq H he (fun z hz => first_length H he hz),
    strip_eq H he (fun z hz => first_length H he hz),
    strip_eq H he (fun z hz => second_length H he hz)]
  have hn := h.geometry.geometric
  unfold SpatialBounds.geometricSum at hn
  have hn' := (split (split (split hn).1).1).1
  refine le_trans (add_le_add (add_le_add (add_le_add hs (split (split hn').1).1)
    (split hn').2) (split (split hn').1).2) ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5)]
  norm_num
  exact le_of_eq (by ring)

end Curvature.Initial.LowBounds
