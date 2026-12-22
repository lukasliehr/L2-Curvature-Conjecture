import Curvature.Initial.PrefixTilt.Second

/-!
# Pointwise derivative estimate for the normal through both caps

For `st:PI-regx:forced-strip:tilt`, the ambient three-index
tensor lengths agree with the within-prefix derivatives. This
uses positive length of the interval, also for the earliest
allowed terminal time b = -1.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PrefixTilt.Model
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame invRoot length)
open SpatialBounds (thetaSize)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}
    (h : GraphExtension.Chart g k b c (plus f))
local notation "N" => LocalLevels.normal (Local.ambient g) (time c (plus f))
local notation "a" => LocalLevels.lapse (Local.ambient g) (time c (plus f))

include h

open LocalLevels.Data.NormalDerivatives (lowerNormal secondDerivative length_three
  tensor_length columns cost)
open SpatialBounds (firstN secondN firstLength secondLength)
open Propagation (normalDerivative)

variable (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))

theorem first_within (hw : w ∈ box b) (v : Ambient) :
    DifferentiableWithinAt ℝ (fun z => firstN P.cap g f dt z v) (box P.cap) w := by
  have hm := Continuity.box_mono P.le_cap hw
  have hn := P.smooth_normal h.prepared.metric h.prepared.positive
  have hc : ContDiffWithinAt ℝ ∞
      (Continuity.cartesian P.cap f dt (Parabolic.Graph.normal g f) v) (box P.cap) w :=
    P.smooth_jet hw (hn _ hm) [v]
  have hg := Local.of_radius h.prepared.toData
  have hv := (contDiffOn_univ.mp hg.patch.chart.smooth_christoffel).comp_contDiffOn P.graph_smooth
  have hd : ContDiffOn ℝ ∞ (fun z => Continuity.christ g f z v (Parabolic.Graph.normal g f z))
      (box P.cap) :=
    ((hv.clm_apply contDiffOn_const).clm_apply hn).congr fun z _ =>
      Parabolic.Graph.connection_eq_christoffel hg.patch.metric₂ hg.metric.contDiffOn
        (mem_univ (Φ f z)) _ _
  exact (hc.add (hd w hm)).differentiableWithinAt (by simp)

theorem second_at (hw : w ∈ box b) (v z : Ambient) :
    secondN P.cap g f dt w v z = two c g (plus f) (Φ f w) v z := by
  have hd := ((first_smooth h).contDiffAt
    (h.open_U.mem_nhds (h.maps_original hw))).differentiableAt (by simp)
  have he := Chart.hasFDerivAt_eval hd.hasFDerivAt z
  have hf : EqOn (fun y => firstN P.cap g f dt y z)
      ((fun x => normalDerivative c g (plus f) x z) ∘ Φ f) (box b) :=
    fun _ hy => (first_at h P hy z).symm
  have hh := P.cartesian_eq hw v he.differentiableAt hf (by linarith [h.lower])
    (first_within h P hw z)
  rw [secondN,Continuity.covVector,hh,he.fderiv,← first_at h P hw,← first_at h P hw,
    Propagation.christ_eq h,Propagation.christ_eq h]
  rfl

theorem normal_second_eq (hw : w ∈ box b) :
    (level h).metric.tensorNorm (secondDerivative (level h) (lowerNormal (level h)) (Φ f w)) =
      secondLength P.cap g f dt w := by
  rw [length_three (level h) (ortho h (Φ f w)),← Real.sqrt_sq
    (LocalLevels.Data.NormalDerivatives.nonneg _),LocalLevels.Data.NormalDerivatives.square,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,columns,fr_apply,
    secondLength,parseval h,second_at h P hw]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (fun r : ℝ => r^2) (lowered_derivative h (h.maps_original hw)
    (frame (g (Φ f w)) i) (frame (g (Φ f w)) j) (frame (g (Φ f w)) l))

theorem shape_derivative_eq (hw : w ∈ box b) :
    (level h).metric.tensorNorm (secondDerivative (level h) (level h).theta (Φ f w)) =
      Continuity.thetaLength P.cap g f dt w := by
  rw [length_three (level h) (ortho h (Φ f w)),← Real.sqrt_sq
    (LocalLevels.Data.NormalDerivatives.nonneg _),LocalLevels.Data.NormalDerivatives.square,
    Fintype.sum_prod_type,Propagation.derivative_length h P (by linarith [h.lower])
      le_rfl h.lower hw]
  simp only [Fintype.sum_prod_type,columns,fr_apply,
    Propagation.derivativeSize,Continuity.norm₃]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (fun r : ℝ => r^2) (theta_derivative h (h.maps_original hw)
    (frame (g (Φ f w)) i) (frame (g (Φ f w)) j) (frame (g (Φ f w)) l))

include he in
theorem second_le (m : GraphMeasures.Data b g f dt) (hw : w ∈ box b) :
    secondLength P.cap g f dt w ≤ Continuity.thetaLength P.cap g f dt w +
      27 * cost (3/4) * (Continuity.tangentLength P.cap g f dt w +
        thetaSize P.cap g f dt w ^ 2 + Continuity.gradLength P.cap g f dt w ^ 2) := by
  have hv : 3/4 ≤ a (Φ f w) := by
    rw [lapse_eq h (h.maps_original hw),h.lapse_at he hw]
    exact (m.lapse _ hw).1
  have hh := LocalLevels.Data.NormalDerivatives.second_bound (level h)
    (h.maps_original hw) (by norm_num : (0:ℝ) < 3/4) hv
  obtain ⟨h₁,_,_,h₄⟩ := LocalLevels.Data.NormalDerivatives.lengths
    (level h) (ortho h (Φ f w)) (h.maps_original hw)
  rw [normal_second_eq h P hw,shape_derivative_eq h P hw,h₁,h₄,da_eq h P he hw,
    second_eq h P hw,hess_eq h P he hw] at hh
  exact hh

end Curvature.Initial.PrefixTilt.Model
