import Curvature.Initial.NormalLapseEstimate.Hessian
import Curvature.Initial.LapseRecovery.Pointwise

/-!
# Lapse quantities in the actual graph variables

Lemma 55.3 (`st:fd069-2:differentiated`). Transfer the
geometric terms in the normal lapse bound to the Cartesian
graph, including both endpoint values of the induced fields.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.NormalLapseEstimate
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength ricciLength Na)
open SpatialBounds (vLength DqLength D2aLength thetaSize partialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


open LapseBridge (ambient tensor levels chart phase X N X_eq mem before)
open PrefixTilt.Model (fr ortho)
open LocalLevels (lapse dP)
variable {C CD ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "k'" => rotate Q k₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

local notation "aM" => LocalLevels.lapse (ambient H) (phase H)
local notation "vM" => LocalLevels.dP (ambient H) (phase H) aM
local notation "qM" => LocalLevels.q (ambient H) (phase H)
variable {s : ℝ} (hs : s ∈ times b) (y : Plane)


theorem speed_eq :
    EqOn (Parabolic.Graph.speed (LapseBridge.f H)) dt' (box b) :=
  fun w hw => GraphExtension.extended_speed u H.flat (chart H).prepared
    ⟨hw.1.1,(WithTop.coe_le_coe.mpr hw.1.2).trans_lt H.before⟩ w.2

include hs

theorem lapse_bounds : 1/2 ≤ aM (X H s y) ∧ aM (X H s y) ≤ 3/2 := by
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  rw [X_eq H hs,PrefixTilt.Model.lapse_eq (chart H) ((chart H).maps_original hw),
    (chart H).lapse_at (speed_eq H) hw]
  have he := H.lapse _ hw
  change 3/4 ≤ Continuity.a g' f' dt' (s,y) ∧ Continuity.a g' f' dt' (s,y) ≤ 5/4 at he
  constructor <;> linarith

theorem theta_eq :
    (levels H).metric.tensorNorm (Tensor.ofFormField (levels H).theta (X H s y)) =
      thetaSize c' g' f' dt' (s,y) := by
  have he := (LocalLevels.Data.NormalDerivatives.lengths (levels H)
    (ortho (chart H) (X H s y)) (mem H (before H hs) y)).1
  rw [he,X_eq H hs]
  exact PrefixTilt.Model.second_eq (chart H) H.prefix (show (s,y) ∈ box b from ⟨hs,trivial⟩)

theorem v_eq :
    √(ambient H (X H s y) (vM (X H s y)) (vM (X H s y))) =
      vLength c' g' f' dt' (s,y) := by
  rw [X_eq H hs,LapseRecovery.Model.v_eq (chart H) H.prefix (speed_eq H)
    (show (s,y) ∈ box b from ⟨hs,trivial⟩)]
  rfl

theorem alpha_le :
    √(ambient H (X H s y) ((levels H).alpha (X H s y)) ((levels H).alpha (X H s y))) ≤
      2 * vLength c' g' f' dt' (s,y) :=
  ((levels H).alpha_length_le (mem H (before H hs) y) (lapse_bounds H hs y).1).trans_eq
    (congrArg (2 * ·) (v_eq H hs y))

theorem dq_eq :
    √(ambient H (X H s y) (dP (ambient H) (phase H) qM (X H s y))
      (dP (ambient H) (phase H) qM (X H s y))) = DqLength c' g' f' dt' (s,y) := by
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  rw [X_eq H hs,LocalLevels.dP,LapseRecovery.Model.gradient_q (chart H) H.prefix (speed_eq H) hw,
    PrefixTilt.Model.projection_eq (chart H) ((chart H).maps_original hw),(chart H).projection_at hw]
  rfl

theorem dv_eq :
    (levels H).metric.tensorNorm (Tensor.ofFormField (derivativeV (levels H)) (X H s y)) =
      SpatialBounds.DvLength c' g' f' dt' (s,y) := by
  rw [LocalLevels.Data.NormalDerivatives.tensor_length (levels H) (ortho (chart H) (X H s y)),
    X_eq H hs]
  exact LapseRecovery.Model.dv_eq (chart H) H.prefix (speed_eq H)
    (show (s,y) ∈ box b from ⟨hs,trivial⟩)

theorem gradient_theta_eq :
    (levels H).metric.tensorNorm
      (Tensor.covariantDerivative (finBasis ℝ Ambient) (levels H).metric.toSmoothMetric
        (Tensor.ofFormField (levels H).theta) (X H s y)) = thetaLength c' g' f' dt' (s,y) := by
  rw [X_eq H hs]
  exact PrefixTilt.Model.shape_derivative_eq (chart H) H.prefix
    (show (s,y) ∈ box b from ⟨hs,trivial⟩)

end Curvature.Initial.NormalLapseEstimate
