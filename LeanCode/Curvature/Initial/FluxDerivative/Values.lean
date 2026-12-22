import Curvature.Initial.LapseBridge.Action
import Curvature.Initial.FluxDerivative.Components
import Curvature.Initial.LapseCoefficients
import Curvature.Initial.IncomingCoefficients
import Curvature.Initial.PrefixTilt.Frame

/-!
# Uniform coefficients in the flux

For `st:fd069-2:differentiated` use the inverse matrix on the
actual slice and the original lapse bound. The drift is small on
the trial interval and has a numerical bound without smallness.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FluxDerivative
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed)
open RicciCoordinates (Mat form field)
open Continuity (times box frame length)
open Local (rotate)
open Sobolev (axis)
local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open LapseBridge (g k phase ambient tensor levels N T chart k_regular smoothData
  X Xj Z J M ρ a β A mem before leaf X_eq Z_eq smooth_Z)
open NormalLapseEstimate (R₀ W defectSize)
open PrefixTilt.Model (fr ortho fr_apply)
open SpatialBounds (thetaSize vLength partialLength)
open Continuity (derivativeLength tensorLength ricciLength)

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

variable {s : ℝ} (hs : s ∈ times b) (y : Plane)
include hs

theorem A_le (i j : Fin 2) : |A H i j s y| ≤ 2 := by
  rw [A,Parabolic.Graph.metric,LapseBridge.f,GraphExtension.Phi_at hs.1,
    GraphExtension.slope_at hs.1]
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  have hp := Parabolic.Graph.gamma_positive (H.measures.definite (Φ u.solution.f (s,y)))
    (slope u.solution.f (s,y))
  exact (ConnectionTrace.matrix_entry _ i j).trans (ConnectionTrace.inv_bound hp
    (fun v => (H.measures.metric_bounds _ hw v).1))

theorem a_le : |a H s y| ≤ 2 := by
  rw [abs_of_pos (LapseBridge.a_pos H (before H hs) y),LapseCoefficients.lapse_eq H hs]
  exact (H.lapse (s,y) ⟨hs,trivial⟩).2.trans (by norm_num)

theorem beta_eq (i : Fin 2) :
    β H i s y = IncomingCoefficients.B (g H) u.solution.f u.solution.dt (s,y) i := by
  rw [β,LapseCoefficients.lapse_eq H hs,Parabolic.Graph.normal,LapseBridge.f,
    GraphExtension.Phi_at hs.1,GraphExtension.slope_at hs.1]
  rfl

theorem beta_small (i : Fin 2) (hsmall : d^2 * ε ≤ 1) :
    |β H i s y| ≤ IncomingCoefficients.constant C * (d^2 * ε) := by
  rw [beta_eq H hs]
  exact (PiLp.norm_apply_le _ _).trans ((IncomingCoefficients.estimates H hsmall).B_le
    (s,y) ⟨hs,trivial⟩)

theorem beta_le (i : Fin 2) : |β H i s y| ≤ 4 := by
  rw [β,abs_mul,← LapseBridge.normal_eq H (before H hs) y]
  have hn := PrefixTilt.norm_le H.measures (X H s y) (N H (X H s y))
  rw [normal_length H hs y,mul_one] at hn
  exact (mul_le_mul (a_le H hs y) ((PiLp.norm_apply_le _ _).trans hn)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

end Curvature.Initial.FluxDerivative
