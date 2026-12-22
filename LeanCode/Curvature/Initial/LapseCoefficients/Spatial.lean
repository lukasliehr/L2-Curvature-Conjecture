import Curvature.Initial.LapseCoefficients.Horizontal

/-!
# Spatial derivatives of the inverse metric, drift and area

The open extension agrees on each complete closed slice. These
are ordinary spatial derivatives, without any endpoint convention.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseCoefficients
open Parabolic.Graph (Field Label Ambient Plane Φ X slope speed)
open Continuity (times box gradLength tangentLength thetaExt)
open SpatialBounds (partialLength vLength DqLength thetaSize)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open IncomingMultipliers (State)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open BranchEnergy (spatial)
open NormalLapseEstimate (W)
open LapseBridge (A β ρ)

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "ω" => W c' g' f' dt'
variable {s : ℝ} (hs : s ∈ times b) (y : Plane)

include H hs

theorem inverse_eq (i j : Fin 2) :
    A H i j s = (Coefficient.inverse i j).eval ∘ sample H s := by
  funext z
  rw [A,Parabolic.Graph.metric,LapseBridge.f,GraphExtension.Phi_at hs.1,
    GraphExtension.slope_at hs.1]
  rfl

theorem log_eq :
    (fun z => Real.log (ρ H s z)) = Coefficient.logDensity.eval ∘ sample H s := by
  funext z
  rw [ρ,Continuity.rho,Parabolic.Graph.metric,LapseBridge.f,GraphExtension.Phi_at hs.1,
    GraphExtension.slope_at hs.1]
  rfl

theorem drift_eq (i : Fin 2) : β H i s = (Coefficient.drift i).eval ∘ sample H s := by
  funext z
  rw [β,lapse_eq H hs,Parabolic.Graph.normal,LapseBridge.f,GraphExtension.Phi_at hs.1,
    GraphExtension.slope_at hs.1]
  rfl

theorem vertical_eq : (fun z => speed (LapseBridge.f H) (s,z)) =
    Coefficient.vertical.eval ∘ sample H s := by
  funext z
  rw [speed_eq H hs]
  change dt' (s,z) = Continuity.a g' f' dt' (s,z) * Parabolic.Graph.weight g' f' (s,z)
  have hp : 0 < Parabolic.Graph.weight g' f' (s,z) :=
    Parabolic.Graph.W_pos (H.measures.definite _) _
  rw [Continuity.a,div_mul_cancel₀ _ hp.ne']

theorem spatial_A (l i j : Fin 2) :
    |spatial l (A H i j s) y| ≤ constant * ω (s,y) := by
  rw [inverse_eq H hs]
  exact (sample_chain H hs y _ _).trans (mul_le_mul_of_nonneg_right first_le (W_nonneg H y))

theorem spatial_beta (l i : Fin 2) :
    |spatial l (β H i s) y| ≤ constant * ω (s,y) := by
  rw [drift_eq H hs]
  exact (sample_chain H hs y _ _).trans (mul_le_mul_of_nonneg_right first_le (W_nonneg H y))

theorem spatial_log (l : Fin 2) :
    |spatial l (fun z => Real.log (ρ H s z)) y| ≤ constant * ω (s,y) := by
  rw [log_eq H hs]
  exact (sample_chain H hs y _ _).trans (mul_le_mul_of_nonneg_right first_le (W_nonneg H y))

theorem spatial_speed (i : Fin 2) :
    |spatial i (fun z => speed (LapseBridge.f H) (s,z)) y| ≤ Coefficient.K * 1296 * ω (s,y) := by
  rw [vertical_eq H hs]
  exact sample_chain H hs y _ _

end Curvature.Initial.LapseCoefficients
