import Curvature.Initial.FluxDerivative.Rates

/-!
# Flux derivative on the closed trial prefix

Step 4 of `st:fd069-2:differentiated`. The identity `flux`
puts the derivative on the entire principal tensor. In its
remainder, all terms containing differentiated defects are kept
separate from products of the geometric factors with R₀.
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

open LapseBridge (g k phase ambient tensor levels N chart k_regular smoothData
  X Xj Z J M ρ a β A mem before leaf X_eq Z_eq smooth_Z time p F dF)
open NormalLapseEstimate (R₀ W defectSize)
open Continuity (derivativeLength tensorLength ricciLength)
open SpatialBounds (thetaSize vLength partialLength)
open BranchEnergy (Scalar spatial)

private theorem error_cost {l w k q r d : ℝ} (hl : 1 ≤ l)
    (hw : 0 ≤ w) (hk : 0 ≤ k) (hq : 0 ≤ q) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    4 * (l*(w+q)) * (2*r) + 4*2 * (100000 * ((w+k)*r+d)) +
      2 * (20 * (l*w) * (2*r) + 152 * (l*w) * (64*r)) ≤
    1000000 * l * ((w+k+q)*r + d) := by
  have hp := zero_lt_one.trans_le hl
  have he := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (w+k)*r+d)
  linarith only [he,mul_nonneg (mul_nonneg hp.le hw) hr,mul_nonneg (mul_nonneg hp.le hk) hr,
    mul_nonneg (mul_nonneg hp.le hq) hr,mul_nonneg hp.le hd]

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

variable {s : ℝ} (hs : s ∈ times b) (y : Plane)
local notation "x₀" => X H s y
local notation "W₀" => W H.prefix.cap (g H) u.solution.f u.solution.dt (s,y)
local notation "R" => R₀ (g H) (k H) u.solution.f (s,y)
local notation "θ" => thetaSize H.prefix.cap (g H) u.solution.f u.solution.dt (s,y)
local notation "v₀" => vLength H.prefix.cap (g H) u.solution.f u.solution.dt (s,y)
local notation "k₀'" => tensorLength (g H) (k H) (Φ u.solution.f (s,y))
local notation "Q₀" => defectSize (g H) (k H) u.solution.f (s,y)

local notation "K₀" => LapseCoefficients.constant
include hs

theorem error_le (l j : Fin 2) :
    |error H l j s y| ≤ 1000000 * K₀ * ((W₀ + k₀' + |p H s y|)*R + Q₀) := by
  have hw := W_nonneg H (s := s) y
  have hr := R_nonneg H (s := s) y
  have hk : 0 ≤ k₀' := Real.sqrt_nonneg _
  have hq : 0 ≤ Q₀ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he (i : Fin 2) :
      |remainder H i l j s y| ≤
        20*(K₀*W₀)*(2*R) + 152*(K₀*W₀)*(64*R) :=
    (abs_sub ..).trans (add_le_add
      (times_le (transport_space H hs y i l i j) (J_le H hs y j))
      (times_le (divided_space H hs y i l j) (densityFlux_le H hs y i j)))
  rw [error]
  exact (abs_add_le ..).trans ((add_le_add ((abs_sub ..).trans
    (add_le_add (times_le (time_le H hs y l j) (J_le H hs y j))
      (times_le (times_le (multiplier_le H hs y l j) (a_le H hs y)) (U_le H hs y j))))
    (sum_le he)).trans (error_cost LapseCoefficients.constant_one hw hk (abs_nonneg _) hr hq))

theorem E_le (l : Fin 2) :
    |E H l s y| ≤ constant * ((W₀ + k₀' + |p H s y|)*R + Q₀) :=
  (sum_le (error_le H hs y l)).trans_eq (by unfold constant; ring)

end Curvature.Initial.FluxDerivative
