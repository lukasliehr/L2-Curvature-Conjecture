import Curvature.Initial.ForcedStrip.Forcing.ProductEstimate.Mixed

/-!
# Recombining NP in the negative horizontal space

For Lemma 49.16 (`st:initial-angular:r-forcing`), first bring the
two strong terms into the same horizontal norm. The coefficients
of the weak terms are -2, 2 and -1. Their common bound therefore
enters the cost five times.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open VectorTrace (covTwo sharp)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup)
open Low (vectorSize kArray)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_continuous full_tensor regular_k)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hs : CL*ε ≤ 1/2) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "U" => F.vectorN g w W
local notation "Dₙ" => F.nScalar g w
local notation "M" => F.M₁ w g d
local notation "A" => F.A₁ w g d
local notation "Y" => F.firstThetaSize w g d
local notation "B" => (M + A + Y)
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal CL
local notation "D" => ENNReal.ofReal (FirstNormal.derivativeCost CL)

namespace ProductEstimate

def allowance (c : ℝ) (b : ℝ≥0∞) := ENNReal.ofReal c * rowCost c + 4 * hCost c + 5 * b

theorem allowance_finite (c : ℝ) {b : ℝ≥0∞} (hb : b < ⊤) : allowance c b < ⊤ := by
  have hr := rowCost_finite c
  have hh := hCost_finite c
  unfold allowance
  finiteness

include H hs in
theorem assemble {b : ℝ≥0∞}
    (hd : Negative F w
      (fun z => form (g z) ((a z)⁻¹ • sharp (g z) (kArray k z) (N z)) (F.dP g w r z))
      (b * δ * B))
    (hk : Negative F w (fun z => ((a z)⁻¹ * form (k z) (N z) (W z)) * Dₙ q z)
      (b * δ * B))
    (ht : Negative F w (fun z => ((a z)⁻¹ * F.H₁ w g d z) * Dₙ q z)
      (b * δ * B)) :
    Negative F w (Dₙ (P F g k w d)) (allowance CL b * δ * B) := by
  have hu := (correction_negative H hs d).sub (h_negative H hs d)
  have he := (hu.add ((hd.neg.add hk).scale 2)).sub ht
  refine (he.congr ?_).enlarge ?_
  · intro z _
    unfold correction
    ring
  · rw [show ‖(2:ℝ)‖ₑ = 2 by rw [← ofReal_norm,Real.norm_of_nonneg (by norm_num),ENNReal.ofReal_ofNat],allowance]
    exact le_of_eq (by ring)

end ProductEstimate
end Curvature.Initial.ForcedStrip.Forcing
