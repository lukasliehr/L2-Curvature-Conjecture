import Curvature.Initial.ForcedStrip.Forcing.JointEstimate.Mixed

/-!
# Summing the contributions to NJ

Lemma 49.16 (`st:initial-angular:r-forcing`). Add the estimates at
order minus three halves. The common constant for the two weak
pairings is kept explicit for the final application.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame length dV times ricciLength)
open Low (vectorSize kArray)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp magnitude leafH mixedH stripLp
  stripSup componentsH components mixedComponents)
open Phase (coordinate)
open FirstNormal.Bulk (Estimate W_continuous)
open VectorTrace.Elliptic (normal_length form_le linear_le)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {s : ℝ} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

namespace JointEstimate

def allowance (CL : ℝ) (b : ℝ≥0∞) :=
  productCost CL + 600 * ENNReal.ofReal CL ^ 2 + 2 * qFluxCost CL + 8 * b

theorem allowance_finite (CL : ℝ) {b : ℝ≥0∞} (hb : b < ⊤) :
    allowance CL b < ⊤ := by
  unfold allowance productCost qFluxCost
  finiteness

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "q" => F.q g w
local notation "Q" => F.nScalar g w (F.q g w)
local notation "p" => F.dP g w (F.a g w)
local notation "K" => F.kNN g k w
local notation "Y" => bracket F g w d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "A" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "M" => F.M₁ w g d
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "D" => ENNReal.ofReal (FirstNormal.derivativeCost CL)

include H hsmall

theorem qFlux_negative : Negative F w (F.divP g w (qFlux F g w d)) (qFluxCost CL * δ * B) :=
  ⟨(divP_smooth H (regular_qFlux H d)).continuousOn,qFlux_bound H hsmall d⟩

omit hsmall in
private theorem strong_cost :
    4 * (24 * C * A * M) + C * 36 * (2 * (3 * A * M)) +
      2 * (C * 36 * (2 * (2 * A * M))) ≤ 600 * C^2 * δ * B := by
  have hm : M ≤ B := le_self_add.trans le_self_add
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_right hm _)

theorem assemble {b : ℝ≥0∞}
    (ht : Negative F w (fun z => (a z)⁻¹ * F.H₁ w g d z * Q z) (b * δ * B))
    (hh : Negative F w (fun z => (a z)⁻¹^2 * h F g w d z * Q z) (b * δ * B)) :
    Negative F w (F.nScalar g w (J F g k w d)) (allowance CL b * δ * B) := by
  have hv := (defects_negative H hsmall d).add (kFlux_negative H hsmall d)
  have he := hv.sub ((eta_negative H hsmall d).scale 2)
  have hs := he.enlarge (b := 600 * C^2 * δ * B) (by
    rw [show ‖(2:ℝ)‖ₑ = 2 by rw [← ofReal_norm]; norm_num]
    exact strong_cost H d)
  have hp := ((remainder_negative H hsmall d).add hs).sub ((qFlux_negative H hsmall d).scale 2)
  have h₀ := (hp.add (ht.scale 2)).sub (hh.scale 6)
  refine (h₀.congr ?_).enlarge ?_
  · intro x hx
    rw [expansion H d hx]
    ring
  · rw [show ‖(2:ℝ)‖ₑ = 2 by rw [← ofReal_norm]; norm_num,show ‖(6:ℝ)‖ₑ = 6 by rw [← ofReal_norm]; norm_num,allowance]
    exact le_of_eq (by ring)

end JointEstimate
end Curvature.Initial.ForcedStrip.Forcing
