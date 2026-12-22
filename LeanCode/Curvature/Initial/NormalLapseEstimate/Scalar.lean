import Curvature.Initial.NormalLapseEstimate.Higher
import Curvature.Initial.NormalLapseEstimate.Constraint
import Curvature.Initial.NormalLapseEstimate.Support
import Curvature.Initial.FluxDerivative.Size

/-!
# Pointwise majorants for F and G

The density, lapse and geometric terms are products. The drift
carries an extra d² ε from the inverse-metric estimate. Keep the
two defect contributions separate until after plane testing.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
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


def scalarFactor := 64 * LapseCoefficients.constant + 1400

theorem scalarFactor_nonneg : 0 ≤ scalarFactor :=
  add_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans LapseCoefficients.constant_one))
    (by norm_num)

private theorem calculation {l w b h q r u v t : ℝ} (hl : 1 ≤ l)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hh : 0 ≤ h) (hq : q ≤ h) (hr : r ≤ h) :
    2 * (l*w * (2*(2*(2*q)))) + 2 * (b * (2*q)) +
      2 * ((2*(l*w)+l*w) * (2*(2*(2*r)))) + 2 * (700*u*h + (t + v)) ≤
      ((64*l+1400)*(w+u))*h + (4*b*q + 2*(t+v)) := by
  have hn := zero_le_one.trans hl
  have hg := mul_nonneg hn hw
  linarith only [mul_le_mul_of_nonneg_left hq hg,mul_le_mul_of_nonneg_left hr hg,
    mul_nonneg hw hh,mul_nonneg (mul_nonneg hn hu) hh]

open LapseBridge (a A β J G F FD ρ p dF h₁)
open BranchEnergy (spatial)
open FluxDerivative (a_le A_le J_le beta_small W_nonneg R_nonneg times_le sum_le)
open LapseCoefficients (spatial_log spatial_p spatial_a_le)
open FirstOrder (product)
open LapseBridge (chart)
open SpatialBounds (DvLength)
variable {C CD ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "k'" => rotate Q k₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

local notation "θ" => thetaSize c' g' f' dt'
local notation "V" => vLength c' g' f' dt'
local notation "κ" => tensorLength g' k' ∘ Φ f'
local notation "δ" => gradLength c' g' f' dt'
local notation "∂V" => DvLength c' g' f' dt'
local notation "∂q" => DqLength c' g' f' dt'
local notation "∂θ" => thetaLength c' g' f' dt'
local notation "R" => R₀ g' k' f'
local notation "ω" => W c' g' f' dt'
local notation "η" => d^2 * ε
local notation "P" => sizeCost C
local notation "Lc" => LapseCoefficients.constant
local notation "Bc" => IncomingCoefficients.constant C
local notation "lo" => low c' g' k' f' dt'
local notation "hi" => high c' g' k' f' dt'


variable {s : ℝ} (hs : s ∈ times b) (y : Plane)
include hs

theorem F_le (i : Fin 2) : |F H i s y| ≤ 16 * R (s,y) := by
  rw [F]
  exact (times_le (a_le H hs y) (sum_le fun j =>
    times_le (A_le H hs y i j) (J_le H hs y j))).trans_eq (by ring)

omit hs in
theorem G_le (hD : Defect b ε g' k' f' CD) (hsmall : d^2 * ε ≤ 1) :
    ∀ s ∈ times b, ∀ y : Plane,
    |G H s y| ≤ (scalarFactor * (ω (s,y) + lo (s,y))) * hi (s,y) +
      (4 * (Bc * η) * ∂q (s,y) +
        2 * (CD * ε * cutoff (s,y) + 2 * CD * ε * V (s,y))) := by
  intro s hs y
  have hfd := (FD_le H hs y hD).trans (add_le_add (defect_le H hD hs y) le_rfl)
  have he (i : Fin 2) := (abs_sub ..).trans
    (add_le_add (times_le (a_le H hs y) (spatial_log H hs y i)) (spatial_a_le H hs y i))
  have hg : ∂q (s,y) ≤ hi (s,y) := by
    have hu : 0 ≤ 2 * ∂V (s,y) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have ht : 0 ≤ ∂θ (s,y) := Real.sqrt_nonneg _
    have hr := R_nonneg H (s := s) y
    unfold high
    exact (((le_add_of_nonneg_left hu).trans (le_add_of_nonneg_right ht)).trans
      (le_add_of_nonneg_right hr)).trans (le_add_of_nonneg_right (by positivity))
  have hr : R (s,y) ≤ hi (s,y) := by
    have hu := add_nonneg (add_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (show 0 ≤ ∂V (s,y) from Real.sqrt_nonneg _))
      (show 0 ≤ ∂q (s,y) from Real.sqrt_nonneg _)) (show 0 ≤ ∂θ (s,y) from Real.sqrt_nonneg _)
    unfold high
    exact (le_add_of_nonneg_left hu).trans (le_add_of_nonneg_right (by positivity))
  have hl : 0 ≤ lo (s,y) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [G]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_sub ..).trans (add_le_add (sum_le fun i => times_le (spatial_log H hs y i)
      (sum_le fun j => times_le (A_le H hs y i j) (spatial_p H hs y j)))
      (sum_le fun i => times_le (beta_small H hs y i hsmall) (spatial_p H hs y i))))
    (sum_le fun i => times_le (he i) (sum_le fun j =>
      times_le (A_le H hs y i j) (J_le H hs y j))))) (times_le (a_le H hs y)
        ((abs_add_le ..).trans (add_le_add (remainder H hs y) hfd)))).trans ?_)
  exact calculation LapseCoefficients.constant_one (W_nonneg H (s := s) y) hl
    ((Real.sqrt_nonneg _).trans hg) hg hr

end Curvature.Initial.NormalLapseEstimate
