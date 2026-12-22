import Curvature.Initial.NormalLapseEstimate.Constants
import Curvature.Initial.NormalLapseEstimate.Mixed
import Curvature.Initial.LapseBridge

/-!
# Mixed norms of the undifferentiated source

The ambient term costs ε. All products at the larger trial
scale cost (d² ε)², including the drift against the lapse jet.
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
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] Defect


private theorem budget {p h f e a l z d v m : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hf : 0 ≤ f) (_he : 0 ≤ e) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hz : 0 ≤ z) (hd : 0 ≤ d) (hv : 0 ≤ v) (hm : e ≤ 1)
    (hs : a + e^2 = m) :
    ENNReal.ofReal (32*p*a) + ENNReal.ofReal (f*(z*(6*p*e))*(h*e) +
      (4*(l*e)*(p*e) + 2*(d*a*v + 2*d*a*(p*e)))) ≤
    ENNReal.ofReal ((32*p + (f*(z*(6*p))*h + (4*l*p + 2*(d*v + 2*d*p)))) * m) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  subst m
  have ht := mul_le_mul_of_nonneg_left hm (show 0 ≤ d*a*p by positivity)
  linarith only [ht,show 0 ≤ p*e^2 by positivity,show 0 ≤ f*z*p*h*a by positivity,
    show 0 ≤ l*p*a by positivity,show 0 ≤ d*v*e^2 by positivity,
    show 0 ≤ d*p*e^2 by positivity]

open BranchEnergy (mixed mixedVector energy)
open LapseBridge (smooth_slices smooth_F smooth_p smooth_dF)
local notation "Sf" => Sharp.PlaneSobolev.C (1/2)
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

variable (hCD : 1 ≤ CD) (hD : Defect b ε (rotate Q g₀) (rotate Q k₀) u.solution.f CD) (hsmall : d^2 * ε ≤ 1)

theorem cutoff_bound (b : ℝ) : Two b cutoff volumeCost :=
  ⟨cutoff_measurable.aestronglyMeasurable,volumeCost_nonneg,cutoff_two b⟩

theorem L_eq (d ε : ℝ) : ε + (d^2 * ε)^2 = L d ε := by
  unfold L
  ring

theorem F_bound : mixedVector b 0 (F H) ≤ ENNReal.ofReal (32 * P * ε) := by
  have hh := (ambient_two H).scale (by norm_num : (0:ℝ) ≤ 16)
  refine (mixed_pair hh.nonneg (fun i => mixed_l2 hh
    (fun s hs => (smooth_slices H (smooth_F H i) s hs).continuous)
    (fun s hs y => F_le H hs y i))).trans_eq ?_
  congr 1
  ring

include hsmall

theorem scalar_four :
    Four b (fun w => scalarFactor * (ω w + lo w)) (scalarFactor * (6 * P * η)) := by
  intro s hs
  have he := (W_m4 H hsmall s hs).add (low_m4 H hsmall s hs)
  have he' := he.enlarge (show 3 * P * η + 3 * P * η ≤ 6 * P * η by ring_nf; exact le_rfl)
  exact he'.scale scalarFactor_nonneg

include hCD

theorem scalar_two :
    Two b (fun w => 4 * (Bc * η) * ∂q w + 2 * (CD*ε*cutoff w + 2*CD*ε*V w))
      (4 * (Bc * η) * (P * η) + 2 * (CD*ε*volumeCost + 2*CD*ε*(P*η))) := by
  have hc := zero_le_one.trans hCD
  have hb := zero_le_one.trans (IncomingCoefficients.constant_one C)
  have he := H.positive.le
  have h₁ := (Dq_two H hsmall).scale
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg hb (eta_nonneg H)))
  have h₂ := (cutoff_bound b).scale (mul_nonneg hc he)
  have h₃ := (v_two H hsmall).scale (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc) he)
  exact h₁.add ((h₂.add h₃).scale (by norm_num : (0:ℝ) ≤ 2))

omit hCD hsmall in
private theorem data_continuous {v : BranchEnergy.Scalar}
    (hv : MeasurableScale.Data b (Function.uncurry v)) (s : ℝ) (hs : s ∈ times b) :
    Continuous (v s) := (hv.slice_smooth [] hs).continuous

omit hCD hsmall in
private theorem scalar_assemble
    (f : BranchEnergy.Scalar) (w lowField highField dq v : Label → ℝ)
    (a z e cd eps : ℝ) (M L B : ℝ) (hc : 0 ≤ M)
    (h₁ : Four b (fun x => a * (w x + lowField x)) M)
    (h₂ : Two b highField L)
    (h₃ : Two b (fun x => 4 * (z * e) * dq x + 2 * (cd*eps*cutoff x + 2*cd*eps*v x)) B)
    (h₄ : MeasurableScale.Data b (Function.uncurry f))
    (h₅ : ∀ s ∈ times b, ∀ y, |f s y| ≤ (a * (w (s,y) + lowField (s,y))) * highField (s,y) +
      (4 * (z * e) * dq (s,y) + 2 * (cd * eps * cutoff (s,y) + 2 * cd * eps * v (s,y)))) :
    mixed b (-1/2) f ≤ ENNReal.ofReal (Sf * M * L + B) :=
  mixed_scalar h₁ h₂ h₃ hc (data_continuous h₄) h₅

include hD

theorem G_bound :
    mixed b (-1/2) (G H) ≤ ENNReal.ofReal
      (Sf * (scalarFactor * (6 * P * η)) * (highCost C * η) +
        (4 * (Bc * η) * (P * η) + 2 * (CD*ε*volumeCost + 2*CD*ε*(P*η)))) := by
  exact scalar_assemble (b := b) (G H) ω lo hi ∂q V scalarFactor Bc (d^2 * ε) CD ε
    (scalarFactor * (6 * P * η)) (highCost C * η)
    (4 * (Bc * η) * (P * η) + 2 * (CD*ε*volumeCost + 2*CD*ε*(P*η)))
    (mul_nonneg scalarFactor_nonneg (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (sizeCost_nonneg C)) (eta_nonneg H)))
    (scalar_four H hsmall) (high_two H hsmall) (scalar_two H hCD hsmall)
    (LapseBridge.data_G H) (G_le H hD hsmall)

theorem scalar :
    mixedVector b 0 (F H) + mixed b (-1/2) (G H) ≤ ENNReal.ofReal (scalarCost C CD * L d ε) := by
  refine (add_le_add (F_bound H) (G_bound H hCD hD hsmall)).trans ?_
  exact budget (sizeCost_nonneg C) (highCost_nonneg C) PlanarMultipliers.four_pos.le
    (eta_nonneg H) H.positive.le (zero_le_one.trans (IncomingCoefficients.constant_one C))
    scalarFactor_nonneg (zero_le_one.trans hCD) volumeCost_nonneg hsmall (L_eq d ε)

end Curvature.Initial.NormalLapseEstimate
