import Curvature.Initial.NormalLapseEstimate.ScalarBounds
import Curvature.Initial.FluxDerivative

/-!
# The time derivative of the planar flux in H⁻¹

Retain the actual fourth-norm supremum until absorption. The
divergence tensor uses R₀ in L², never a derivative of R₀.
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


private theorem flux_budget {p c f v d e a Y : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hf : 0 ≤ f) (hv : 0 ≤ v) (hd : 0 ≤ d) (he : e ≤ 1) (ha : 0 ≤ a) (hY : 0 ≤ Y) :
    2 * ((2*c + f*(c*(3*p*e + p*e + Y)))*(p*a) + c*(d*a*v)) ≤
      2 * ((2*c + f*(c*(4*p+1)))*p + c*(d*v)) * a * (1+Y) := by
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ f*c*p*p*a by positivity)
  linarith only [ht,show 0 ≤ f*c*p*a by positivity,show 0 ≤ f*c*p*p*a*Y by positivity,
    show 0 ≤ c*p*a*Y by positivity,show 0 ≤ c*d*v*a*Y by positivity]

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

open LapseBridge (q)
open FluxDerivative (T T_le T_smooth E_le)

local notation "Fc" => FluxDerivative.constant

def Z := (energy b (p H) (q H)).toReal
def fourthSup := ⨆ s ∈ times b, eLpNorm (p H s) 4 volume
def Y₄ := (fourthSup H).toReal

theorem energy_finite : energy b (p H) (q H) < ⊤ := by
  obtain ⟨v,hv⟩ := LapseBridge.regular_p H
  exact (hv.energy_le (LapseBridge.data_p H).lower (LapseBridge.time_jet H (smooth_p H))
    ).trans_lt ENNReal.ofReal_lt_top

theorem energy_real : ENNReal.ofReal (Z H) = energy b (p H) (q H) :=
  ENNReal.ofReal_toReal (energy_finite H).ne

theorem fourthSup_bound :
    fourthSup H ≤ ENNReal.ofReal (NormalLapseRecovery.constant C * Z H) := by
  rw [ENNReal.ofReal_mul (zero_le_one.trans (NormalLapseRecovery.one C)),energy_real]
  exact iSup_le fun t => iSup_le fun ht => NormalLapseRecovery.four H t ht

theorem fourthSup_finite : fourthSup H < ⊤ :=
  (fourthSup_bound H).trans_lt ENNReal.ofReal_lt_top

theorem Y₄_bound : Y₄ H ≤ NormalLapseRecovery.constant C * Z H :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg (zero_le_one.trans (NormalLapseRecovery.one C))
    ENNReal.toReal_nonneg) (fourthSup_bound H)

theorem p_four : Four b (fun w => |p H w.1 w.2|) (Y₄ H) := by
  intro s hs
  refine ⟨(smooth_slices H (smooth_p H) s hs).continuous.abs.aestronglyMeasurable,
    ENNReal.toReal_nonneg,?_⟩
  rw [Y₄,ENNReal.ofReal_toReal (fourthSup_finite H).ne]
  change eLpNorm (fun y => |p H s y|) 4 volume ≤ _
  simp only [← Real.norm_eq_abs,eLpNorm_norm]
  exact le_iSup₂_of_le s hs le_rfl

include hCD hD hsmall

theorem differentiated :
    mixedVector b (-1) (dF H) ≤ ENNReal.ofReal (fluxCost C CD * ε * (1 + Y₄ H)) := by
  have hP := sizeCost_nonneg C
  have hc := zero_le_one.trans FluxDerivative.constant_one
  have hf := PlanarMultipliers.four_pos.le
  have hv := volumeCost_nonneg
  have hd := zero_le_one.trans hCD
  have ha := H.positive.le
  have hu := eta_nonneg H
  have hY : 0 ≤ Y₄ H := ENNReal.toReal_nonneg
  have hm : Four b (fun w => Fc * (ω w + κ w + |p H w.1 w.2|))
      (Fc * (3 * P * η + P * η + Y₄ H)) := fun s hs =>
    ((((W_m4 H hsmall s hs).add (k_m4 H hsmall s hs)).add (p_four H s hs)).scale hc)
  have he := ((cutoff_bound b).scale (mul_nonneg hd ha)).scale hc
  have ht (l : Fin 2) := mixed_divergence (f := dF H l) hm (ambient_two H) he
    (by positivity) hc (fun s hs => (smooth_slices H (smooth_dF H l) s hs).continuous)
    (fun i => T H i l) (fun s hs i => T_smooth H hs i l)
    (fun s hs i y => T_le H hs y i l) (by
      intro s hs y
      rw [FluxDerivative.flux H hs y l,add_sub_cancel_left]
      exact (E_le H hs y l).trans ((mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (defect_le (CD := CD) H hD hs y)) hc).trans_eq (by simp only [Function.comp_apply,LapseBridge.g,LapseBridge.k]; ring)))
  exact (mixed_pair (by positivity) ht).trans (ENNReal.ofReal_le_ofReal
    (flux_budget hP hc hf hv hd hsmall ha hY))

end Curvature.Initial.NormalLapseEstimate
