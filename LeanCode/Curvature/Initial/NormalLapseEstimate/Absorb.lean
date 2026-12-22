import Curvature.Initial.NormalLapseEstimate.FluxBounds

/-!
# Resolvent on the trial prefix and absorption

The estimate for the differentiated flux includes the actual
supremum in time. Its finiteness follows from the path before
the uniform estimate is proved.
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


private theorem algebra {z e y a g f l s : ℝ} (hz : 0 ≤ z)
    (he : 0 ≤ e) (ha : 0 ≤ a) (hg : 0 ≤ g) (hf : 0 ≤ f)
    (hs : 0 ≤ s) (hl : e ≤ l) (hy : y ≤ s*z)
    (hn : z ≤ a * (g*l + f*e*(1 + y)))
    (ht : e * (2 * (a*(1+g+f)) * s) ≤ 1) :
    z ≤ 2 * (a*(1+g+f)) * l := by
  have hd := mul_le_mul_of_nonneg_right ht hz
  have hw := mul_le_mul_of_nonneg_left hy (show 0 ≤ a*f*e by positivity)
  have hu := mul_le_mul_of_nonneg_left hl (show 0 ≤ a*f by positivity)
  have hv := mul_nonneg ha (he.trans hl)
  linarith only [hn,hd,hw,hu,hv,show 0 ≤ a*e*s*z by positivity,
    show 0 ≤ a*g*e*s*z by positivity]

variable {C CD ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "k'" => rotate Q k₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

local notation "η" => d^2 * ε
local notation "A₀" => BranchEnergy.constant
local notation "G₀" => scalarCost C CD
local notation "F₀" => fluxCost C CD
local notation "S₀" => NormalLapseRecovery.constant C

open LapseBridge (p q F dF G K dK)
open BranchEnergy (energy source coefficientSize)
variable (hCD : 1 ≤ CD) (hD : Defect b ε (rotate Q g₀) (rotate Q k₀) u.solution.f CD) (hs : d^2 * ε ≤ threshold C CD)

omit H in
theorem L_ge (d ε : ℝ) : ε ≤ L d ε := by
  rw [← L_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

include hs

theorem small : coefficientSize b (K H) (dK H) ≤ ENNReal.ofReal BranchEnergy.threshold := by
  have he := (le_min_iff.mp (le_min_iff.mp hs).2).1
  have hb := (le_div_iff₀ (coeffCost_pos C)).mp he
  rw [mul_comm] at hb
  exact (coefficients H (hs.trans (threshold_le C CD))).trans (ENNReal.ofReal_le_ofReal hb)

include hCD hD

theorem source_bound :
    source b (F H) (dF H) (G H) ≤
      ENNReal.ofReal (G₀ * L d ε + F₀ * ε * (1 + Y₄ H)) := by
  have hsmall := hs.trans (threshold_le C CD)
  have h₁ := mul_nonneg (scalarCost_nonneg C hCD) (H.positive.le.trans (L_ge d ε))
  have h₂ := mul_nonneg (mul_nonneg (fluxCost_nonneg C hCD) H.positive.le)
    (add_nonneg zero_le_one (show 0 ≤ Y₄ H from ENNReal.toReal_nonneg))
  rw [source,add_right_comm,ENNReal.ofReal_add h₁ h₂]
  exact add_le_add (scalar H hCD hD hsmall) (differentiated H hCD hD hsmall)

theorem absorbed : Z H ≤ 2 * iteration C CD * L d ε := by
  have ha := zero_le_one.trans BranchEnergy.constant_one
  have hg := scalarCost_nonneg C hCD
  have hf := fluxCost_nonneg C hCD
  have he := H.positive.le
  have hv := zero_le_one.trans (NormalLapseRecovery.one C)
  have hl := L_ge d ε
  have hh := (LapseBridge.estimate H (small H hs)).trans
    (mul_le_mul_right (source_bound H hCD hD hs) _)
  rw [← ENNReal.ofReal_mul ha] at hh
  have hY := show 0 ≤ Y₄ H from ENNReal.toReal_nonneg
  have hn := ENNReal.toReal_le_of_le_ofReal (mul_nonneg ha (add_nonneg
    (mul_nonneg hg (he.trans hl)) (mul_nonneg (mul_nonneg hf he)
      (add_nonneg zero_le_one hY)))) hh
  have ht := (eps_eta H).trans (hs.trans ((min_le_right ..).trans (min_le_right ..)))
  rw [← one_div,le_div_iff₀ (zero_lt_one.trans_le (constant_one C hCD))] at ht
  exact algebra ENNReal.toReal_nonneg he ha hg hf hv hl (Y₄_bound H) hn ht

end Curvature.Initial.NormalLapseEstimate
