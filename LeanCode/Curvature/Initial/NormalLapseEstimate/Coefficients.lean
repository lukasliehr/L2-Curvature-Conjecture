import Curvature.Initial.NormalLapseEstimate.Fields
import Curvature.Initial.LapseCoefficients.Time
import Curvature.Initial.IncomingAll

/-!
# Smallness of the planar resolvent coefficients

Use the half derivatives of the inverse metric perturbation
and the classical time derivative of its open extension.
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


open BranchEnergy (realLength realGradientSize coefficientSize squareSum spatial embed)
open LapseBridge (K A dK)

def coeffCost (C : ℝ) :=
  6 * IncomingAll.constant C + 6 * LapseCoefficients.constant * sizeCost C

theorem coeffCost_pos (C : ℝ) : 0 < coeffCost C := by
  have ha := IncomingAll.constant_one C
  have hs := sizeCost_nonneg C
  have hc := LapseCoefficients.constant_one
  unfold coeffCost
  positivity

private theorem length_le {A : ℝ} {M : BranchEnergy.Matrix} {s : ℝ} {y : Plane}
    (h : ∀ i j, |M i j s y| ≤ A) : ‖realLength M s y‖ ≤ 2 * A := by
  rw [realLength,squareSum,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have ha := (abs_nonneg _).trans (h 0 0)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine le_trans (b := ∑ _ : Fin 2 × Fin 2, A^2) (Finset.sum_le_sum fun ij _ => ?_) ?_
  · exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h ij.1 ij.2) 2)
  simp
  ring_nf
  exact le_rfl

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

local notation "I₀" => IncomingAll.constant C
local notation "Lc" => LapseCoefficients.constant
variable (hsmall : d^2 * ε ≤ 1) {s : ℝ} (hs : s ∈ times b)

include hs hsmall

theorem K_bound (i j : Fin 2) :
    IncomingMultipliers.Bound (K H i j s) (I₀ * η) (I₀ * η) := by
  have he : K H i j s = fun y => ((Parabolic.Graph.metric g' f' (s,y))⁻¹ - 1) i j := by
    funext y
    rw [K,A,Parabolic.Graph.metric,LapseBridge.f,GraphExtension.Phi_at hs.1,
      GraphExtension.slope_at hs.1]
    rfl
  rw [he]
  exact (IncomingAll.estimates H hsmall).multipliers.A s hs i j

theorem K_sup : eLpNorm (realLength (K H) s) ⊤ volume ≤ ENNReal.ofReal (2 * (I₀ * η)) := by
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (.of_forall fun y =>
    length_le fun i j => (K_bound H hsmall hs i j).sup y)

theorem K_gradient : realGradientSize (K H) s ≤ ENNReal.ofReal (4 * (I₀ * η)) := by
  have hb (i j l : Fin 2) : size (1/2) (embed (spatial l (K H i j s))) ≤
      ENNReal.ofReal (I₀ * η) := by
    have hu := K_bound H hsmall hs i j
    rw [← BranchEnergy.part_embed l hu.smooth]
    exact (Finset.single_le_sum (f := fun t => size (1/2)
      (Horizontal.FourierDerivative.part t (embed (K H i j s))))
      (fun _ _ => zero_le) (Finset.mem_univ l)).trans hu.parts
  apply (ENNReal.pow_right_strictMono (by decide : (2:ℕ) ≠ 0)).le_iff_le.mp
  dsimp only [realGradientSize]
  rw [show (1/2:ℝ) = (↑(2:ℕ))⁻¹ by norm_num,
    ENNReal.rpow_inv_natCast_pow (by decide : (2:ℕ) ≠ 0),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,mul_pow]
  rw [show (1/2:ℝ) = (↑(2:ℕ))⁻¹ by norm_num] at hb
  refine le_trans (b := ∑ _ : Fin 2 × Fin 2 × Fin 2, (ENNReal.ofReal (I₀ * η))^2)
    (Finset.sum_le_sum fun ijk _ => pow_le_pow_left₀ zero_le (hb ijk.1 ijk.2.1 ijk.2.2) 2) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (by norm_num) _

theorem K_time :
    eLpNorm (realLength (dK H) s) 4 volume ≤ ENNReal.ofReal ((2*Lc) * (3 * P * η)) := by
  have he : ∀ y, ‖realLength (dK H) s y‖ ≤ (2*Lc) * ‖ω (s,y)‖ := by
    intro y
    refine (length_le (LapseCoefficients.dK H hs y)).trans ?_
    rw [mul_assoc,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _)
      (zero_le_one.trans LapseCoefficients.constant_one)) (by norm_num)
  rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (zero_le_one.trans LapseCoefficients.constant_one))]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) 4).trans
    (mul_le_mul_right (W_m4 H hsmall s hs).bound _)

omit hs in
theorem coefficients :
    coefficientSize b (K H) (dK H) ≤ ENNReal.ofReal (coeffCost C * η) := by
  refine iSup_le fun t => iSup_le fun ht => ?_
  refine (add_le_add (add_le_add (K_sup H hsmall ht) (K_gradient H hsmall ht))
    (K_time H hsmall ht)).trans_eq ?_
  have hI := IncomingAll.constant_one C
  have hL := LapseCoefficients.constant_one
  have hP := sizeCost_nonneg C
  have hu := eta_nonneg H
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold coeffCost
  congr 1
  ring

end Curvature.Initial.NormalLapseEstimate
