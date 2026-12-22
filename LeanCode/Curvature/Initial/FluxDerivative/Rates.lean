import Curvature.Initial.FluxDerivative.Size
import Curvature.Initial.FluxDerivative.Expansion

/-!
# Rates of the scalar multipliers in the differentiated flux

In `st:fd069-2:differentiated`, the derivative of the reciprocal
density is estimated on the whole closed prefix. Only the time
derivative of the lapse factor in the multiplier uses the normal
lapse p.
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
local notation "D₀" => K₀ * W₀
open LapseBridge (slice_smooth smooth_ρ smooth_a smooth_A smooth_β)
include hs

theorem time_le (l j : Fin 2) :
    |time (multiplier H l j) s y| ≤ 4 * (K₀ * (W₀ + |p H s y|)) := by
  have hh := LapseCoefficients.coefficients H hs y
  have hp := zero_lt_one.trans_le LapseCoefficients.constant_one
  rw [multiplier_time H hs y]
  refine (abs_add_le ..).trans ((add_le_add (times_le hh.2.2.2.2.2 (A_le H hs y l j))
    (times_le (a_le H hs y) (hh.1 l j))).trans ?_)
  linarith only [mul_nonneg hp.le (abs_nonneg (p H s y))]

theorem multiplier_space (i l j : Fin 2) : |spatial i (multiplier H l j s) y| ≤ 4 * D₀ := by
  have hh := LapseCoefficients.coefficients H hs y
  have hu := (slice_smooth H (smooth_a H) (before H hs)).differentiable (by simp) y
  have hv := (slice_smooth H (smooth_A H l j) (before H hs)).differentiable (by simp) y
  unfold multiplier
  rw [spatial_mul i hu hv]
  exact (abs_add_le ..).trans ((add_le_add (times_le (a_le H hs y) (hh.2.1 i l j))
    (times_le (A_le H hs y l j) (hh.2.2.2.2.1 i))).trans_eq (by ring))

theorem transport_space (r l i j : Fin 2) : |spatial r (transport H l i j s) y| ≤ 20 * D₀ := by
  have hu := (multiplier_smooth H hs l j).differentiable (by simp) y
  have hv := (slice_smooth H (smooth_β H i) (before H hs)).differentiable (by simp) y
  unfold transport
  rw [spatial_mul r hu hv]
  exact (abs_add_le ..).trans ((add_le_add (times_le (multiplier_le H hs y l j)
    (LapseCoefficients.spatial_beta H hs y r i)) (times_le (beta_le H hs y i)
      (multiplier_space H hs y r l j))).trans_eq (by ring))

theorem inverse_space (i : Fin 2) :
    |spatial i (fun z => (ρ H s z)⁻¹) y| ≤ 16 * D₀ := by
  have hr := (LapseBridge.ρ_pos H s y).ne'
  have hu := (slice_smooth H (smooth_ρ H) (before H hs)).differentiable (by simp) y
  have ht := (hasDerivAt_inv hr).comp_hasFDerivAt y hu.hasFDerivAt
  change |fderiv ℝ ((fun t : ℝ => t⁻¹) ∘ ρ H s) y (axis i)| ≤ _
  rw [ht.fderiv,smul_apply,smul_eq_mul,← inv_pow,abs_mul,abs_neg,abs_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (rho_inv H hs y) 2)
    (LapseCoefficients.spatial_ρ H hs y i) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem divided_space (i l j : Fin 2) : |spatial i (divided H l j s) y| ≤ 152 * D₀ := by
  have hu := (multiplier_smooth H hs l j).differentiable (by simp) y
  have hv := (slice_smooth H (smooth_a H) (before H hs)).differentiable (by simp) y
  have hr := (slice_smooth H (smooth_ρ H) (before H hs)).differentiable (by simp) y
  have hh : DifferentiableAt ℝ (fun z => (ρ H s z)⁻¹) y := hr.inv (LapseBridge.ρ_pos H s y).ne'
  have hp : |spatial i (fun z => multiplier H l j s z * a H s z) y| ≤ 12 * D₀ := by
    rw [spatial_mul i hu hv]
    exact (abs_add_le ..).trans ((add_le_add (times_le (multiplier_le H hs y l j)
      (LapseCoefficients.spatial_a_le H hs y i)) (times_le (a_le H hs y)
        (multiplier_space H hs y i l j))).trans_eq (by ring))
  unfold divided
  rw [spatial_mul i (hu.fun_mul hv) hh]
  exact (abs_add_le ..).trans ((add_le_add
    (times_le (times_le (multiplier_le H hs y l j) (a_le H hs y)) (inverse_space H hs y i))
    (times_le (rho_inv H hs y) hp)).trans_eq (by ring))

end Curvature.Initial.FluxDerivative
