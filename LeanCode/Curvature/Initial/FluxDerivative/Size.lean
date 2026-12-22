import Curvature.Initial.FluxDerivative.Fields
import Curvature.Initial.FluxDerivative.Remainder

/-!
# Size of the divergence tensor

For `st:fd069-2:differentiated` the two-slot tensor in the
principal part uses only the undifferentiated source.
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

def constant : ℝ := 2000000 * LapseCoefficients.constant

theorem constant_one : 1 ≤ constant := by
  unfold constant
  linarith only [LapseCoefficients.constant_one]

theorem times_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y :=
  (abs_mul x y).trans_le (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx))

theorem sum_le {v : Fin 2 → ℝ} {a : ℝ} (hv : ∀ i, |v i| ≤ a) : |∑ i, v i| ≤ 2 * a := by
  rw [Fin.sum_univ_two]
  exact (abs_add_le ..).trans ((add_le_add (hv 0) (hv 1)).trans_eq (two_mul a).symm)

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

include hs

theorem rho_inv : |(ρ H s y)⁻¹| ≤ 2 := by
  have hh := (LapseCoefficients.density_bound H hs y).1
  rw [abs_of_pos (inv_pos.mpr ((by norm_num : (0:ℝ) < 1/2).trans_le hh))]
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hh).trans_eq (by norm_num)

theorem multiplier_le (l j : Fin 2) : |multiplier H l j s y| ≤ 4 :=
  (times_le (a_le H hs y) (A_le H hs y l j)).trans_eq (by norm_num)

theorem divided_le (l j : Fin 2) : |divided H l j s y| ≤ 16 :=
  (times_le (times_le (multiplier_le H hs y l j) (a_le H hs y))
    (rho_inv H hs y)).trans_eq (by norm_num)

theorem transport_le (l i j : Fin 2) : |transport H l i j s y| ≤ 16 :=
  (times_le (multiplier_le H hs y l j) (beta_le H hs y i)).trans_eq (by norm_num)

theorem densityFlux_le (i j : Fin 2) : |densityFlux H i j s y| ≤ 64 * R := by
  have hh := (LapseCoefficients.density_bound H hs y).2
  rw [← abs_of_pos (LapseBridge.ρ_pos H s y)] at hh
  exact (times_le hh (sum_le fun r => times_le (A_le H hs y i r)
    (M_le H hs y r j))).trans_eq (by ring)

theorem principal_le (i l j : Fin 2) : |principal H i l j s y| ≤ 1056 * R :=
  (abs_sub ..).trans ((add_le_add (times_le (divided_le H hs y l j)
    (densityFlux_le H hs y i j)) (times_le (transport_le H hs y l i j)
      (J_le H hs y j))).trans_eq (by ring))

theorem T_le (i l : Fin 2) : |T H i l s y| ≤ constant * R := by
  refine (sum_le (principal_le H hs y i l)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold constant; linarith only [LapseCoefficients.constant_one])
    (R_nonneg H (s := s) y)

end Curvature.Initial.FluxDerivative
