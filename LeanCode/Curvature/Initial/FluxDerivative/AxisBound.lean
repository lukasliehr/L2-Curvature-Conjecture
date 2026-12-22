import Curvature.Initial.FluxDerivative.Axis
import Curvature.Initial.NormalLapseEstimate.Pullback
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm

/-!
# A uniform bound on the derivative of the graph-coordinate test

For `st:fd069-2:differentiated`, controlling each unit column
uses the tilt and inverse lapse bounds. No time derivative of the
angular coefficient or of a distribution is required here.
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

open LapseBridge (g k phase ambient tensor levels N T chart k_regular smoothData
  X Xj Z J M ρ a β A mem before leaf X_eq Z_eq smooth_Z)
open NormalLapseEstimate (R₀ W defectSize)
open PrefixTilt.Model (fr ortho fr_apply)
open SpatialBounds (thetaSize vLength partialLength)
open Continuity (derivativeLength tensorLength ricciLength)

open ForcedStrip.VectorTrace.Elliptic (form_le)
open Parabolic.Graph (vertical weight W_pos)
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

theorem theta_le : θ ≤ W₀ :=
  (le_add_of_nonneg_left (show 0 ≤ partialLength (g H) (Φ u.solution.f (s,y)) from
    Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

theorem v_le : v₀ ≤ W₀ :=
  le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem W_nonneg : 0 ≤ W₀ := (Real.sqrt_nonneg _).trans (theta_le H (s := s) y)

theorem R_nonneg : 0 ≤ R := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem component_le {t r b₁ b₂ l : ℝ} (hr : 0 < r) (hr' : r ≤ 2)
    (h₁ : |b₁| ≤ 6*l) (h₂ : |b₂| ≤ 3888*l) (he : b₁ + (t * r⁻¹ + b₂) = 0) :
    |t| ≤ 7788*l := by
  have ha : t = -(b₁ + b₂) * r := by
    have hu : t*r⁻¹ = -(b₁+b₂) := by linarith
    rw [← hu,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]
  rw [ha,abs_mul,abs_neg,abs_of_pos hr]
  have hb := (abs_add_le ..).trans (add_le_add h₁ h₂)
  exact (mul_le_mul hb hr' hr.le ((abs_nonneg _).trans hb)).trans_eq (by ring)

include hs

theorem Z_length (j : Fin 2) : length (g H x₀) (Z H j x₀) ≤ 2 := by
  rw [Z_eq H j (before H hs)]
  exact axis_length H hs y j

theorem christ_le (j : Fin 2) {v : Ambient} (hv : length (g H x₀) v = 1) :
    ‖Chart.christoffel (field (g H)) x₀ v (Z H j x₀)‖ ≤ 1944 * W₀ := by
  have hv' : ‖v‖ ≤ 2 := by
    simpa only [hv,mul_one] using PrefixTilt.norm_le H.measures x₀ v
  have hz : ‖coordinate H j x₀‖ ≤ 4 :=
    (PrefixTilt.norm_le H.measures x₀ _).trans ((mul_le_mul_of_nonneg_left (Z_length H hs y j)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num))
  have hg : partialLength (g H) x₀ ≤ W₀ := by
    rw [X_eq H hs]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hw := W_nonneg H (s := s) y
  refine (PrefixTilt.christ_le H.measures x₀ v (Z H j x₀)).trans ?_
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hg
    (by norm_num : (0:ℝ) ≤ 243)) hv' (norm_nonneg _) (by positivity)) hz
      (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem normal_column {v : Ambient} (hv : length (g H x₀) v = 1) :
    length (g H x₀) ((levels H).metric.vectorDerivative (N H) x₀ v) ≤ 3 * W₀ := by
  have hv' : ambient H x₀ v v = 1 := by
    change form (g H x₀) v v = 1
    rw [← PrefixTilt.Model.length_sq (chart H),hv,one_pow]
  have hh := (levels H).derivative_unit_le (mem H (before H hs) y) v hv'
  rw [NormalLapseEstimate.theta_eq H hs y] at hh
  refine hh.trans ?_
  linarith only [NormalLapseEstimate.alpha_le H hs y,theta_le H (s := s) y,v_le H (s := s) y]

theorem Z_column (j : Fin 2) {v : Ambient} (hv : length (g H x₀) v = 1) :
    length (g H x₀) ((levels H).metric.vectorDerivative (Z H j) x₀ v) ≤ 19464 * W₀ := by
  let L := Chart.christoffel (field (g H)) x₀ v (Z H j x₀)
  let Y := (levels H).metric.vectorDerivative (N H) x₀ v
  have hp := (smoothData H).positive x₀
  have hw := W_nonneg H (s := s) y
  have h₁ : |ambient H x₀ Y (Z H j x₀)| ≤ 6 * W₀ :=
    (form_le hp Y (Z H j x₀)).trans ((mul_le_mul (normal_column H hs y hv)
      (Z_length H hs y j) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))
  have h₂ : |ambient H x₀ (N H x₀) L| ≤ 3888 * W₀ := by
    refine (form_le hp (N H x₀) L).trans ?_
    rw [normal_length H hs y,one_mul]
    exact (PrefixTilt.length_le H.measures x₀ L).trans
      (by unfold L; linarith only [christ_le H hs y j hv])
  have ht := component_le (W_pos (H.measures.definite _) _) (H.measures.W_bound (s,y)
    ⟨hs,trivial⟩) h₁ h₂ (component_identity H hs y j v)
  have hx := mem H (before H hs) y
  rw [coordinate_derivative H j hx,vertical_derivative H j hx]
  refine (PrefixTilt.length_le H.measures x₀ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [norm_smul,Sobolev.norm_axis,mul_one,Real.norm_eq_abs]
  linarith only [ht,christ_le H hs y j hv]

end Curvature.Initial.FluxDerivative
