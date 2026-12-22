import Curvature.Initial.FluxDerivative.Correction
import Curvature.Initial.ForcedStrip.Forcing.JointEstimate.Defects

/-!
# The nondifferentiated error for the normal flux

For `st:fd069-2:differentiated` retain the first derivatives
of the two constraints separately. Neither of them is estimated
by the undifferentiated geometric source.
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

open ForcedStrip.Forcing.JointEstimate (covJ_le)
open ForcedStrip.VectorTrace.Elliptic (linear_le)

private theorem residual_cost {l m t w z κ b₁ b₂ : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 2)
    (ht : t ≤ w) (hz : z ≤ 2*w) (hw : 0 ≤ w) (hk : 0 ≤ κ) (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂)
    (hm : m ≤ 324 * ((t + z + κ)*b₁ + κ*b₂) * l) :
    m ≤ 1944 * ((w+κ)*(b₁+b₂)) := by
  refine hm.trans ?_
  have hi := mul_le_mul_of_nonneg_right (show t+z+κ ≤ 3*(w+κ) by linarith) h₁
  have hj := mul_le_mul_of_nonneg_right (show κ ≤ 3*(w+κ) by linarith) h₂
  have hs := mul_le_mul_of_nonneg_left (add_le_add hi hj) (by norm_num : (0:ℝ) ≤ 324)
  exact (mul_le_mul hs hl' hl (by positivity)).trans_eq (by ring)

include hs

theorem residual_le (j : Fin 2) :
    |(levels H).residual (tensor H) x₀ (Xj H j s y)| ≤ 1944 * ((W₀+k₀') * R) := by
  have hx := mem H (before H hs) y
  have hh := (levels H).residual_bound (k := tensor H) (k_regular H) hx
  have he := (levels H).metric.oneForm_le ((Tensor.oneFormEquiv _).symm
    ((levels H).residual (tensor H) x₀)) (Xj H j s y)
  rw [LinearEquiv.apply_symm_apply] at he
  rw [NormalLapseEstimate.theta_eq H hs y] at hh
  have h₁ := NormalLapseEstimate.tensor_eq (chart H) hx
  have h₂ := NormalLapseEstimate.derivative_eq (chart H) hx
  have h₃ := NormalLapseEstimate.ricci_eq (chart H) hx
  change (levels H).metric.tensorNorm (Tensor.ofFormField (tensor H) x₀) =
    tensorLength (g H) (k H) x₀ at h₁
  change (levels H).metric.tensorNorm (Tensor.covariantDerivative (finBasis ℝ Ambient)
    (levels H).metric.toSmoothMetric (Tensor.ofFormField (tensor H)) x₀) =
    derivativeLength (g H) (k H) x₀ at h₂
  change (levels H).metric.tensorNorm ((levels H).metric.ricciJetTensor 0 x₀) =
    ricciLength (g H) x₀ at h₃
  rw [h₁,h₂,h₃,X_eq H hs] at hh
  apply residual_cost (Real.sqrt_nonneg _) (axis_length H hs y j) (theta_le H (s := s) y)
    (acceleration_le H hs y) (W_nonneg H (s := s) y)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [X_eq H hs y] at he ⊢
  exact he.trans (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _))

theorem defect_le (j : Fin 2) :
    |Annulus.covJ (g H) (k H) x₀ (N H x₀) (Xj H j s y)| +
      |(1/2:ℝ) * fderiv ℝ (Annulus.E (g H) (k H)) x₀ (Xj H j s y)| ≤ 2 * Q₀ := by
  have hp := (smoothData H).positive x₀
  have hj := covJ_le (g H) (k H) x₀ (N H x₀) (Xj H j s y) hp
  rw [normal_length H hs y,mul_one] at hj
  have he := linear_le hp (fderiv ℝ (Annulus.E (g H) (k H)) x₀) (Xj H j s y)
  have he' : |fderiv ℝ (Annulus.E (g H) (k H)) x₀ (Xj H j s y)| ≤
      Annulus.dELength (g H) (k H) x₀ * 2 :=
    he.trans (mul_le_mul_of_nonneg_left (axis_length H hs y j) (Real.sqrt_nonneg _))
  have hj' := hj.trans (mul_le_mul_of_nonneg_left (axis_length H hs y j)
    (show 0 ≤ Annulus.covJLength (g H) (k H) x₀ from Real.sqrt_nonneg _))
  rw [defectSize,← X_eq H hs y,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hn : 0 ≤ Annulus.dELength (g H) (k H) x₀ := Real.sqrt_nonneg _
  linarith only [hj',he',hn]

theorem U_le (j : Fin 2) :
    |U H j s y| ≤ 100000 * ((W₀ + k₀') * R + Q₀) := by
  rw [U,divergence_eq H (mem H (before H hs) y)]
  have hr := R_nonneg H (s := s) y
  have hw := W_nonneg H (s := s) y
  have hk : 0 ≤ k₀' := Real.sqrt_nonneg _
  have hq : 0 ≤ Q₀ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he := correction_le H hs y j
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add (abs_add_le ..) le_rfl)) he).trans ?_)
  linarith only [residual_le H hs y j,defect_le H hs y j,mul_nonneg hw hr,mul_nonneg hk hr,hq]

end Curvature.Initial.FluxDerivative
