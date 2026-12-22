import Curvature.Initial.FluxDerivative.AxisBound

/-!
# Correction in the normal divergence identity

In `st:fd069-2:differentiated` the trace differentiates the
single ambient field Zⱼ. The resulting three terms all have one
factor of the original undifferentiated source.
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

include hs

theorem mean_le : |(levels H).mean x₀| ≤ 3 * W₀ := by
  have hh := (levels H).mean_abs_le x₀
  rw [NormalLapseEstimate.theta_eq H hs y] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (theta_le H (s := s) y) (by norm_num))

theorem acceleration_le : length (g H x₀) ((levels H).alpha x₀) ≤ 2 * W₀ :=
  (NormalLapseEstimate.alpha_le H hs y).trans
    (mul_le_mul_of_nonneg_left (v_le H (s := s) y) (by norm_num))

theorem trace_slot (j : Fin 2) (i : Fin 3) :
    |T H x₀ (fr (chart H) x₀ i)
      ((levels H).metric.vectorDerivative (Z H j) x₀ (fr (chart H) x₀ i))| ≤
        R * (19464 * W₀) := by
  have he : length (g H x₀) (fr (chart H) x₀ i) = 1 := by
    have hu : ambient H x₀ (fr (chart H) x₀ i) (fr (chart H) x₀ i) = 1 :=
      (ortho (chart H) x₀ i i).trans (if_pos rfl)
    exact (congrArg Real.sqrt hu).trans Real.sqrt_one
  refine (combined H hs y _ _).trans ?_
  rw [he,mul_one]
  exact mul_le_mul_of_nonneg_left (Z_column H hs y j he) (R_nonneg H (s := s) y)

theorem correction_le (j : Fin 2) :
    |(levels H).sourceC (tensor H) (Z H j) x₀| ≤ 58402 * (W₀ * R) := by
  have hw := W_nonneg H (s := s) y
  have hr := R_nonneg H (s := s) y
  have ht := (Finset.abs_sum_le_sum_abs ..).trans (PrefixTilt.sum3_le (trace_slot H hs y j))
  have hn : |T H x₀ (N H x₀) (Z H j x₀)| ≤ 2 * R := by
    rw [Z_eq H j (before H hs)]
    simpa only [J,abs_neg] using J_le H hs y j
  have ha := (combined H hs y ((levels H).alpha x₀) (Z H j x₀)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (acceleration_le H hs y) hr)
      (Z_length H hs y j) (Real.sqrt_nonneg _) (by positivity))
  rw [(levels H).sourceC_frame (tensor H) (Z H j) x₀ (fr (chart H) x₀) (ortho (chart H) x₀)]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) ht).trans ?_)
  rw [abs_mul,abs_neg]
  refine (add_le_add (add_le_add (mul_le_mul (mean_le H hs y) hn (abs_nonneg _)
    (by positivity)) ha) le_rfl).trans_eq ?_
  ring

end Curvature.Initial.FluxDerivative
