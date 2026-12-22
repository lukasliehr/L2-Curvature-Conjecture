import Curvature.Initial.FluxDerivative.Identity
import Curvature.Initial.FluxDerivative.Values

/-!
# Separating divergences in the time derivative of F

Step 4 of `st:fd069-2:differentiated`. Keep the density inside
the divergence of the leaf one-form until using the product rule.
Thus the terms forming E have no second derivatives of k or Ricci.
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

def multiplier (l j : Fin 2) : Scalar := fun s y => a H s y * A H l j s y
def divided (l j : Fin 2) : Scalar := fun s y => multiplier H l j s y * a H s y * (ρ H s y)⁻¹
def transport (l i j : Fin 2) : Scalar := fun s y => multiplier H l j s y * β H i s y

def principal (i l j : Fin 2) : Scalar := fun s y =>
  divided H l j s y * densityFlux H i j s y - transport H l i j s y * J H j s y

def T (i l : Fin 2) : Scalar := fun s y => ∑ j, principal H i l j s y

def remainder (i l j : Fin 2) : Scalar := fun s y =>
  spatial i (transport H l i j s) y * J H j s y -
    spatial i (divided H l j s) y * densityFlux H i j s y

def error (l j : Fin 2) : Scalar := fun s y =>
  time (multiplier H l j) s y * J H j s y -
    multiplier H l j s y * a H s y * U H j s y + ∑ i, remainder H i l j s y

def E (l : Fin 2) : Scalar := fun s y => ∑ j, error H l j s y

theorem F_eq (l : Fin 2) (s : ℝ) (y : Plane) :
    F H l s y = ∑ j, multiplier H l j s y * J H j s y := by
  simp only [F,multiplier,Finset.mul_sum,mul_assoc]

variable {s : ℝ} (hs : s ∈ times b)

include hs

open LapseBridge (slice_smooth smooth_a smooth_A smooth_ρ smooth_β smooth_J smooth_M ρ_pos)

omit hs in
theorem principal_eq (y : Plane) (i l j : Fin 2) :
    principal H i l j s y =
      a H s y ^ 2 * A H l j s y * tangential H i j s y -
      a H s y * A H l j s y * β H i s y * J H j s y := by
  rw [principal,divided,densityFlux,transport,multiplier,mul_assoc _ (ρ H s y)⁻¹,
    inv_mul_cancel_left₀ (ρ_pos H s y).ne']
  ring

theorem multiplier_smooth (l j : Fin 2) : ContDiff ℝ ∞ (multiplier H l j s) :=
  (slice_smooth H (smooth_a H) (before H hs)).mul
    (slice_smooth H (smooth_A H l j) (before H hs))

theorem divided_smooth (l j : Fin 2) : ContDiff ℝ ∞ (divided H l j s) :=
  ((multiplier_smooth H hs l j).mul (slice_smooth H (smooth_a H) (before H hs))).mul
    ((slice_smooth H (smooth_ρ H) (before H hs)).inv fun y => (ρ_pos H s y).ne')

theorem transport_smooth (l i j : Fin 2) : ContDiff ℝ ∞ (transport H l i j s) :=
  (multiplier_smooth H hs l j).mul (slice_smooth H (smooth_β H i) (before H hs))

theorem densityFlux_smooth (i j : Fin 2) : ContDiff ℝ ∞ (densityFlux H i j s) :=
  (slice_smooth H (smooth_ρ H) (before H hs)).mul <| ContDiff.sum fun r _ =>
    (slice_smooth H (smooth_A H i r) (before H hs)).mul
      (slice_smooth H (smooth_M H r j) (before H hs))

theorem principal_smooth (i l j : Fin 2) : ContDiff ℝ ∞ (principal H i l j s) :=
  ((divided_smooth H hs l j).mul (densityFlux_smooth H hs i j)).sub
    ((transport_smooth H hs l i j).mul (slice_smooth H (smooth_J H j) (before H hs)))

theorem T_smooth (i l : Fin 2) : ContDiff ℝ ∞ (T H i l s) :=
  ContDiff.sum fun j _ => principal_smooth H hs i l j

theorem time_diff {v : Scalar}
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (LapseBridge.domain H)) (y : Plane) :
    DifferentiableAt ℝ (fun t => v t y) s := by
  have hh := hv.contDiffAt ((chart H).rising.open_strip.mem_nhds
    (show (s,y) ∈ LapseBridge.domain H from ⟨before H hs,trivial⟩))
  exact (hh.differentiableAt (by simp)).comp s (f := fun t => (t,y))
    (differentiableAt_id.prodMk (differentiableAt_const y))

theorem multiplier_time (y : Plane) (l j : Fin 2) :
    time (multiplier H l j) s y =
      time (a H) s y * A H l j s y + a H s y * time (A H l j) s y :=
  ((time_diff H hs (smooth_a H) y).hasDerivAt.mul
    (time_diff H hs (smooth_A H l j) y).hasDerivAt).deriv

end Curvature.Initial.FluxDerivative
