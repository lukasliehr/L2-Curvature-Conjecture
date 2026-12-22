import Curvature.Initial.FluxDerivative.Fields

/-!
# Exact divergence decomposition for ∂ₛF

For `st:fd069-2:differentiated`, use the ordinary product rule
for a smooth slice before estimating any negative Sobolev norm.
The divergence is on the full product containing the free index l.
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

theorem spatial_mul (i : Fin 2) {v w : Plane → ℝ} {y : Plane}
    (hv : DifferentiableAt ℝ v y) (hw : DifferentiableAt ℝ w y) :
    spatial i (fun z => v z * w z) y = v y * spatial i w y + w y * spatial i v y := by
  simp only [spatial,fderiv_fun_mul hv hw,add_apply,smul_apply,smul_eq_mul]

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

variable {s : ℝ} (hs : s ∈ times b) (y : Plane)
include hs

theorem product (i l j : Fin 2) :
    spatial i (principal H i l j s) y + remainder H i l j s y =
      divided H l j s y * spatial i (densityFlux H i j s) y -
      transport H l i j s y * spatial i (J H j s) y := by
  have hc := (divided_smooth H hs l j).differentiable (by simp) y
  have hd := (densityFlux_smooth H hs i j).differentiable (by simp) y
  have ht := (transport_smooth H hs l i j).differentiable (by simp) y
  have hj := (LapseBridge.slice_smooth H (LapseBridge.smooth_J H j)
    (before H hs)).differentiable (by simp) y
  unfold principal
  simp only [spatial,remainder,
    fderiv_fun_sub (hc.fun_mul hd) (ht.fun_mul hj),sub_apply,fderiv_fun_mul hc hd,
    fderiv_fun_mul ht hj,add_apply,smul_apply,smul_eq_mul]
  ring

theorem divergence_sum (i l : Fin 2) :
    spatial i (T H i l s) y = ∑ j, spatial i (principal H i l j s) y := by
  have hd (j : Fin 2) (_ : j ∈ Finset.univ) := (principal_smooth H hs i l j).differentiable
    (by simp) y
  unfold T
  rw [spatial,fderiv_fun_sum hd,sum_apply]
  rfl

theorem single (l j : Fin 2) :
    time (multiplier H l j) s y * J H j s y + multiplier H l j s y * time (J H j) s y =
      (∑ i, spatial i (principal H i l j s) y) + error H l j s y := by
  have hh := congrArg (fun q : Fin 2 → ℝ => ∑ i, q i)
    (funext fun i => product H hs y i l j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,transport,divided,mul_assoc,
    ← Finset.mul_sum] at hh
  rw [J_time H (before H hs),error]
  linear_combination -hh

theorem flux (l : Fin 2) :
    dF H l s y = (∑ i, spatial i (T H i l s) y) + E H l s y := by
  have ht (j : Fin 2) (_ : j ∈ Finset.univ) : HasDerivAt
      (fun t => multiplier H l j t y * J H j t y)
      (time (multiplier H l j) s y * J H j s y + multiplier H l j s y * time (J H j) s y) s := by
    have hr : DifferentiableAt ℝ (fun t => multiplier H l j t y) s :=
      (time_diff H hs (LapseBridge.smooth_a H) y).mul (time_diff H hs (LapseBridge.smooth_A H l j) y)
    exact hr.hasDerivAt.mul (time_diff H hs (LapseBridge.smooth_J H j) y).hasDerivAt
  have he := (HasDerivAt.fun_sum ht).deriv
  simp only [single H hs y l,Finset.sum_add_distrib] at he
  rw [dF,time]
  simp only [F_eq,he,divergence_sum H hs y,E]
  rw [Finset.sum_comm]

end Curvature.Initial.FluxDerivative
