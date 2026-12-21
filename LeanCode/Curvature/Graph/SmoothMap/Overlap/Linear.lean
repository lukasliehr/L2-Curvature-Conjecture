import Curvature.Graph.Jacobi
import Curvature.Graph.CoefficientFormula.Identity
import Curvature.Graph.SmoothMap.Basic

/-!
# The pointwise initial differential in coefficient notation

For `st:fd030-3:smooth-map`, restrict the differential of the
classical graph expression to each of the two argument blocks.
No realization by smooth representatives is needed for the Hessian.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation Curvature.Graph.Jacobi
noncomputable section

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false


namespace Curvature.Graph.SmoothMap

open Sobolev (axis)
open NormalFoliation (Block time space k sliceGamma)
open RicciCoordinates (Mat)
local notation "b₀" => Initial.basis
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,Param)


open CoefficientFormula (leading lower jetMean_eq jetMean_germ)
open Strip (metric path)

open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Strip.Index Z) {x : X}

theorem lower_zero (hx : x ∈ Labels.working Z.selection i) : lower O α i x 0 = 0 := by
  have hh := Jacobi.strip_zero O α i (Labels.working_sub Z.selection i hx)
  change jetMean _ _ (0,x) 0 0 = 0 at hh
  rw [jetMean_eq O α i (Strip.time_flow Z (Strip.zero_mem Z)),map_zero,zero_add] at hh
  exact hh

private def injectJet : Jet →L[ℝ] Jacobi.Variables :=
  (ContinuousLinearMap.fst ℝ ℝ Slope).prod
    ((ContinuousLinearMap.snd ℝ ℝ Slope).prod 0)

private def injectHess : Hess →L[ℝ] Jacobi.Variables :=
  (0 : Hess →L[ℝ] ℝ).prod ((0 : Hess →L[ℝ] Slope).prod (ContinuousLinearMap.id ℝ _))

private theorem injectJet_apply (x : Jet) : injectJet x = (x.1,x.2,0) := rfl
private theorem injectHess_apply (x : Hess) : injectHess x = (0,0,x) := rfl

theorem lower_derivative (hx : x ∈ Labels.working Z.selection i) (j : Jet) :
    fderiv ℝ (lower O α i x) 0 j =
      fderiv ℝ (Jacobi.evaluation (metric O α i) (path O α i) x) 0 (j.1,j.2,0) := by
  let F := Jacobi.evaluation (metric O α i) (path O α i) x
  have h : DifferentiableAt ℝ F (injectJet 0) := by
    rw [map_zero]
    exact Jacobi.strip_differentiable O α i (Labels.working_sub Z.selection i hx)
  have he : lower O α i x =ᶠ[𝓝 0] F ∘ injectJet := by
    filter_upwards [jetMean_germ O α i (Strip.time_flow Z (Strip.zero_mem Z)) x 0 0] with w hw
    rw [map_zero,zero_add] at hw
    rw [Function.comp_apply,injectJet_apply]
    exact hw.symm
  rw [he.fderiv_eq,(h.hasFDerivAt.comp 0 injectJet.hasFDerivAt).fderiv,map_zero]
  rfl

theorem leading_initial (hx : x ∈ Labels.working Z.selection i) (Q : Hess) :
    leading O α i x 0 Q =
      fderiv ℝ (Jacobi.evaluation (metric O α i) (path O α i) x) 0 (0,0,Q) := by
  let F := Jacobi.evaluation (metric O α i) (path O α i) x
  have h : DifferentiableAt ℝ F (injectHess 0) := by
    rw [map_zero]
    exact Jacobi.strip_differentiable O α i (Labels.working_sub Z.selection i hx)
  have he : F ∘ injectHess = (leading O α i x 0 : Hess → ℝ) := by
    funext H
    rw [Function.comp_apply,injectHess_apply]
    change jetMean (metric O α i) (path O α i) (0,x) 0 H = _
    rw [jetMean_eq O α i (Strip.time_flow Z (Strip.zero_mem Z)),
      show ((0,0):Jet) = 0 by rfl,lower_zero O α i hx,add_zero]
  have hh := (h.hasFDerivAt.comp 0 injectHess.hasFDerivAt).fderiv
  rw [he,ContinuousLinearMap.fderiv,map_zero] at hh
  exact DFunLike.congr_fun hh Q

theorem pointwise_linear (hx : x ∈ Labels.working Z.selection i) (j : Jet) (Q : Hess) :
    leading O α i x 0 Q + fderiv ℝ (lower O α i x) 0 j =
      Jacobi.linear (Harmonic.metricMatrix (Labels.label Z.selection i) (P.g α)) x
        (Initial.normSq (P.metric α) (P.k α) ((Labels.label Z.selection i).symm x))
        j.1 j.2 Q := by
  rw [leading_initial O α i hx,lower_derivative O α i hx,← map_add]
  have he : ((0,0,Q) : Jacobi.Variables) + (j.1,j.2,0) = (j.1,j.2,Q) := by
    simp [Prod.mk_add_mk]
  rw [he,Jacobi.strip_derivative O α i (Labels.working_sub Z.selection i hx)]

end Curvature.Graph.SmoothMap
