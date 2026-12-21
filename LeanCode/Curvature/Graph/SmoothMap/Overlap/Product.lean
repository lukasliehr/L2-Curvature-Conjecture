import Curvature.Graph.Jacobi.Basic
import Curvature.Weighted.Elliptic.Operator.Jets

/-!
# Two derivatives of changes of product charts

The time coordinate is unchanged on a neighborhood of the
point in the overlap. In particular its entire Hessian vanishes.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.SmoothMap

open Sobolev (axis)
open NormalFoliation (time space k sliceGamma)
open RicciCoordinates (Mat)
local notation "b₀" => Initial.basis
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,Param)

open Jacobi


namespace Overlap

variable {f : Param → Param} {T : OpenPartialHomeomorph X X} {z : Param}

theorem product_first (h : f =ᶠ[𝓝 z] fun w => (w.1,T w.2))
    (hd : DifferentiableAt ℝ T z.2) (u : Param) :
    fderiv ℝ f z u = (u.1,fderiv ℝ T z.2 u.2) := by
  have he := (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.prodMk
    (hd.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt)
  rw [(he.congr_of_eventuallyEq h).fderiv]
  rfl

theorem product_second (h : f =ᶠ[𝓝 z] fun w => (w.1,T w.2))
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (hT : ContDiffOn ℝ ∞ T T.source) (hz : z.2 ∈ T.source) (u v : Param) :
    fderiv ℝ (fderiv ℝ f) z u v = (0,fderiv ℝ (fderiv ℝ T) z.2 u.2 v.2) := by
  have he : (fun w => fderiv ℝ f w v) =ᶠ[𝓝 z]
      fun w => (v.1,fderiv ℝ T w.2 v.2) := by
    filter_upwards [h.eventuallyEq_nhds,continuousAt_snd.eventually (T.open_source.eventually_mem hz)]
      with w hw hw'
    exact product_first hw ((hT.contDiffAt (T.open_source.mem_nhds hw')).differentiableAt
      (by simp)) v
  have hd := ((hT.fderiv_of_isOpen T.open_source (m := ∞) (by simp)).contDiffAt
    (T.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hh := (hasFDerivAt_const (𝕜 := ℝ) v.1 z).prodMk
    ((Chart.hasFDerivAt_eval hd.hasFDerivAt v.2).comp z
      (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt)
  exact DFunLike.congr_fun ((Chart.hasFDerivAt_eval hf.hasFDerivAt v).unique
    (hh.congr_of_eventuallyEq he)) u

end Overlap
end Curvature.Graph.SmoothMap
