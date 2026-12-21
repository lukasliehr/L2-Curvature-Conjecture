import Curvature.Geometry.MetricTransport.Wave
import Curvature.WaveAtlas.Notation.Equations

/-!
# Scalar Hessians under a local coordinate change

To pass from the translated metric to the product in
`st:fd203-3:images`, apply the connection law in an open
coordinate neighborhood. The coordinate function on the
target is linear. The inhomogeneous term from its pullback
cancels the second derivative of the coordinate change.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas

open Chart
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U : Set E} {V : Set F} {f : E → F} {g : E → Form E} {h : F → Form F}
    (P : MetricPullbackOn f g h U U V) (ℓ : F →L[ℝ] ℝ) {x : E}

include P

theorem hessian_linear (hx : x ∈ U) (v w : E) :
    scalarHessian g (ℓ ∘ f) x v w =
      scalarHessian h ℓ (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  let L : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.compL ℝ E F ℝ ℓ
  have he : fderiv ℝ (ℓ ∘ f) =ᶠ[𝓝 x] L ∘ fderiv ℝ f := by
    filter_upwards [P.source.isOpen.eventually_mem hx] with y hy
    exact (ℓ.hasFDerivAt.comp y ((P.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hd := ((P.contDiffAt_fderiv hx).differentiableAt (by simp)).hasFDerivAt
  have hh : fderiv ℝ (fderiv ℝ (ℓ ∘ f)) x v w = ℓ (fderiv ℝ (fderiv ℝ f) x v w) := by
    rw [he.fderiv_eq,(L.hasFDerivAt.comp x hd).fderiv]
    rfl
  have h₁ (u : E) : fderiv ℝ (ℓ ∘ f) x u = ℓ (fderiv ℝ f x u) :=
    DFunLike.congr_fun he.eq_of_nhds u
  rw [scalarHessian,scalarHessian,oneFormD_apply,oneFormD_apply,
    hh,h₁,P.christoffel_map hx,map_add]
  rw [show fderiv ℝ ℓ = fun _ => ℓ from funext fun _ => ℓ.fderiv,
    fderiv_fun_const,Pi.zero_apply,zero_apply,zero_apply]
  abel

theorem trace_linear (hx : x ∈ U) :
    scalarLaplace g (ℓ ∘ f) x = scalarLaplace h ℓ (f x) := by
  unfold scalarLaplace metricTrace
  apply traceL_eq_of_intertwines (P.invertible hx)
  intro v
  apply (P.target.invertible (f x) (P.mapsTo hx)).injective
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨w,rfl⟩ := P.surjective hx u
  rw [← P.metric x hx,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    (P.source.invertible x hx).self_apply_inverse,
    (P.target.invertible (f x) (P.mapsTo hx)).self_apply_inverse,hessian_linear P ℓ hx]

end Curvature.WaveAtlas
