import Curvature.Initial.ForcedStrip.Levels.Chart
import Curvature.Geometry.Bochner.Manifold

/-!
# Scalar Hessians and metric traces on the graph

Lemma 49.10 (`st:fe062-1:strip-level`). The Hessian of a strip scalar
is defined by the ambient covariant derivative of its gradient. On
the level, use the actual horizontal coordinates in the scalar
Hessian. Conjugating the raised forms identifies their traces.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (field form)
open LocalLevels (Data level)
open Atlas
open Tensor.WeightedContractions (tracePair)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace Phase
variable (F : Phase) (g : Field) (w : Sphere) (f : Ambient → ℝ)

def hessian (x : Ambient) : Chart.Form Ambient :=
  (form (g x)).comp (F.vectorDCLM g w x (F.gradScalar g w f))

def laplace := Chart.metricTrace (field g) (F.hessian g w f)

theorem hessian_apply (x v z : Ambient) :
    F.hessian g w f x v z = form (g x) (F.vectorD g w (F.gradScalar g w f) x v) z := rfl

end Phase
namespace Levels

theorem trace_eq {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold 𝓘(ℝ,V) ∞ M] {G : BilinearField 𝓘(ℝ,V) M}
    (R : IsRiemannian 𝓘(ℝ,V) G) (p : M)
    (e : TangentSpace 𝓘(ℝ,V) p ≃ₗ[ℝ] V)
    (A : Tensor (TangentSpace 𝓘(ℝ,V) p) 0 2) (B C : Chart.Form V)
    (hi : B.IsInvertible)
    (hm : ∀ v w, G p v w = B (e v) (e w))
    (ha : ∀ v w, Tensor.evaluate Fin.elim0 ![v,w] A = C (e v) (e w)) :
    letI := tangent_finite 𝓘(ℝ,V) p
    Tensor.scalarEquiv _ (tracePair (R.flat p) A) =
      Chart.traceL (E := V) (B.inverse.comp C) := by
  letI := tangent_finite 𝓘(ℝ,V) p
  let L := (R.flat p).symm.toLinearMap.comp (Optical.bilinear A)
  have he : e.conj L = (B.inverse.comp C).toLinearMap := by
    ext1 v
    rw [LinearEquiv.conj_apply_apply]
    apply hi.injective
    ext w
    obtain ⟨z,rfl⟩ := e.surjective w
    change B (e (L (e.symm v))) (e z) = B (B.inverse (C v)) (e z)
    rw [← hm,hi.self_apply_inverse]
    exact (R.sharp_apply _ _).trans ((Optical.bilinear_apply A _ _).trans
      ((ha _ z).trans (by rw [e.apply_symm_apply])))
  rw [LocalLevels.tensor_trace R,Chart.traceL_apply,← he,LinearMap.trace_conj']

variable {F : Phase} {g : Field} {w : Sphere} {x : Ambient} {U : Set Ambient}
    {u f b : Ambient → ℝ} {s : ℝ}

namespace Extension
variable (E : Extension F g w U u) (hx : x ∈ U) (hs : x ∈ F.S w)
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) (he : EqOn f b (U ∩ F.S w))

include E hx hs hf he

theorem hessian_eq (v z : TangentSpace I x) :
    Tensor.evaluate Fin.elim0 ![v,z] (E.data.hessian f x) = F.hessian g w b x v z := by
  have hg := Optical.smooth_gradient E.data.metric.toSmoothMetric E.data.open_set hf
  rw [E.data.hessian_value hf hx,E.vectorD_eq hx hs hg
    (Y := F.gradScalar g w b) (fun _ hy => E.grad_eq hy.1 hy.2 hf he)]
  rfl

theorem laplace_eq : E.data.laplace f x = F.laplace g w b x :=
  trace_eq E.data.metric x (LinearEquiv.refl ℝ Ambient) (E.data.hessian f x) (form (g x))
    (F.hessian g w b x) (RicciCoordinates.form_invertible (E.positive x).det_pos.ne')
    (fun _ _ => rfl) (E.hessian_eq hx hs hf he)

end Extension

variable (D : Data (Local.ambient g) U u)
    {χ : OpenPartialHomeomorph (level U u s) Plane}
    (hχ : letI := (D.embedded s).charted
      χ ∈ maximalAtlas P ∞ (level U u s))
    {p : level U u s} (hp : p ∈ χ.source)
    (hi : (fun y => (χ.symm y).val) =ᶠ[𝓝 (χ p)] (fun y => F.X w (s,y)))
    (hs : s ∈ Continuity.times 2)
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) (he : EqOn f b (U ∩ F.S w))

include hχ hp hi hs

theorem leaf_pair :
    letI := (D.embedded s).charted
    ∀ v z : TangentSpace P p,
      D.gamma s p v z = form (F.gamma g w s (χ p))
        (differential hχ hp v) (differential hχ hp z) := by
  letI := (D.embedded s).charted
  intro v z
  have h := coefficients_apply hχ hp (D.gamma s) (differential hχ hp v) (differential hχ hp z)
  rw [(coefficients_eq D hχ hp hi hs).eq_of_nhds,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm

include hf he

theorem leaf_hessian :
    letI := (D.embedded s).charted
    ∀ v z : TangentSpace P p,
      Tensor.evaluate Fin.elim0 ![v,z] (D.leafHessian s f p) =
        F.leafHessian g w b s (χ p) (differential hχ hp v) (differential hχ hp z) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro v z
  let R := D.riemannian s
  let A := f ∘ (Subtype.val : level U u s → Ambient)
  let G := coefficients χ (D.gamma s)
  let Y := gradient P (D.gamma s) A
  have hA : ContMDiff P 𝓘(ℝ,ℝ) ∞ A := contMDiffOn_univ.mp
    (hf.comp (D.embedded s).inclusion_smooth.contMDiffOn (fun q _ => q.property.1))
  have hg := (Optical.smooth_gradient R.toSmoothMetric isOpen_univ hA.contMDiffOn).contMDiffAt
    (x := p) univ_mem
  have hD := R.toSmoothMetric.vectorDerivative_inChart hχ hp
    (hg.mdifferentiableAt (by simp)) v
  have hY : vectorCoords χ Y =ᶠ[𝓝 (χ p)] Chart.scalarGradient G (A ∘ χ.symm) := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hp)] with y hy
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
    rw [vectorCoords_apply hχ hq]
    exact Bochner.gradient_inChart R.toSmoothMetric hχ hq hA
  have hd : differential hχ hp (Y p) = Chart.scalarGradient G (A ∘ χ.symm) (χ p) :=
    Bochner.gradient_inChart R.toSmoothMetric hχ hp hA
  have hm := R.toSmoothMetric.chart_metric hχ
  change differential hχ hp (R.vectorDerivative Y p v) = fderiv ℝ (vectorCoords χ Y)
    (χ p) (differential hχ hp v) + Chart.christoffel G (χ p) (differential hχ hp v)
      (differential hχ hp (Y p)) at hD
  rw [hY.fderiv_eq (𝕜 := ℝ),hd,
    hm.scalarGradient_deriv (Bochner.smooth_coords hχ hA) (χ.map_source hp)] at hD
  have hG : G =ᶠ[𝓝 (χ p)] field (F.gamma g w s) := coefficients_eq D hχ hp hi hs
  have hF : A ∘ χ.symm =ᶠ[𝓝 (χ p)] F.pullScalar w b s := by
    filter_upwards [hi] with y hy
    have hh := he (show (χ.symm y).val ∈ U ∩ F.S w from
      ⟨(χ.symm y).property.1,by rw [hy]; exact F.mem w ⟨hs,trivial⟩⟩)
    exact hh.trans (congrArg b hy)
  have hi' : (G (χ p)).IsInvertible := hm.invertible _ (χ.map_source hp)
  have hpair : D.gamma s p (R.vectorDerivative Y p v) z =
      G (χ p) (differential hχ hp (R.vectorDerivative Y p v)) (differential hχ hp z) := by
    rw [hG.eq_of_nhds]
    exact leaf_pair D hχ hp hi hs _ _
  rw [D.leaf_hessian_value s hf p]
  refine hpair.trans ?_
  rw [hD,hi'.self_apply_inverse,Phase.leafHessian,Chart.scalarHessian,Chart.scalarHessian,
    Chart.oneFormD_apply,Chart.oneFormD_apply,christoffel_eq hG,hF.fderiv_eq (𝕜 := ℝ),
    (hF.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

theorem leaf_laplace :
    D.leafLaplace s f p = Chart.scalarLaplace (field (F.gamma g w s))
      (F.pullScalar w b s) (χ p) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  have hi' := ((D.riemannian s).toSmoothMetric.chart_metric hχ).invertible _ (χ.map_source hp)
  rw [(coefficients_eq D hχ hp hi hs).eq_of_nhds] at hi'
  exact trace_eq (D.riemannian s) p (differential hχ hp).toLinearEquiv (D.leafHessian s f p)
    _ (F.leafHessian g w b s (χ p)) hi' (leaf_pair D hχ hp hi hs)
      (leaf_hessian D hχ hp hi hs hf he)

end Levels
end Curvature.Initial.ForcedStrip
