import Curvature.Calculus.LapseEnergy.Order
import Curvature.Green.LogLapse.Bochner.Calculus

/-!
# The scalar exponential barrier

For `sc:weighted-elliptic:normalized-lapse` apply the intrinsic
chain rule and take the metric trace. The surviving square has a
positive sign in the Jacobi operator of the difference.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open Harmonic (laplacian volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "L" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g}


namespace Barrier

open Green.LogLapse (real_deriv laplacian_chain traceAt_df traceAt_add regular_df)
open Green.LapseEnergy (negative_laplacian)
open Bochner (dfTensor df_apply)
local notation "b₀" => Initial.basis
variable {u v V : M → ℝ} (hg : IsRiemannian I g)

theorem laplace_add (hu : ContMDiff I L ∞ u) (hv : ContMDiff I L ∞ v) (x : M) :
    laplacian hg (u+v) x = laplacian hg u x + laplacian hg v x := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have he : dfTensor b₀ hg.toSmoothMetric (u+v) =
      dfTensor b₀ hg.toSmoothMetric u + dfTensor b₀ hg.toSmoothMetric v := by
    funext y
    apply (Tensor.oneFormEquiv _).injective
    ext z
    rw [Pi.add_apply,map_add,LinearMap.add_apply,df_apply _ (hu.add hv),df_apply _ hu,df_apply _ hv,
      mvfderiv_add (hu.mdifferentiable (by simp) y) (hv.mdifferentiable (by simp) y),add_apply]
  rw [← traceAt_df hg (hu.add hv) e,he,traceAt_add hg (regular_df hg hu) (regular_df hg hv),
    traceAt_df hg hu,traceAt_df hg hv]

theorem laplace_sub (hu : ContMDiff I L ∞ u) (hv : ContMDiff I L ∞ v) (x : M) :
    laplacian hg (u-v) x = laplacian hg u x - laplacian hg v x := by
  rw [sub_eq_add_neg,laplace_add hg hu (v := -v) hv.neg,negative_laplacian hg hv,sub_eq_add_neg]

omit [IsManifold I ∞ M] in
theorem smooth (hv : ContMDiff I L ∞ v) :
    ContMDiff I L ∞ (Real.exp ∘ (-v)) :=
  Real.contDiff_exp.contMDiff.comp hv.neg

theorem laplace_exp (hv : ContMDiff I L ∞ v) (x : M) :
    laplacian hg (Real.exp ∘ (-v)) x =
      Real.exp (-v x) * (hg.differentialNorm v x ^ 2 - laplacian hg v x) := by
  let w := Real.exp ∘ (-v)
  have hw : ContMDiff I L ∞ w := smooth hv
  have hd (p : M) (z : TangentSpace I p) : mvfderiv I w p z = (-w) p * mvfderiv I v p z := by
    rw [show mvfderiv I w p z = _ from real_deriv (a := -v) hv.neg p (Real.hasDerivAt_exp _) z,
      mvfderiv_neg,neg_apply,mul_neg]
    exact (neg_mul (w p) _).symm
  change laplacian hg w x = w x * _
  rw [laplacian_chain hg hw (b := -w) hw.neg hv hd,mvfderiv_neg,neg_apply,hd,Pi.neg_apply,neg_mul,
    neg_neg,← hg.gradient_pairing]
  have hh : g x (Curvature.gradient I g v x) (Curvature.gradient I g v x) =
      hg.differentialNorm v x ^ 2 := Green.LogLapse.f_eq hg v x
  rw [hh,mul_sub,sub_eq_add_neg,neg_mul]

theorem comparison_eq (hu : ContMDiff I L ∞ u) (hv : ContMDiff I L ∞ v)
    (hu' : ∀ x, laplacian hg u x = V x * u x)
    (hv' : ∀ x, -laplacian hg v x = V x) (x : M) :
    -laplacian hg (u - Real.exp ∘ (-v)) x + V x * (u x - Real.exp (-v x)) =
      Real.exp (-v x) * hg.differentialNorm v x ^ 2 := by
  rw [laplace_sub hg hu (smooth hv),laplace_exp hg hv,hu',← hv']
  ring

end Barrier
end Curvature.Weighted.Elliptic
