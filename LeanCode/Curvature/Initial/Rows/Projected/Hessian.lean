import Curvature.Initial.Rows.Projected.Basic

/-!
# Covariant derivative of the complex differential

For Lemma 62.14 (`st:fd084-1:scalar-rows`), differentiate the
complex scalar differential on a moving vector field using real
and imaginary components. In the coordinate expansion only the
second Hessian argument is projected onto the phase plane.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)

namespace Metric
variable (M : Metric) {x : Ambient} {f : Ambient → ℂ} {V : Ambient → Ambient}

private theorem hessian_component (hf : ContDiffAt ℝ 2 f x) (hV : DifferentiableAt ℝ V x)
    (A : ℂ →L[ℝ] ℝ) (W : Ambient) :
    M.hess (A ∘ f) x W (V x) =
      A (fderiv ℝ (fun y => fderiv ℝ f y (V y)) x W - fderiv ℝ f x (M.nabla V x W)) := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : (fun y => fderiv ℝ (A ∘ f) y (V y)) =ᶠ[𝓝 x]
      A ∘ (fun y => fderiv ℝ f y (V y)) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact DFunLike.congr_fun
      (A.hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv (V y)
  rw [M.hessian_apply (A.contDiff.comp_contDiffAt x hf) hV,he.fderiv_eq (𝕜 := ℝ),
    (A.hasFDerivAt.comp x (hd.clm_apply hV).hasFDerivAt).fderiv,
    (A.hasFDerivAt.comp x (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,map_sub]

theorem complex_hessian_apply (hf : ContDiffAt ℝ 2 f x) (hV : DifferentiableAt ℝ V x)
    (W : Ambient) :
    fderiv ℝ (fun y => fderiv ℝ f y (V y)) x W =
      M.complexHessian f x W (V x) + fderiv ℝ f x (M.nabla V x W) := by
  apply sub_eq_iff_eq_add.mp
  exact Complex.ext (M.hessian_component hf hV Complex.reCLM W).symm
    (M.hessian_component hf hV Complex.imCLM W).symm

end Metric

namespace Phase
variable {M : Metric} (q : Phase M)

private theorem projected_real (f : Ambient → ℝ) (x v w : Ambient) :
    M.hess f x v (q.project x w) = ∑ i : Fin 3, ∑ j : Fin 3, v i * w j *
      M.hess f x (axis i) (q.project x (axis j)) := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v,← Sobolev.sum_coord_axis w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem hessian_coordinates (f : Ambient → ℂ) (x v w : Ambient) :
    M.complexHessian f x v (q.project x w) =
      ∑ i : Fin 3, ∑ j : Fin 3, (v i : ℂ) * (w j : ℂ) *
        M.complexHessian f x (axis i) (q.project x (axis j)) := by
  apply Complex.ext <;>
    simp only [Metric.complexHessian,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] <;>
    exact q.projected_real _ x v w

end Phase
end Curvature.Initial.Double
