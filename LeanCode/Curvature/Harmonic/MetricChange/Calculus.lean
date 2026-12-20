import Curvature.Harmonic.MetricChange.Basic

/-!
# Ordered derivatives of a matrix product

For `st:fd019-3:metric-change` and `st:fd019-3:glued-metric`. Work in
arbitrary directions to handle the two chain-rule slots after composition.
The Hessian has its most recent derivative in the first slot.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange

open Extension.Ball.Density
open RicciCoordinates (Mat)

variable {f g : X → Mat 3} {x : X}

private theorem transpose_at (hf : DifferentiableAt ℝ f x) (v : X) :
    fderiv ℝ (fun y => (f y)ᵀ) x v = (fderiv ℝ f x v)ᵀ :=
  DFunLike.congr_fun (transpose.hasFDerivAt.comp x hf.hasFDerivAt).fderiv v

theorem fderiv_transpose (hf : ContDiffAt ℝ ∞ f x) (v : X) :
    fderiv ℝ (fun y => (f y)ᵀ) x v = (fderiv ℝ f x v)ᵀ :=
  transpose_at (df hf) v

theorem second_transpose (hf : ContDiffAt ℝ ∞ f x) (v w : X) :
    H (fun y => (f y)ᵀ) x v w = (H f x v w)ᵀ := by
  have ht : ContDiffAt ℝ ∞ (fun y => (f y)ᵀ) x := transpose.contDiff.contDiffAt.comp x hf
  have he : (fun y => fderiv ℝ (fun z => (f z)ᵀ) y w) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ f y w)ᵀ :=
    (df_near hf).mono fun _ hy => transpose_at hy w
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f y w) x :=
    (df' hf).clm_apply (differentiableAt_const w)
  erw [← H_apply ht, he.fderiv_eq (𝕜 := ℝ), transpose_at hd, H_apply hf]

private theorem product_at (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : X) :
    fderiv ℝ (fun y => f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  erw [fderiv_fun_mul' hf hg, add_comm]
  rfl

theorem fderiv_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (v : X) :
    fderiv ℝ (fun y => f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v :=
  product_at (df hf) (df hg) v

theorem second_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (v w : X) :
    H (fun y => f y * g y) x v w =
      H f x v w * g x + fderiv ℝ f x w * fderiv ℝ g x v +
      fderiv ℝ f x v * fderiv ℝ g x w + f x * H g x v w := by
  have ht : ContDiffAt ℝ ∞ (fun y => f y * g y) x := hf.mul hg
  have he : (fun y => fderiv ℝ (fun z => f z * g z) y w) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y w * g y + f y * fderiv ℝ g y w :=
    ((df_near hf).and (df_near hg)).mono fun _ hy => product_at hy.1 hy.2 w
  have ha : DifferentiableAt ℝ (fun y => fderiv ℝ f y w) x :=
    (df' hf).clm_apply (differentiableAt_const w)
  have hb : DifferentiableAt ℝ (fun y => fderiv ℝ g y w) x :=
    (df' hg).clm_apply (differentiableAt_const w)
  erw [← H_apply ht, he.fderiv_eq (𝕜 := ℝ)]
  erw [fderiv_fun_add (ha.mul (df hg)) ((df hf).mul hb), add_apply,
    product_at ha (df hg), product_at (df hf) hb]
  erw [H_apply hf, H_apply hg]
  simp only [add_assoc]

end Curvature.Harmonic.MetricChange
