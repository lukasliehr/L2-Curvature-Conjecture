import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Products in tangent directions

Part 17, `st:xb-175:directional-product`. The manifold derivative
uses the full tangent space at a boundary point. Limits can be taken
from any subset, in particular the interior of a slab.
-/

open Filter Manifold
open scoped ContDiff Manifold Topology

namespace Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {p : M} {f g : M → ℝ}

theorem directional_product (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p)
    (hg : MDifferentiableAt I 𝓘(ℝ,ℝ) g p) (v : TangentSpace I p) :
    mvfderiv I (f * g) p v = mvfderiv I f p v * g p + f p * mvfderiv I g p v := by
  rw [mvfderiv_mul hf hg]
  simp [mul_comm (g p),add_comm]

/-- Ordinary full-space derivatives of smooth coordinate extensions. -/
theorem directional_product_extension {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (f * g) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm (g x),add_comm]

/-- At a cap, locally defined extensions suffice for every one-sided
limit. Neither the cap nor its interior has to be open in the model. -/
theorem directional_product_extension_limit {f g : E → ℝ} {Y : E → E} {x : E}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (hY : ContinuousAt Y x) (U : Set E) :
    Tendsto (fun z => fderiv ℝ (f * g) z (Y z)) (𝓝[U] x)
      (𝓝 (fderiv ℝ f x (Y x) * g x + f x * fderiv ℝ g x (Y x))) := by
  rw [← directional_product_extension (hf.differentiableAt one_ne_zero)
    (hg.differentiableAt one_ne_zero)]
  exact (((hf.mul hg).continuousAt_fderiv one_ne_zero).clm_apply hY).continuousWithinAt

variable [IsManifold I ∞ M] {Y : ∀ p : M, TangentSpace I p}

theorem continuous_directional (hY : Continuous (T% Y)) (hf : ContMDiff I 𝓘(ℝ,ℝ) 1 f) :
    Continuous (fun x => mvfderiv I f x (Y x)) :=
  (contMDiff_snd_tangentBundle_modelSpace (n := 1) ℝ 𝓘(ℝ,ℝ)).continuous.comp
    ((hf.continuous_tangentMap le_rfl).comp hY)

theorem directional_product_limit (hY : Continuous (T% Y)) (hf : ContMDiff I 𝓘(ℝ,ℝ) 1 f)
    (hg : ContMDiff I 𝓘(ℝ,ℝ) 1 g) (p : M) (U : Set M) :
    Tendsto (fun z => mvfderiv I (f * g) z (Y z)) (𝓝[U] p)
      (𝓝 (mvfderiv I f p (Y p) * g p + f p * mvfderiv I g p (Y p))) := by
  have hc := ((continuous_directional hY hf).mul hg.continuous).add
    (hf.continuous.mul (continuous_directional hY hg))
  exact (hc.continuousWithinAt.tendsto (x := p) (s := U)).congr' (Eventually.of_forall fun z =>
    (directional_product ((hf z).mdifferentiableAt one_ne_zero)
      ((hg z).mdifferentiableAt one_ne_zero) (Y z)).symm)

end Curvature
