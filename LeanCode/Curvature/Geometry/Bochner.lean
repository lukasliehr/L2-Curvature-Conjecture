import Curvature.Geometry.Bochner.Manifold

/-!
# Bochner identities on a Riemannian manifold

Part 2, `st:geometry:bochner-lemma`. The one-form Laplacian contracts
the first two slots of the third derivative of the scalar. The scalar
Laplacian is the divergence of its gradient, equivalently the metric trace
of the scalar Hessian by `Bochner.trace_hessian`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.IsRiemannian
open Atlas Chart Bochner

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M} {f : M → ℝ}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι]

local notation "I₀" => 𝓘(ℝ, E)

/-- The one-form identity in any chart and any basis. -/
theorem bochner_one_form (hg : IsRiemannian I₀ g) (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source) (b : Basis ι ℝ E) (j : ι) :
    (∑ i, ∑ k, (gram (coefficients χ g (χ p)) b)⁻¹ i k *
      Tensor.inChart b χ (Tensor.covariantDerivative b hg.toSmoothMetric
        (Tensor.hessian b hg.toSmoothMetric f)) Fin.elim0 ![i,k,j] (χ p)) =
      mvfderiv I₀ (hg.divergence (gradient I₀ g f)) p (coordinateBasis hχ hp b j) +
        hg.ricciValue p (coordinateBasis hχ hp b j) (gradient I₀ g f p) := by
  rw [d_laplace hg.toSmoothMetric hχ hp hf, ricci_inChart hg.toSmoothMetric hχ hp,
    coordinateBasis_apply, ContinuousLinearEquiv.apply_symm_apply,
    gradient_inChart hg.toSmoothMetric hχ hp hf]
  simp only [third_inChart hg.toSmoothMetric hχ hf b _ (χ.map_source hp),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact (hg.chart_metric hχ).bochner_one_form (smooth_coords hχ hf) (χ.map_source hp) b (b j)

/-- The scalar formula in terms of the squared length of the gradient. -/
theorem bochner_energy (hg : IsRiemannian I₀ g) (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f)
    (b : Basis ι ℝ E) (p : M) :
    (1/2:ℝ) * hg.divergence (gradient I₀ g (fun q =>
      g q (gradient I₀ g f q) (gradient I₀ g f q))) p =
      hg.tensorNorm (Tensor.hessian b hg.toSmoothMetric f p) ^ 2 +
        mvfderiv I₀ (hg.divergence (gradient I₀ g f)) p (gradient I₀ g f p) +
        hg.ricciValue p (gradient I₀ g f p) (gradient I₀ g f p) := by
  have hχ := chart_mem_maximalAtlas (I := I₀) (n := ∞) p
  have hp := mem_chart_source E p
  rw [laplace_energy hg.toSmoothMetric hχ hp hf, hessian_norm hg hχ hp hf b,
    d_laplace hg.toSmoothMetric hχ hp hf, ricci_inChart hg.toSmoothMetric hχ hp,
    gradient_inChart hg.toSmoothMetric hχ hp hf]
  exact (hg.chart_metric hχ).bochner_scalar (smooth_coords hχ hf)
    ((chartAt E p).map_source hp) b

/-- The scalar Bochner formula with both tensor norms and the inverse
metric pairing of the two one-forms. -/
theorem bochner_scalar (hg : IsRiemannian I₀ g) (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f)
    (b : Basis ι ℝ E) (p : M) :
    (1/2:ℝ) * hg.divergence (gradient I₀ g (fun q =>
      hg.tensorNorm (dfTensor b hg.toSmoothMetric f q) ^ 2)) p =
      hg.tensorNorm (Tensor.hessian b hg.toSmoothMetric f p) ^ 2 +
        Tensor.metricPair (hg.flat p) 0 1 (dfTensor b hg.toSmoothMetric f p)
          (dfTensor b hg.toSmoothMetric (hg.divergence (gradient I₀ g f)) p) +
        hg.ricciValue p (gradient I₀ g f p) (gradient I₀ g f p) := by
  simp only [df_norm hg hf, df_pair hg.toSmoothMetric hf (smooth_laplace hg.toSmoothMetric hf)]
  exact hg.bochner_energy hf b p

end Curvature.IsRiemannian
