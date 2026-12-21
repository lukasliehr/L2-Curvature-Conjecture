import Curvature.Geometry.Bochner.Norm
import Curvature.Geometry.GeometricCurvature
import Curvature.Harmonic.Laplacian

/-!
# Scalar traces on the manifold

For `st:geometry:bochner-lemma`, identify the Hessian trace with the
divergence of the geometric gradient. The calculation in an arbitrary
chart also identifies its differential and the Ricci contraction.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Bochner
open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M} {f : M → ℝ}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι]

local notation "I₀" => 𝓘(ℝ, E)

theorem ricci_inChart (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (u v : TangentSpace I₀ p) :
    hg.ricciValue p u v = Chart.ricci (coefficients χ g) (χ p)
      (differential hχ hp u) (differential hχ hp v) := by
  let L : E →L[ℝ] E := (differential hχ hp).toContinuousLinearMap.comp (chartD I₀ p p).inverse
  have hc := chartD_invertible I₀ (mem_extChartAt_source p)
  have he : (differential hχ hp).toContinuousLinearMap.IsInvertible :=
    ⟨differential hχ hp,rfl⟩
  have hi : L.IsInvertible := he.comp hc.inverse
  rw [hg.ricciValue_eq]
  refine Chart.traceL_eq_of_intertwines (A := Chart.ricciEnd (hg.representative p)
    (extChartAt I₀ p p) (chartD I₀ p p u) (chartD I₀ p p v))
    (B := Chart.ricciEnd (coefficients χ g) (χ p) (differential hχ hp u)
      (differential hχ hp v)) hi ?_
  intro w
  obtain ⟨w,rfl⟩ := hc.surjective w
  have hL : L (chartD I₀ p p w) = differential hχ hp w := by
    rw [show L (chartD I₀ p p w) = differential hχ hp
      ((chartD I₀ p p).inverse (chartD I₀ p p w)) from rfl, hc.inverse_apply_self]
  rw [hL]
  exact hg.mixed_inChart hχ hp w u v

theorem gradient_inChart (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f) :
    differential hχ hp (gradient I₀ g f p) =
      scalarGradient (coefficients χ g) (f ∘ χ.symm) (χ p) := by
  rw [← vectorCoords_apply hχ hp]
  exact Harmonic.gradient_coords hg hχ hp ((hf p).mdifferentiableAt (by simp))

theorem laplace_inChart (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f) :
    hg.divergence (gradient I₀ g f) p =
      scalarLaplace (coefficients χ g) (f ∘ χ.symm) (χ p) := by
  letI := FiniteDimensional.complete ℝ E
  have hd := ((Harmonic.gradient_regular hg isOpen_univ
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffOn).contMDiffAt
    (isOpen_univ.mem_nhds (mem_univ p))).mdifferentiableAt (by simp)
  have he : vectorCoords χ (gradient I₀ g f) =ᶠ[𝓝 (χ p)]
      scalarGradient (coefficients χ g) (f ∘ χ.symm) := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hp)] with y hy
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
    exact Harmonic.gradient_coords hg hχ hq ((hf q).mdifferentiableAt (by simp))
  rw [hg.divergence_inChart hχ hp hd, he.fderiv_eq (𝕜 := ℝ), he.eq_of_nhds,
    scalarLaplace, metricTrace]
  apply congrArg traceL
  ext1 u
  rw [add_apply, (hg.chart_metric hχ).christoffel_symm (χ.map_source hp)]
  exact (hg.chart_metric hχ).scalarGradient_deriv (smooth_coords hχ hf) (χ.map_source hp) u

theorem trace_hessian (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f) (b : Basis ι ℝ E) :
    hg.divergence (gradient I₀ g f) p =
      ∑ i, ∑ j, (gram (coefficients χ g (χ p)) b)⁻¹ i j *
        Tensor.inChart b χ (Tensor.hessian b hg f) Fin.elim0 ![i,j] (χ p) := by
  rw [laplace_inChart hg hχ hp hf, scalarLaplace, (hg.chart_metric hχ).metricTrace_eq_sum
    (χ.map_source hp) b]
  simp only [hessian_inChart hg hχ hf b _ (χ.map_source hp),
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem laplace_regular (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (scalarLaplace (coefficients χ g) (f ∘ χ.symm)) χ.target := by
  letI := FiniteDimensional.complete ℝ E
  have hm := hg.chart_metric hχ
  exact traceL.contDiff.comp_contDiffOn
    (hm.smooth_inverse.clm_comp (hm.smooth_scalarHessian (smooth_coords hχ hf)))

theorem smooth_laplace (hg : SmoothMetric I₀ g) (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ (hg.divergence (gradient I₀ g f)) := by
  intro p
  let χ := chartAt E p
  have hχ := chart_mem_maximalAtlas (I := I₀) (n := ∞) p
  have hp := mem_chart_source E p
  have hd := (laplace_regular hg hχ hf).contDiffAt (χ.open_target.mem_nhds (χ.map_source hp))
  apply (hd.comp_contMDiffAt (contMDiffAt_of_mem_maximalAtlas hχ hp)).congr_of_eventuallyEq
  filter_upwards [χ.open_source.mem_nhds hp] with q hq using laplace_inChart hg hχ hq hf

theorem d_laplace (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f) (v : TangentSpace I₀ p) :
    mvfderiv I₀ (hg.divergence (gradient I₀ g f)) p v =
      fderiv ℝ (scalarLaplace (coefficients χ g) (f ∘ χ.symm)) (χ p) (differential hχ hp v) := by
  classical
  have hd := ((laplace_regular hg hχ hf).contDiffAt
    (χ.open_target.mem_nhds (χ.map_source hp))).differentiableAt (by simp)
  have he : hg.divergence (gradient I₀ g f) =ᶠ[𝓝 p]
      scalarLaplace (coefficients χ g) (f ∘ χ.symm) ∘ χ := by
    filter_upwards [χ.open_source.mem_nhds hp] with q hq using laplace_inChart hg hχ hq hf
  let X : TangentField E M := Function.update (fun _ => 0) p v
  have hx : X p = v := Function.update_self _ _ _
  rw [← hx]
  exact act_coord hχ hp he hd X

theorem energy_inChart (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f) :
    g p (gradient I₀ g f p) (gradient I₀ g f p) =
      gradientSquare (coefficients χ g) (f ∘ χ.symm) (χ p) := by
  rw [gradientSquare, ← gradient_inChart hg hχ hp hf,
    ← Harmonic.gradient_pairing_chart hg hχ hp ((hf p).mdifferentiableAt (by simp)),
    vectorCoords_apply hχ hp, coefficients_apply hχ hp,
    ContinuousLinearEquiv.symm_apply_apply]

theorem smooth_energy (hg : SmoothMetric I₀ g) (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ (fun q => g q (gradient I₀ g f q) (gradient I₀ g f q)) := by
  letI := FiniteDimensional.complete ℝ E
  intro p
  let χ := chartAt E p
  have hχ := chart_mem_maximalAtlas (I := I₀) (n := ∞) p
  have hp := mem_chart_source E p
  have hd := ((hg.chart_metric hχ).smooth_gradientSquare (smooth_coords hχ hf)).contDiffAt
    (χ.open_target.mem_nhds (χ.map_source hp))
  apply (hd.comp_contMDiffAt (contMDiffAt_of_mem_maximalAtlas hχ hp)).congr_of_eventuallyEq
  filter_upwards [χ.open_source.mem_nhds hp] with q hq using energy_inChart hg hχ hq hf

theorem laplace_energy (hg : SmoothMetric I₀ g) (hχ : χ ∈ maximalAtlas I₀ ∞ M)
    (hp : p ∈ χ.source) (hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ f) :
    hg.divergence (gradient I₀ g (fun q => g q (gradient I₀ g f q) (gradient I₀ g f q))) p =
      scalarLaplace (coefficients χ g)
        (gradientSquare (coefficients χ g) (f ∘ χ.symm)) (χ p) := by
  rw [laplace_inChart hg hχ hp (smooth_energy hg hf)]
  have he : (fun q => g q (gradient I₀ g f q) (gradient I₀ g f q)) ∘ χ.symm =ᶠ[𝓝 (χ p)]
      gradientSquare (coefficients χ g) (f ∘ χ.symm) := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hp)] with y hy
    obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
    rw [Function.comp_apply, χ.left_inv hq, energy_inChart hg hχ hq hf]
  have hd := he.fderiv (𝕜 := ℝ)
  rw [scalarLaplace, scalarLaplace, metricTrace, metricTrace, scalarHessian, scalarHessian,
    oneFormD, oneFormD, hd.eq_of_nhds, hd.fderiv_eq (𝕜 := ℝ)]

end Curvature.Bochner
