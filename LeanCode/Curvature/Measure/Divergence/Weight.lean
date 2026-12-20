import Curvature.Measure.ChartDensity.Metric
import Curvature.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Trace of the connection and the derivative of the volume density

Part 2, Lemma 10.54 (`st:geometry:divergence-lemma`), first step. Contract
metric compatibility against the inverse Gram matrix. Each of the two
summands is the same trace, also in indefinite signature.
-/

open Filter Module Set
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : E → Form E} {U : Set E} {x : E}

private def gramLinear (b : Basis ι ℝ E) : Form E →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B ↦ gram B b
    map_add' := by intro A B; ext i j; simp [gram_apply]
    map_smul' := by intro a B; ext i j; simp [gram_apply] }

omit [FiniteDimensional ℝ E] in
private theorem line_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (v : E) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hc : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have h : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 hc

namespace IsMetricOn

theorem density_smooth (hg : IsMetricOn g U) (b : OrthonormalBasis ι ℝ E) :
    ContDiffOn ℝ ∞ (metricDensity b ∘ g) U := by
  have hd : ContDiffOn ℝ ∞ (fun y ↦ (gram (g y) b.toBasis).det) U := by
    simp only [Matrix.det_apply', gram_apply]
    apply ContDiffOn.sum
    intro σ _
    apply contDiffOn_const.mul
    apply contDiffOn_prod
    intro i _
    exact (hg.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hn := fun y hy ↦ gram_det_ne_zero (hg.invertible y hy) b.toBasis
  exact (hd.abs hn).sqrt (fun y hy ↦ abs_ne_zero.mpr (hn y hy))

theorem gram_trace (hg : IsMetricOn g U) (hx : x ∈ U) (b : Basis ι ℝ E) (v : E) :
    ((gram (g x) b)⁻¹ * gram (fderiv ℝ g x v) b).trace =
      2 * traceL (christoffel g x v) := by
  rw [traceL_eq_sum _ b, Matrix.trace, two_mul]
  simp only [Matrix.diag_apply, Matrix.mul_apply, gram_apply, hg.compatible hx,
    mul_add, Finset.sum_add_distrib, hg.coord_inverse_gram hx b]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hg.inverse_gram_symm hx b k i]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hg.symm x hx (b k)]

/-- The trace of the Christoffel operator is the logarithmic derivative
of the positive density. The last identity is its coordinate quotient. -/
theorem christoffel_trace (hg : IsMetricOn g U) (hx : x ∈ U)
    (b : OrthonormalBasis ι ℝ E) (v : E) :
    traceL (christoffel g x v) = fderiv ℝ (Real.log ∘ metricDensity b ∘ g) x v ∧
    traceL (christoffel g x v) = fderiv ℝ (metricDensity b ∘ g) x v / metricDensity b (g x) := by
  let c := fun t : ℝ ↦ x + t • v
  have hc₀ : c 0 = x := by simp [c]
  have hG := line_derivative v
    ((hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp))
  have hA : HasDerivAt (fun t ↦ gram (g (c t)) b.toBasis)
      (gram (fderiv ℝ g x v) b.toBasis) 0 :=
    (gramLinear b.toBasis).hasFDerivAt.comp_hasDerivAt 0 hG
  have hdet := (hasDerivAt_log_abs_det hA (by
    rw [hc₀]
    exact gram_det_ne_zero (hg.invertible x hx) _)).2
  rw [hc₀, hg.gram_trace hx] at hdet
  have hlog : HasDerivAt ((Real.log ∘ metricDensity b ∘ g) ∘ c)
      (traceL (christoffel g x v)) 0 := by
    simpa only [Function.comp_def, metricDensity, Real.log_sqrt (abs_nonneg _),
      mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hdet.div_const 2
  have hJ := hg.density_smooth b
  have hpos := metricDensity_pos b (hg.invertible x hx)
  have hp : ∀ z ∈ U, (metricDensity b ∘ g) z ≠ 0 :=
    fun z hz ↦ (metricDensity_pos b (hg.invertible z hz)).ne'
  have hL := line_derivative v
    (((hJ.log hp).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp))
  have hJ' := line_derivative v
    ((hJ.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp))
  refine ⟨hlog.unique hL, ?_⟩
  have h := hJ'.log (by simpa using hpos.ne')
  simp only [zero_smul, add_zero] at h
  exact hlog.unique h

end IsMetricOn

theorem trace_smul_deriv {f : E → ℝ} {Y : E → E}
    (hf : DifferentiableAt ℝ f x) (hY : DifferentiableAt ℝ Y x) :
    traceL (fderiv ℝ (fun y ↦ f y • Y y) x) =
      f x * traceL (fderiv ℝ Y x) + fderiv ℝ f x (Y x) := by
  rw [fderiv_fun_smul hf hY, map_add, map_smul, smul_eq_mul]
  exact congrArg (_ + ·) (LinearMap.trace_smulRight (fderiv ℝ f x).toLinearMap (Y x))

/-- Divergence as the reciprocal density times the ordinary coordinate
divergence of the weighted vector. -/
theorem IsMetricOn.divergence_density (hg : IsMetricOn g U) (hx : x ∈ U)
    (b : OrthonormalBasis ι ℝ E) {Y : E → E} (hY : DifferentiableAt ℝ Y x) :
    traceL (fderiv ℝ Y x + christoffel g x (Y x)) * metricDensity b (g x) =
      traceL (fderiv ℝ (fun y ↦ metricDensity b (g y) • Y y) x) := by
  have hJ := ((hg.density_smooth b).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he := (div_eq_iff (metricDensity_pos b (hg.invertible x hx)).ne').mp
    (hg.christoffel_trace hx b (Y x)).2.symm
  erw [map_add, trace_smul_deriv (f := metricDensity b ∘ g) hJ hY, Function.comp_apply]
  rw [he]
  ring

end Curvature.Chart
