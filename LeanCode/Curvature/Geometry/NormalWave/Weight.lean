import Curvature.Measure.Divergence.Weight

/-!
# Coordinate divergence in a general basis

For the wave formula in `st:geometry:wave-lemma`, the product norm
need not arise from an inner product. Use the same determinant
derivative as in the orthonormal version, retaining the chosen
basis throughout.
-/

open Filter Module Set
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : E → Form E} {U : Set E} {x : E}

def basisDensity (b : Basis ι ℝ E) (B : Form E) : ℝ := Real.sqrt |(gram B b).det|

theorem basisDensity_pos (b : Basis ι ℝ E) {B : Form E} (h : B.IsInvertible) :
    0 < basisDensity b B := Real.sqrt_pos.2 (abs_pos.2 (gram_det_ne_zero h b))

private def basisGramLinear (b : Basis ι ℝ E) : Form E →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B ↦ gram B b
    map_add' := by intro A B; ext i j; simp [gram_apply]
    map_smul' := by intro a B; ext i j; simp [gram_apply] }

omit [FiniteDimensional ℝ E] in
private theorem basis_line_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (v : E) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hc : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have h : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 hc

namespace IsMetricOn

theorem basisDensity_smooth (hg : IsMetricOn g U) (b : Basis ι ℝ E) :
    ContDiffOn ℝ ∞ (basisDensity b ∘ g) U := by
  have hd : ContDiffOn ℝ ∞ (fun y ↦ (gram (g y) b).det) U := by
    simp only [Matrix.det_apply', gram_apply]
    apply ContDiffOn.sum
    intro σ _
    apply contDiffOn_const.mul
    apply contDiffOn_prod
    intro i _
    exact (hg.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hn := fun y hy ↦ gram_det_ne_zero (hg.invertible y hy) b
  exact (hd.abs hn).sqrt (fun y hy ↦ abs_ne_zero.mpr (hn y hy))

private theorem basis_gram_trace (hg : IsMetricOn g U) (hx : x ∈ U) (b : Basis ι ℝ E) (v : E) :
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

private theorem weight_deriv (hg : IsMetricOn g U) (hx : x ∈ U) (b : Basis ι ℝ E) (v : E) :
    traceL (christoffel g x v) = fderiv ℝ (basisDensity b ∘ g) x v / basisDensity b (g x) := by
  let c := fun t : ℝ ↦ x + t • v
  have hc₀ : c 0 = x := by simp [c]
  have hG := basis_line_derivative v
    ((hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp))
  have hA : HasDerivAt (fun t ↦ gram (g (c t)) b)
      (gram (fderiv ℝ g x v) b) 0 :=
    (basisGramLinear b).hasFDerivAt.comp_hasDerivAt 0 hG
  have hdet := (hasDerivAt_log_abs_det hA (by
    rw [hc₀]
    exact gram_det_ne_zero (hg.invertible x hx) _)).2
  rw [hc₀, hg.basis_gram_trace hx] at hdet
  have hlog : HasDerivAt ((Real.log ∘ basisDensity b ∘ g) ∘ c)
      (traceL (christoffel g x v)) 0 := by
    simpa only [Function.comp_def, basisDensity, Real.log_sqrt (abs_nonneg _),
      mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hdet.div_const 2
  have hJ := hg.basisDensity_smooth b
  have hpos := basisDensity_pos b (hg.invertible x hx)
  have hJ' := basis_line_derivative v
    ((hJ.contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp))
  have h := hJ'.log (by simpa using hpos.ne')
  simp only [zero_smul, add_zero] at h
  exact hlog.unique h

end IsMetricOn

private theorem basis_trace_smul_deriv {f : E → ℝ} {Y : E → E}
    (hf : DifferentiableAt ℝ f x) (hY : DifferentiableAt ℝ Y x) :
    traceL (fderiv ℝ (fun y ↦ f y • Y y) x) =
      f x * traceL (fderiv ℝ Y x) + fderiv ℝ f x (Y x) := by
  rw [fderiv_fun_smul hf hY, map_add, map_smul, smul_eq_mul]
  exact congrArg (_ + ·) (LinearMap.trace_smulRight (fderiv ℝ f x).toLinearMap (Y x))

/-- Divergence as the reciprocal density times the ordinary coordinate
divergence of the weighted vector. -/
theorem IsMetricOn.divergence_basis (hg : IsMetricOn g U) (hx : x ∈ U)
    (b : Basis ι ℝ E) {Y : E → E} (hY : DifferentiableAt ℝ Y x) :
    traceL (fderiv ℝ Y x + christoffel g x (Y x)) * basisDensity b (g x) =
      traceL (fderiv ℝ (fun y ↦ basisDensity b (g y) • Y y) x) := by
  have hJ := ((hg.basisDensity_smooth b).contDiffAt (hg.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he := (div_eq_iff (basisDensity_pos b (hg.invertible x hx)).ne').mp
    (hg.weight_deriv hx b (Y x)).symm
  erw [map_add, basis_trace_smul_deriv (f := basisDensity b ∘ g) hJ hY, Function.comp_apply]
  rw [he]
  ring

end Curvature.Chart
