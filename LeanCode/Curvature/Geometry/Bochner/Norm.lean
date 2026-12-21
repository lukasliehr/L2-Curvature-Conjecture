import Curvature.Geometry.Bochner.Tensor
import Curvature.Geometry.Clock
import Curvature.Tensor.MetricField
import Curvature.Tensor.Vector.Pairing

/-!
# Metric pairings of scalar derivatives

The Hessian contraction uses two copies of the inverse metric. For a
one-form the same pairing can be evaluated on the gradient. This identifies
both squared lengths in `st:geometry:bochner-lemma` with the tensor norms.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Bochner
open Atlas Chart

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M} {f u : M → ℝ}
    {g : BilinearField 𝓘(ℝ, E) M} [Fintype ι] [DecidableEq ι]

local notation "I" => 𝓘(ℝ, E)

theorem tensorNorm_sq (hg : IsRiemannian I g) {r s : ℕ} (T : Tensor (TangentSpace I p) r s) :
    hg.tensorNorm T ^ 2 = Tensor.metricPair (hg.flat p) r s T T := by
  apply Real.sq_sqrt
  by_cases h : T = 0
  · simp [h]
  exact (hg.tensorPair_positive h).le

theorem df_apply (hg : SmoothMetric I g) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (b : Basis ι ℝ E) (v : TangentSpace I p) :
    Tensor.oneFormEquiv _ (dfTensor b hg f p) v = mvfderiv I f p v := by
  classical
  letI := tangent_finite I p
  let X : TangentField E M := Function.update (fun _ => 0) p v
  have he : X p = v := Function.update_self _ _ _
  rw [← he, ← Tensor.insert_oneForm, dfTensor, Tensor.covariantDerivative_insert]
  change Tensor.scalarEquiv _ (Tensor.covAlong b hg X (Tensor.scalar E f) p) = _
  rw [Tensor.covAlong_scalar hg b X isOpen_univ (mem_univ p) hf.contMDiffOn,
    Tensor.scalar, LinearEquiv.apply_symm_apply]
  rfl

theorem df_pair (hg : SmoothMetric I g) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (b : Basis ι ℝ E) (p : M) :
    Tensor.metricPair (hg.flat p) 0 1 (dfTensor b hg f p) (dfTensor b hg u p) =
      mvfderiv I u p (gradient I g f p) := by
  have he : Tensor.oneFormEquiv _ (dfTensor b hg u p) = hg.flat p (gradient I g u p) := by
    ext v
    rw [df_apply hg hu, hg.flat_apply, hg.gradient_pairing]
  rw [Tensor.metricPair_oneForm, he, LinearEquiv.symm_apply_apply, df_apply hg hf,
    ← hg.gradient_pairing, hg.symm, hg.gradient_pairing]

theorem df_norm (hg : IsRiemannian I g) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (b : Basis ι ℝ E) (p : M) :
    hg.tensorNorm (dfTensor b hg.toSmoothMetric f p) ^ 2 =
      g p (gradient I g f p) (gradient I g f p) := by
  rw [tensorNorm_sq, df_pair hg.toSmoothMetric hf hf, hg.gradient_pairing]

omit [DecidableEq ι] in
theorem sum_rank_two (F : Tensor.Index ι 0 2 → ℝ) :
    ∑ i, F i = ∑ i, ∑ j, F (Fin.elim0, ![i,j]) := by
  rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ Fin.elim0,
    ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (finTwoArrowEquiv ι).symm (i,j) = ![i,j] := by
    apply (finTwoArrowEquiv ι).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h]

theorem hessian_norm (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (b : Basis ι ℝ E) :
    hg.tensorNorm (Tensor.hessian b hg.toSmoothMetric f p) ^ 2 =
      formSquare (coefficients χ g) (χ p) b
        (scalarHessian (coefficients χ g) (f ∘ χ.symm) (χ p)) := by
  rw [tensorNorm_sq, Tensor.metricPair_components (coordinateBasis hχ hp b) (hg.flat p) (hg.symm p)]
  simp only [sum_rank_two, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.prod_univ_two,
    hg.gram_in_chart hχ hp, ← Tensor.inChart_apply b hχ hp,
    hessian_inChart hg.toSmoothMetric hχ hf b _ (χ.map_source hp), formSquare,
    (hg.chart_metric hχ).cometric_sum (χ.map_source hp) b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end Curvature.Bochner
