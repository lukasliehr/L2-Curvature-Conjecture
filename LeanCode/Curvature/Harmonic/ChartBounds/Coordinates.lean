import Curvature.Harmonic.TensorComparison
import Curvature.Harmonic.WeakMetric

/-!
# Ricci components in a sampled chart

The pointwise estimate for `st:fd019-2:chart-bounds` compares the actual
coordinate Ricci expression with the intrinsic two-tensor. The two
ordered component indices give exactly the Frobenius norm.
-/

open Filter MeasureTheory Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic

open Atlas Chart
open RicciCoordinates (Metric₂ Mat)

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {Λ : ℝ}

private def matrixOfForm : Form X →L[ℝ] Mat 3 := LinearMap.toContinuousLinearMap {
    toFun A := Matrix.of fun i j => A (Sobolev.axis i) (Sobolev.axis j)
    map_add' _ _ := by ext; rfl
    map_smul' _ _ := by ext; rfl }

theorem smooth_metricMatrix (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (metricMatrix χ g) χ.target := by
  exact matrixOfForm.contDiff.comp_contDiffOn (hg.chart_metric hχ).smooth

theorem metricMatrix_two (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M) :
    Metric₂ (metricMatrix χ g) χ.target := by
  have hm := coordinate_metric hg hχ
  refine ⟨χ.open_target, (smooth_metricMatrix hg hχ).of_le ?_, fun _ => hm.symm,
    fun _ hy => (hm.pos _ hy).det_pos.ne'⟩
  simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2

omit [IsManifold I ∞ M] in
theorem field_metricMatrix (χ : OpenPartialHomeomorph M X) (g : BilinearField I M) :
    RicciCoordinates.field (metricMatrix χ g) = coefficients χ g := by
  funext y
  apply ContinuousLinearMap.toBilinForm_injective
  apply (LinearMap.BilinForm.toMatrix (RicciCoordinates.basis 3)).injective
  exact (RicciCoordinates.gram_form _).trans (gram_metricMatrix χ g y).symm

theorem metricMatrix_ricci (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    {y : X} (hy : y ∈ χ.target) (i j : Fin 3) :
    RicciCoordinates.ricci (metricMatrix χ g) y i j =
      Chart.ricci (coefficients χ g) y (Sobolev.axis i) (Sobolev.axis j) := by
  rw [RicciCoordinates.ricci_chart (metricMatrix_two hg hχ) (smooth_metricMatrix hg hχ) hy,
    field_metricMatrix]
  rfl

theorem ricci_matrix_sq (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hΛ : 1 ≤ Λ) (hc : Comparison g χ Λ) (hp : p ∈ χ.source) :
    ‖RicciCoordinates.ricci (metricMatrix χ g) (χ p)‖ ^ 2 ≤
      Λ ^ 2 * hg.tensorNorm (ricci hg p) ^ 2 := by
  let b := coordinateBasis hχ hp (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let A : EuclideanSpace ℝ (Tensor.Index (Fin 3) 0 2) :=
    WithLp.toLp 2 (Tensor.components b 0 2 (ricci hg p))
  have hh : ‖A‖ ^ 2 = ‖RicciCoordinates.ricci (metricMatrix χ g) (χ p)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_subsingleton _ Fin.elim0,
      ← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type, frobenius_norm_sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change Tensor.components b 0 2 (ricci hg p) (Fin.elim0, (finTwoArrowEquiv _).symm (i,j)) ^ 2 = _
    rw [Tensor.components_eq_evaluate, ricci_apply, ricci_inChart hg hχ hp,
      metricMatrix_ricci hg hχ (χ.map_source hp)]
    simp only [Function.comp_apply, b, coordinateBasis_apply, ContinuousLinearEquiv.apply_symm_apply]
    have he := (finTwoArrowEquiv (Fin 3)).apply_symm_apply (i,j)
    change ((finTwoArrowEquiv (Fin 3)).symm (i,j) 0, (finTwoArrowEquiv (Fin 3)).symm (i,j) 1) = _ at he
    rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]
    simp [Sobolev.axis]
  have h := (tensor_comparison_sq hg hχ hΛ hc hp (ricci hg p)).1
  change Λ⁻¹ ^ 2 * ‖A‖ ^ 2 ≤ _ at h
  rw [inv_pow, hh] at h
  exact (inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hΛ) 2)).mp h

end Curvature.Harmonic
