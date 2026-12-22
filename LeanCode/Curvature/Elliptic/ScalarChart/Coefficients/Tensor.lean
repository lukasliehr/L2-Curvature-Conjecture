import Curvature.Elliptic.ScalarChart.Coefficients.Frame
import Curvature.Elliptic.ScalarChart.Laplacian
import Curvature.Measure.MetricWeights

/-!
# Tensor arrays of fixed rank on a chart leaf

Part 7, `st:fd038-2:coefficients`. The leaf length of an array with `r` upper and `t` lower
slots is the length of its components in any orthonormal frame, and agrees with the metric
norm of the tensor having these Cartesian components. The quadratic bounds cost a factor
`2^{1/2}` for each slot.
-/

open Set Matrix Manifold
open scoped ContDiff Matrix.Norms.Frobenius RealInnerProductSpace Manifold
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open Initial.ForcedStrip (AmbientTensor Slot)
open Initial.ForcedStrip.Norms (length length_nonneg length_sq change)
open Initial.Local (ambient)

local notation "I" => 𝓘(ℝ,Point)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {g : Field Mat} {E : Mat} {r t : ℕ}

/-- The tensor with the given Cartesian components. -/
def tensor (f : AmbientTensor r t) : Tensor Point r t :=
  (Tensor.components (b₃).toBasis r t).symm f.ofLp

theorem weights_matrix (g : Field Mat) (x : Point) : MetricWeights.matrix (ambient g) x = g x :=
  RicciCoordinates.gram_form (g x)

namespace Metric
variable (hg : Metric g) (x : Point)
include hg

theorem comparable : MetricWeights.Comparable (ambient g) 2 := by
  intro x v
  rw [← MetricWeights.quadratic, weights_matrix, ← one_div]
  exact hg.bounds x v

private def lower : Point ≃ₗ[ℝ] Module.Dual ℝ Point := hg.riemannian.flat x

private theorem tensor_sq (T : Tensor Point r t) :
    hg.riemannian.tensorNorm (p := x) T ^ 2 = Tensor.metricPair (hg.lower x) r t T T :=
  Bochner.tensorNorm_sq hg.riemannian (p := x) T

private theorem lower_matrix :
    (Matrix.of fun i j => hg.lower x ((b₃).toBasis i) ((b₃).toBasis j)) = g x := by
  rw [← weights_matrix g x]
  ext i j
  rw [MetricWeights.matrix, Chart.gram_apply]
  rfl

/-- The metric tensor norm in Cartesian components. -/
theorem tensor_length (f : AmbientTensor r t) :
    hg.riemannian.tensorNorm (p := x) (tensor f) = length (g x) f := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (length_nonneg _ _)).mp
  have hc : Tensor.components (b₃).toBasis r t (tensor f) = f.ofLp :=
    LinearEquiv.apply_symm_apply _ _
  have he := Tensor.metricPair_components (b₃).toBasis (hg.lower x) (hg.riemannian.symm x)
    (tensor f) (tensor f)
  simp only [hg.lower_matrix x, hc] at he
  refine (hg.tensor_sq x (tensor f)).trans ?_
  rw [he, length_sq (hg.positive x)]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Initial.ForcedStrip.Norms.matrix_apply]
  ring

/-- A factor `2^{1/2}` for each slot. -/
theorem length_bounds (f : AmbientTensor r t) :
    (2:ℝ) ^ (-((↑(r+t) : ℝ)/2)) * ‖f‖ ≤ length (g x) f ∧
    length (g x) f ≤ (2:ℝ) ^ ((↑(r+t) : ℝ)/2) * ‖f‖ := by
  have h := MetricWeights.pointwise hg.riemannian one_le_two hg.comparable x
    (fun _ : Unit => tensor f)
  have hc : MetricWeights.cartesian (fun _ : Unit => tensor f) = ‖f‖ := by
    rw [MetricWeights.cartesian, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _), tensor,
      LinearEquiv.apply_symm_apply]
  have hl : MetricWeights.length hg.riemannian x (fun _ : Unit => tensor f) = length (g x) f := by
    rw [MetricWeights.length, Fintype.sum_unique, hg.tensor_length x f,
      Real.sqrt_sq (length_nonneg _ _)]
  rwa [hc, hl] at h

/-- The components in an orthonormal frame, with `E⁻¹` acting on the upper slots and `Eᵀ`
on the lower slots, have the leaf length as Euclidean length. -/
theorem frame_components (hE : Eᵀ * g x * E = 1) (f : AmbientTensor r t) :
    ‖change E⁻¹ Eᵀ f‖ = length (g x) f := by
  apply (sq_eq_sq₀ (norm_nonneg _) (length_nonneg _ _)).mp
  have hi := frame_inverse hE
  have h₁ : (E⁻¹)ᵀ * E⁻¹ = g x := by
    rw [transpose_nonsing_inv, ← Matrix.mul_inv_rev, hi, nonsing_inv_nonsing_inv _ (hg.unit_det x)]
  have h₂ : (Eᵀ)ᵀ * Eᵀ = (g x)⁻¹ := by rw [transpose_transpose, hi]
  have he : (Initial.ForcedStrip.Norms.matrix r t E⁻¹ Eᵀ)ᵀ *
      Initial.ForcedStrip.Norms.matrix r t E⁻¹ Eᵀ =
      Initial.ForcedStrip.Norms.matrix r t (g x) (g x)⁻¹ := by
    rw [Initial.ForcedStrip.Norms.matrix_transpose, ← Initial.ForcedStrip.Norms.matrix_mul, h₁, h₂]
  rw [length_sq (hg.positive x), ← he, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  rfl

end Metric

end Curvature.Elliptic.ScalarChart
