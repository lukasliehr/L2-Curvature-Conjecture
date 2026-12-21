import Curvature.Weighted.Elliptic.Data
import Curvature.Weighted.Elliptic.Comparison.Charts
import Curvature.DivCurl.Recovery.Sobolev.Pairing

/-!
# The scalar potential of a smooth second form

For `st:fd016-2:potential`, compare the complete chart array of
the covariant two-tensor with its metric length. Use the actual
tensor pairing for smoothness on the manifold.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.JacobiData
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} {hg : IsRiemannian I g}

theorem array_norm (k : BilinearField I M) {c : OpenPartialHomeomorph M X}
    (hc : c ∈ maximalAtlas I ∞ M) {x : X} (hx : x ∈ c.target) :
    ‖components c (Tensor.ofFormField k) x‖ = ‖WaveAtlas.array c k x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Bochner.sum_rank_two,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
  rw [WaveAtlas.array_apply]
  exact Tensor.inChart_ofFormField Initial.basis hc k Fin.elim0 ![i,j] hx

theorem potential_nonneg (hg : IsRiemannian I g) (k : BilinearField I M) (p : M) :
    0 ≤ potential hg k p := sq_nonneg _

variable [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {D : JacobiData M} (h : D.Member hg k)

namespace Member
include h

theorem potential_smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ (potential hg k) := by
  have ht := (Tensor.regularOn_ofFormField_iff Initial.basis).mpr h.regular
  unfold potential Initial.normSq
  simp only [Bochner.tensorNorm_sq]
  exact Tensor.smooth_metricPair hg.toSmoothMetric ht ht

theorem potential_chart (q : D.core.Index) {x : X} (hx : x ∈ (D.core.chart q).target) :
    potential hg k ((D.core.chart q).symm x) ≤ D.Λ^2 * ‖WaveAtlas.array (D.core.chart q) k x‖^2 := by
  have ht := (tensor_comparison_sq hg (D.core.atlas q) (h.comparison q)
    ((D.core.chart q).image_source_eq_target.symm.subset hx) (Tensor.ofFormField k)).2
  rw [array_norm k (D.core.atlas q) hx,zero_add] at ht
  exact ht

theorem potential_bound (p : M) : potential hg k p ≤ D.Λ^2 * D.K₀^2 := by
  obtain ⟨q,hq⟩ := mem_iUnion.mp (D.core.cover_all.symm.subset (mem_univ p))
  have hx := (D.core.chart q).map_source hq
  have hu := h.potential_chart q hx
  rw [(D.core.chart q).left_inv hq] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (h.value q _ hx) 2) (sq_nonneg _))

end Member
end Curvature.Weighted.Elliptic.JacobiData
