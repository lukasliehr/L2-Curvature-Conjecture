import Curvature.Weighted.Elliptic.Recovery.Coefficient
import Curvature.Weighted.Elliptic.Recovery.Size

/-!
# The scalar forcing in flat L²

For `sc:weighted-elliptic:local-recovery`, use the density bound and
the pointwise potential bound on the same compact set. There is no
derivative of the potential in this estimate.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix Matrix.Norms.Frobenius
open scoped Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic

open RicciCoordinates (Mat density)
open Sobolev (classicalGradient)

namespace Recovery
open Geometric (WeakSolution forcing)
variable {U V : Region} {K : Set X} {g : X → Mat 3} {Z f u : X → ℝ} {Λ M₁ M₀ : ℝ}

theorem forcing_bound (hw : WeakSolution U g Z f u) (hz : ContDiffOn ℝ ∞ Z U)
    (hs : K ⊆ U) (hk : IsCompact K) (hΛ : 1 ≤ Λ)
    (hc : Buffer.Comparable g K Λ) (hZ : ∀ x ∈ K, |Z x| ≤ M₀) :
    eLpNorm (forcing g Z f u) 2 (volume.restrict K) ≤
      ENNReal.ofReal (Λ^2) * (ENNReal.ofReal M₀ * size U 1 K u +
        eLpNorm f 2 (volume.restrict K)) := by
  let μ := volume.restrict K
  let a := fun x => Z x * u x
  have ha : MemLp a 2 μ := hw.regular.localL2.smul_continuous hz.continuousOn _ hs hk
  have hf : MemLp f 2 μ := hw.source _ hs hk
  have h₁ : ∀ᵐ x ∂μ, ‖a x‖ ≤ M₀ * ‖u x‖ := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    dsimp only [a]
    rw [norm_mul,Real.norm_eq_abs (Z x)]
    exact mul_le_mul_of_nonneg_right (hZ x hx) (norm_nonneg _)
  have h₂ : ∀ᵐ x ∂μ, ‖forcing g Z f u x‖ ≤ Λ^2 * ‖(a-f) x‖ := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    rw [forcing,norm_mul,Real.norm_of_nonneg (hw.metric.one.density_pos (hs hx)).le]
    exact mul_le_mul_of_nonneg_right
      (density_bound hw.metric (hs hx) hΛ (hc x hx)).2 (norm_nonneg _)
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h₂ 2).trans (mul_le_mul_right
    ((eLpNorm_sub_le ha.1 hf.1 (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add
      ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul h₁ 2).trans
        (mul_le_mul_right (value_le U K u) _)) le_rfl)) _)

end Recovery
end Curvature.Weighted.Elliptic
