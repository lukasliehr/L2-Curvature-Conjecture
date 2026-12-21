import Curvature.Weighted.Elliptic.FilledInverse
import Curvature.Weighted.Elliptic.Critical.Weak
import Curvature.Weighted.Elliptic.Solution
import Curvature.Weighted.Elliptic.Arrays
import Curvature.Weighted.ExteriorCutoff.Product
import Curvature.Graph.WeakCoordinates

/-!
# The single outer truncation

For Step 3 of Theorem 16.25 (`sc:weighted-elliptic:scalar-critical`),
use the complement of the fixed end profile at scale L. The
localized field needs only H² locally. Its cutoff is a genuine
member of the weighted space even if the global norm was not finite.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

def outerCut (L : ℝ) (x : X) := 1 - χ (L⁻¹ • x)
def truncate (z : X → ℝ) (L : ℝ) (x : X) := outerCut L x * z x

variable {L : ℝ} {z : X → ℝ} {x : X}

theorem outerCut_smooth (L : ℝ) : ContDiff ℝ ∞ (outerCut L) :=
  contDiff_const.sub (Far.cutoff_smooth L)

theorem outerCut_bound (L : ℝ) (x : X) : ‖outerCut L x‖ ≤ 1 := by
  obtain ⟨hl,hu⟩ := cutoff.2.1 (L⁻¹ • x)
  rw [outerCut,Real.norm_of_nonneg (sub_nonneg.mpr hu)]
  exact sub_le_self _ hl

theorem outerCut_one (hL : 0 < L) (hx : ‖x‖ ≤ 5*L/4) : outerCut L x = 1 := by
  rw [outerCut,cutoff.2.2.1,sub_zero]
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hL]
  linarith

theorem outerCut_zero (hL : 0 < L) (hx : 2*L ≤ ‖x‖) : outerCut L x = 0 := by
  rw [outerCut,cutoff.2.2.2,sub_self]
  rw [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hL,mul_comm]
  exact hx

theorem truncate_eq (z : X → ℝ) (hL : 0 < L) (hx : x ∈ Metric.ball (0:X) L) :
    truncate z L x = z x := by
  rw [Metric.mem_ball,dist_zero_right] at hx
  rw [truncate,outerCut_one hL (by linarith : ‖x‖ ≤ 5*L/4),one_mul]

theorem truncate_mem (hL : 0 < L) (hz : LocalSobolev ⊤ 2 z) :
    MemWeighted ⊤ 2 (-1/2) (truncate z L) := by
  have hu : LocalSobolev ⊤ 2 (truncate z L) := hz.mul_smooth (outerCut_smooth L).contDiffOn
  have he : truncate z L =ᵐ[vol (exterior (2*L))] 0 := by
    filter_upwards [ae_restrict_mem (exterior (2*L)).isOpen.measurableSet] with x hx
    rw [truncate,outerCut_zero hL (le_of_lt (show 2*L < ‖x‖ from hx)),zero_mul,Pi.zero_apply]
  refine ⟨hu,weightedNorm_finite_iff.mpr fun α => ?_⟩
  let K := Metric.closedBall (0:X) (2*L)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hm := (hu.derivative_local α).smul_continuous (factor_smooth (-1/2) α.val).continuous.continuousOn
    K (subset_univ _) hk
  have hh : weightedPartial ⊤ (-1/2) α.val (truncate z L) =ᵐ[volume]
      K.indicator (weightedPartial ⊤ (-1/2) α.val (truncate z L)) := by
    have hd := hu.vanish le_top he (mem_indices.mp α.property)
    filter_upwards [(ae_restrict_iff' (exterior (2*L)).isOpen.measurableSet).mp hd] with x hx
    by_cases h : x ∈ K
    · exact (indicator_of_mem h _).symm
    · have h' : x ∈ (exterior (2*L) : Set X) := by
        change 2*L < ‖x‖
        simpa [K,Metric.mem_closedBall] using h
      rw [indicator_of_notMem h,weightedPartial,hx h',Pi.zero_apply,smul_zero]
  rw [vol_top,eLpNorm_congr_ae hh,eLpNorm_indicator_eq_eLpNorm_restrict hk.measurableSet]
  exact hm.2

end Curvature.Weighted.Elliptic
