import Curvature.ClassicalLapse.InitialCharts.Derivatives
import Curvature.Harmonic.LimitNotation.Charts
import Curvature.WaveAtlas.Atlas.Bounds

/-!
# The prescribed end in unit coordinates

The new chart is exactly the original chart divided by R.
Both covariant slots contribute one factor of R and each
additional derivative contributes one more.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix)
open Extension.Classical (entries MemW MatArray)
open Green (Comparison)
open Sobolev (classicalGradient directional axis)
open Weighted (exterior Region vol derivative JetIndex)
local notation "I" => 𝓘(ℝ,X)
variable {D : MaximalData}
open Harmonic.LimitNotation
namespace InitialCharts

theorem metric_smooth {χ : OpenPartialHomeomorph D.M X} (hχ : χ ∈ maximalAtlas I ∞ D.M) :
    ContDiffOn ℝ ∞ (chartArray χ D.g) χ.target :=
  (contDiffOn_piLp 2).mpr fun j =>
    (((D.metric.chart_metric hχ).smooth.clm_apply (contDiffOn_const (c := axis j.1))).clm_apply
      (contDiffOn_const (c := axis j.2)))

theorem second_smooth {χ : OpenPartialHomeomorph D.M X} (hχ : χ ∈ maximalAtlas I ∞ D.M) :
    ContDiffOn ℝ ∞ (chartArray χ D.k) χ.target :=
  WaveAtlas.array_smooth hχ D.regular

theorem first_smooth {χ : OpenPartialHomeomorph D.M X} (hχ : χ ∈ maximalAtlas I ∞ D.M) :
    ContDiffOn ℝ ∞ (classicalGradient (chartArray χ D.g)) χ.target :=
  (contDiffOn_piLp 2).mpr fun _ =>
    ((metric_smooth (D := D) hχ).fderiv_of_isOpen χ.open_target (by simp)).clm_apply contDiffOn_const

end InitialCharts
namespace EndData
variable (H : EndData D)

def endChart := rescaledChart H.Φ H.pos

theorem end_atlas : H.endChart ∈ maximalAtlas I ∞ D.M :=
  rescaledChart_atlas H.pos H.atlas

theorem end_source : H.endChart.source = H.Φ.source :=
  rescaledChart_source H.pos H.Φ

theorem end_eq (x : D.M) : H.endChart x = H.R⁻¹ • H.Φ x := rfl

theorem end_target : H.endChart.target = (exterior 1 : Set X) := by
  rw [endChart,rescaledChart_target,H.target]
  ext x
  change H.R < ‖H.R • x‖ ↔ 1 < ‖x‖
  rw [norm_smul,Real.norm_of_nonneg H.pos.le]
  simpa only [mul_one] using
    (show H.R * 1 < H.R * ‖x‖ ↔ 1 < ‖x‖ from mul_lt_mul_iff_right₀ H.pos)

theorem end_closed : IsClosed (Green.closedTail H.endChart 2) := by
  have he : Green.closedTail H.endChart 2 = Green.closedTail H.Φ (2*H.R) := by
    ext x
    change x ∈ H.endChart.source ∧ 2 ≤ ‖H.endChart x‖ ↔
      x ∈ H.Φ.source ∧ 2*H.R ≤ ‖H.Φ x‖
    rw [H.end_source,H.end_eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr H.pos.le),
      ← div_eq_inv_mul,le_div_iff₀ H.pos]
  rw [he]
  exact (H.caps (by linarith [H.pos] : H.R < 2*H.R)).2.2.1

theorem end_tail (p : D.M) (h : p ∈ Green.endTail H.Φ (2*H.R)) :
    p ∈ H.endChart.source ∧ H.endChart p ∈ exterior 2 := by
  rw [H.end_source]
  refine ⟨h.1,?_⟩
  change 2 < ‖H.endChart p‖
  rw [H.end_eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr H.pos.le),← div_eq_inv_mul,
    lt_div_iff₀ H.pos]
  exact h.2

theorem end_coefficients (k : BilinearField I D.M) {z : X} (hz : z ∈ H.endChart.target)
    (u v : X) :
    Curvature.Atlas.coefficients H.endChart k z u v =
      H.R^2 * Curvature.Atlas.coefficients H.Φ k (H.R • z) u v := by
  have he := rescaled_coefficients H.pos H.atlas ((H.R^2) • k) hz
  rw [inv_smul_smul₀ (pow_ne_zero _ H.pos.ne')] at he
  rw [endChart,he]
  rfl

theorem end_comparison :
    Comparison D.g H.endChart H.endChart.source (H.R^2 * H.Λ) := by
  have hr : 1 ≤ H.R^2 := one_le_pow₀ H.radius
  have hL : H.Λ ≤ H.R^2 * H.Λ := le_mul_of_one_le_left H.comparison.positive.le hr
  refine ⟨Subset.rfl,H.one.trans hL,?_⟩
  rw [H.endChart.image_source_eq_target]
  intro z hz v
  rw [H.end_coefficients _ hz]
  have hm : H.R • z ∈ H.Φ.target := hz.2
  obtain ⟨hl,hu⟩ := H.comparison.bound _ (H.Φ.image_source_eq_target.symm.le hm) v
  refine ⟨?_,by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)⟩
  exact (mul_le_mul_of_nonneg_right (inv_anti₀ H.comparison.positive hL) (sq_nonneg _)).trans (hl.trans
      (le_mul_of_one_le_left ((mul_nonneg (inv_nonneg.mpr H.comparison.positive.le)
        (sq_nonneg _)).trans hl) hr))

theorem end_array (k : BilinearField I D.M) {z : X} (hz : z ∈ H.endChart.target) :
    chartArray H.endChart k z = H.R^2 • chartArray H.Φ k (H.R • z) :=
  PiLp.ext fun i => H.end_coefficients k hz (axis i.1) (axis i.2)

theorem maps : MapsTo (fun z : X => H.R • z) (exterior 2) (exterior H.R) := by
  intro z hz
  have ht := H.end_target.symm.le (show z ∈ exterior 1 from
    lt_trans (by norm_num : (1:ℝ) < 2) hz)
  exact H.target.le ht.2

theorem smaller {z : X} (hz : z ∈ exterior 2) : z ∈ H.endChart.target :=
  H.end_target.symm.le (show z ∈ exterior 1 from lt_trans (by norm_num : (1:ℝ) < 2) hz)

theorem end_first (q : ℕ) :
    MemW (exterior 2) q 2 (classicalGradient (chartArray H.endChart D.g)) := by
  have hs : ContDiffOn ℝ ∞ (chartArray H.Φ D.g) (exterior H.R) := by
    rw [← H.target]; exact InitialCharts.metric_smooth H.atlas
  have hf : ContDiffOn ℝ ∞ (classicalGradient (chartArray H.Φ D.g)) (exterior H.R) := by
    rw [← H.target]; exact InitialCharts.first_smooth H.atlas
  exact InitialCharts.scaled_mem H.pos hf H.maps (c := H.R^2*H.R) (fun _ hx =>
    InitialCharts.scaled_gradient hs H.maps
      (fun _ hy => H.end_array D.g (H.smaller hy)) hx) (H.initial_g q)

theorem end_second (q : ℕ) :
    MemW (exterior 2) q 2 (chartArray H.endChart D.k) := by
  have hf : ContDiffOn ℝ ∞ (chartArray H.Φ D.k) (exterior H.R) := by
    rw [← H.target]; exact InitialCharts.second_smooth H.atlas
  exact InitialCharts.scaled_mem H.pos hf H.maps (c := H.R^2)
    (fun _ hy => H.end_array D.k (H.smaller hy)) (H.initial_k q)

end EndData
end Curvature.ClassicalLapse
