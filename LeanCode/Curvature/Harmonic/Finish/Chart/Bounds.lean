import Curvature.Harmonic.Finish.Density
import Curvature.Harmonic.Finish.Coefficient.Gradient
import Curvature.Harmonic.ChartBounds.Ordered
import Curvature.Harmonic.MetricChange.Basic
import Curvature.Harmonic.Margin

/-!
# Locating the metric ball and checking the chart bounds

For `st:fd019-3:finish-chart`, the original chart has enough margin to
contain the requested metric ball. In the new coordinates the two
pointwise inequalities and the ordered Hessian estimate all follow
from the same smallness threshold.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish

open Extension.Ball.Density (D₂)
open MetricChange (targetSize)

def threshold (ε : ℝ) : ℝ :=
  min (min (1 - Real.exp (-ε)) (Real.exp ε - 1)) (ε / Real.sqrt (5/2))

theorem threshold_pos {ε : ℝ} (hε : 0 < ε) : 0 < threshold ε :=
  lt_min (lt_min (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))) (by positivity)

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {x : OpenPartialHomeomorph M X}
    {p : M} {ε : ℝ}

include hg in
/-- The essential supremum of the smooth field bounds every quadratic
form on the chart target. -/
private theorem metric_bounds (hx : x ∈ maximalAtlas I ∞ M) {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : eLpNorm (metricMatrix x g - 1) ⊤ (volume.restrict x.target) ≤ ENNReal.ofReal δ)
    (y : X) (hy : y ∈ x.target) (v : X) :
    (1-δ) * ‖v‖^2 ≤ Atlas.coefficients x g y v v ∧
      Atlas.coefficients x g y v v ≤ (1+δ) * ‖v‖^2 := by
  have hc : ContinuousOn (metricMatrix x g - 1) x.target :=
    (smooth_metricMatrix hg hx).continuousOn.sub continuousOn_const
  have hp := continuous_bound x.open_target hc hδ hb hy
  rw [← metric_quadratic]
  exact close_bounds (G := metricMatrix x g y) hp v

theorem ball_subset_three [T2Space M] (hx : x ∈ maximalAtlas I ∞ M)
    (hp : p ∈ x.source) (hx₀ : x p = 0) (ht : x.target = ball 0 4)
    (hb : beta (metricMatrix x g) ≤ ENNReal.ofReal (1/6)) :
    hg.spatialBall p (5/2) ⊆ x.symm '' ball 0 3 := by
  have hsup : eLpNorm (metricMatrix x g - 1) ⊤ (volume.restrict x.target) ≤
      ENNReal.ofReal (1/6) := by
    rw [ht]
    exact (le_add_left le_rfl).trans hb
  have hcomp : Comparison g x (6/5) := by
    intro y hy v
    obtain ⟨hl,hu⟩ := metric_bounds hg hx (by norm_num) hsup y hy v
    exact ⟨(mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩
  have h := buffer_ball hg hx (by norm_num : (0:ℝ) < 6/5) hcomp ht
    (y := 0) (mem_ball_self (by norm_num)) (σ := 3) (by norm_num)
  rw [show x.symm 0 = p by rw [← hx₀,x.left_inv hp]] at h
  have hr : (5:ℝ)/2 ≤ 3 / Real.sqrt (6/5) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  exact fun _ hq => h (lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hr))

theorem harmonic_of_size (hx : x ∈ maximalAtlas I ∞ M)
    (hε : ε ∈ Ioc (0:ℝ) LimitNotation.ε₁) (hs : x.source = hg.spatialBall p (5/2))
    (hc : x p = 0) (hh : HarmonicCoordinates hg x)
    (hb : targetSize x.target (metricMatrix x g - 1) ≤ ENNReal.ofReal (threshold ε)) :
    IsHarmonicChart hg p (5/2) ε x := by
  have hsup : eLpNorm (metricMatrix x g - 1) ⊤ (volume.restrict x.target) ≤
      ENNReal.ofReal (threshold ε) := (le_add_right le_rfl).trans hb
  have hH : hessianNorm x g ≤ ENNReal.ofReal (threshold ε) := by
    have h₂ : eLpNorm (D₂ (metricMatrix x g - 1)) 2 (volume.restrict x.target) ≤
        ENNReal.ofReal (threshold ε) := (le_add_left (le_add_left le_rfl)).trans hb
    rw [D₂_sub_one] at h₂
    refine le_trans (le_of_eq (eLpNorm_congr_norm_ae ?_)) h₂
    filter_upwards [ae_restrict_mem x.open_target.measurableSet] with y hy
    rw [norm_D₂_metricMatrix hg hx hy,hessianSize,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have he := hε.2.trans_lt (LimitNotation.ε₁_le.trans_lt (by norm_num : (1:ℝ)/20 < 1/10))
  refine ⟨by norm_num,⟨hε.1,he⟩,hx,hs,hc,hh,?_,hH.trans_lt ENNReal.ofReal_lt_top,?_⟩
  · intro y hy v
    obtain ⟨hl,hu⟩ := metric_bounds hg hx (threshold_pos hε.1).le hsup y hy v
    have h₁ : threshold ε ≤ 1 - Real.exp (-ε) := (min_le_left _ _).trans (min_le_left _ _)
    have h₂ : threshold ε ≤ Real.exp ε - 1 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  · refine (mul_le_mul_right hH _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_comm]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))

end Curvature.Harmonic.Finish
