import Curvature.Sequence.CoverChart
import Curvature.Measure.NormalizedData
import Curvature.Measure.Coarea.Background.Extension

/-!
# Density and metric dual on a cover chart

For `st:fd189-1:chart-density` work with the unscaled metric. The
density contains the physical volume factor r³ and the covector
bound contains one factor of r. A Borel function on the patch is
extended by zero before using the completed volume.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix
noncomputable section

namespace Curvature.Sequence.CoverChart

open Harmonic (X metricMatrix volumeMeasure)

local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {p : M} {r : ℝ} (c : CoverChart hg p r)

def density (x : X) : ℝ := √(metricMatrix c.y g x).det

theorem density_bounds {x : X} (hx : x ∈ ball 0 24) :
    lower * r^3 ≤ c.density x ∧ c.density x ≤ upper * r^3 := by
  have hr := c.radius.1
  have hm := Real.sqrt_pos.mpr (sub_pos.mpr delta_lt)
  have he : √(1-δ) ≤ scale := Real.sqrt_le_sqrt (by linarith [delta_pos])
  have hh := (metric_density hg c.chart (c.target (ball_subset_closedBall hx))
    (mul_pos hr hm) (mul_le_mul_of_nonneg_left he hr.le) (c.metric hx)).1
  have hp (t : ℝ) (ht : 0 ≤ t) : (√t)^3 = t^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ht]
    norm_num
  rw [scale,mul_pow,mul_pow,hp _ (sub_nonneg.mpr delta_lt.le),
    hp _ (add_nonneg zero_le_one delta_pos.le),mul_comm (r^3),mul_comm (r^3)] at hh
  exact hh

theorem covector_bound {x : X} (hx : x ∈ ball 0 24) (η : X) :
    ‖η‖ ≤ r * scale * √(η.ofLp ⬝ᵥ (metricMatrix c.y g x)⁻¹ *ᵥ η.ofLp) := by
  have hr := c.radius.1
  have hm := Real.sqrt_pos.mpr (sub_pos.mpr delta_lt)
  have he : √(1-δ) ≤ scale := Real.sqrt_le_sqrt (by linarith [delta_pos])
  have hh := (metric_density hg c.chart (c.target (ball_subset_closedBall hx))
    (mul_pos hr hm) (mul_le_mul_of_nonneg_left he hr.le) (c.metric hx)).2.2 η
  exact (inv_mul_le_iff₀ (mul_pos hr scale_pos)).mp hh.1

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem lintegral_borel {h : M → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ q in c.patch 24, h q ∂volumeMeasure hg) =
      ∫⁻ x in ball (0:X) 24, h (c.y.symm x) * ENNReal.ofReal (c.density x) := by
  let Y := MetricCoordinates.fromAtlas c.chart
  have he := DensityChart.lintegral_patch (X := Y.weighted b₀ hg.toSmoothMetric)
    (hg.toSmoothMetric.volumeMeasure_restrict b₀ Y) hh (c.isOpen_patch 24).measurableSet
    (fun _ hx => hx.1)
  change _ = ∫⁻ x in c.y '' c.patch 24, h (c.y.symm x) * ENNReal.ofReal (Y.density b₀ g x) at he
  rw [c.image_patch le_rfl] at he
  apply he.trans
  refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw [show Y.density b₀ g x = c.density x from
    Harmonic.density_eq_sqrt_det hg c.chart (c.target (ball_subset_closedBall hx))]

theorem lintegral_completed {h : M → ℝ≥0∞} (hh : Measurable ((c.patch 24).restrict h)) :
    (∫⁻ q, h q ∂((volumeMeasure hg).restrict (c.patch 24)).completion) =
      ∫⁻ x in ball (0:X) 24, h (c.y.symm x) * ENNReal.ofReal (c.density x) := by
  let H := Function.extend Subtype.val ((c.patch 24).restrict h) (fun _ => (0:ℝ≥0∞))
  obtain ⟨hm,he,_⟩ := Coarea.constant_extension (c.isOpen_patch 24).measurableSet hh 0
  have hd : EqOn H h (c.patch 24) := fun q hq => he ⟨q,hq⟩
  have ha : H =ᵐ[((volumeMeasure hg).restrict (c.patch 24)).completion] h := by
    rw [EventuallyEq,Measure.ae_completion]
    filter_upwards [ae_restrict_mem (c.isOpen_patch 24).measurableSet] with q hq using hd hq
  rw [← lintegral_congr_ae ha,lintegral_completion_eq hm,c.lintegral_borel hm]
  refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
  have hy := c.target (ball_subset_closedBall hx)
  have hq : c.y.symm x ∈ c.patch 24 :=
    ⟨c.y.map_target hy,by rw [mem_preimage,c.y.right_inv hy]; exact hx⟩
  exact congrArg (· * ENNReal.ofReal (c.density x)) (hd hq)

end Curvature.Sequence.CoverChart
