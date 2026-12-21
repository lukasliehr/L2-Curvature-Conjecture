import Curvature.Geometry.BallVolume
import Curvature.Geometry.VolumeRatio
import Curvature.Harmonic.Finish.Density
import Curvature.Harmonic.PositiveRadius.Charts.Center

/-!
# Universal upper bound for the unit volume radius

For `st:fm181-3:volume-radius-upper`, compare one small ball in a
chart orthonormal at the centre. Take the limit directly in the
extended nonnegative reals. No completeness or connectedness of
the manifold is required.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.volumeRadius
open Harmonic (X volumeMeasure metricMatrix metric_quadratic)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {α : ℝ}

include hg in
/-- The radius of the coordinate ball may depend on both the point and
the requested accuracy. The centre has Euclidean metric. -/
theorem small_chart (x : M) (ha : 0 < α) (ha' : α < 1) :
    ∃ χ : OpenPartialHomeomorph M X, χ ∈ maximalAtlas I ∞ M ∧ x ∈ χ.source ∧ χ x = 0 ∧
      ∃ d : ℝ, 0 < d ∧ closedBall (0:X) d ⊆ χ.target ∧
        ∀ y ∈ Metric.ball (0:X) d, ∀ v, (1-α)^2 * ‖v‖^2 ≤ Atlas.coefficients χ g y v v ∧
          Atlas.coefficients χ g y v v ≤ (1+α)^2 * ‖v‖^2 := by
  obtain ⟨χ,hχ,hx,h₀,he⟩ := Harmonic.PositiveRadius.centered_chart hg x
  have hm : (0:X) ∈ χ.target := h₀ ▸ χ.map_source hx
  have hc := (Harmonic.smooth_metricMatrix hg hχ).continuousOn.continuousAt
    (χ.open_target.mem_nhds hm)
  have hn : ∀ᶠ y in 𝓝 (0:X), ‖metricMatrix χ g y - 1‖ < α :=
    (hc.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [he] using ha))
  obtain ⟨d,hd,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (χ.open_target.mem_nhds hm) hn)
  refine ⟨χ,hχ,hx,h₀,d,hd,hs.trans inter_subset_left,fun y hy v => ?_⟩
  have h := (hs (ball_subset_closedBall hy)).2
  obtain ⟨hl,hu⟩ := Harmonic.Finish.close_bounds (G := metricMatrix χ g y) (le_of_lt h) v
  rw [← metric_quadratic]
  exact ⟨(mul_le_mul_of_nonneg_right (by nlinarith : (1-α)^2 ≤ 1-α) (sq_nonneg _)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))⟩

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [Nonempty M]

private theorem upper_aux (ha : 0 < α) (ha' : α < 1) :
    volumeRadius hg 1 ≤ ENNReal.ofReal (((1+α)/(1-α))^3 * (4*π/3)) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨χ,hχ,hx,h₀,d,hd,ht,hc⟩ := small_chart hg x ha ha'
  have hm := sub_pos.mpr ha'
  let r := min 1 ((1-α)*d)
  have hr : 0 < r := by unfold r; positivity
  have h₁ := (le_iff hg).mp (le_refl (volumeRadius hg 1)) x r ⟨hr,min_le_left _ _⟩
  have h₂ := (hg.centered_ball_volume hχ hx h₀ hd ht hm
    (show 1-α ≤ 1+α by linarith) hc hr (min_le_right _ _)).2.1
  apply (ENNReal.mul_le_mul_iff_left
    (ENNReal.ofReal_pos.mpr (pow_pos hr 3)).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact h₁.trans h₂

theorem upper :
    volumeRadius hg 1 ≤ ENNReal.ofReal (4*π/3) ∧ volumeRadius hg 1 < ⊤ ∧
      (volumeRadius hg 1).toReal ≤ 4*π/3 := by
  have hc : ContinuousAt (fun a : ℝ => ENNReal.ofReal (((1+a)/(1-a))^3 * (4*π/3))) 0 := by
    exact ENNReal.continuous_ofReal.continuousAt.comp (f := fun a : ℝ =>
      ((1+a)/(1-a))^3 * (4*π/3)) (by fun_prop (disch := norm_num))
  have h : volumeRadius hg 1 ≤ ENNReal.ofReal (4*π/3) := by
    have hu : ∀ᶠ a in 𝓝[>] (0:ℝ),
        volumeRadius hg 1 ≤ ENNReal.ofReal (((1+a)/(1-a))^3 * (4*π/3)) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
        with a ha ha' using upper_aux hg ha ha'
    simpa using ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0)).tendsto hu
  exact ⟨h,h.trans_lt ENNReal.ofReal_lt_top,
    ENNReal.toReal_le_of_le_ofReal (by positivity) h⟩

end Curvature.volumeRadius
