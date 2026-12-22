import Curvature.Exterior.Pullback.Identities
import Curvature.Exterior.GraphFields.Second
import Curvature.Exterior.PhaseScales

/-!
# Smooth spatial representatives for the return map

For `st:fd094-1:pullback`, the inverse is smooth on the graph ball.
The return to the original coordinates gives smoothness on the original labels up to
each time cap.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior

open Einstein (Mat SpatialVector)
open Trajectory (slice outer)
open Harmonic.MetricChange (changed jac smooth_jac transpose)

theorem Pullback.smooth_changed {D : Set SpatialVector} {Z : SpatialVector → SpatialVector}
    {A : SpatialVector → Mat 3} (ho : IsOpen D) (hZ : ContDiffOn ℝ ∞ Z D)
    (hA : ContDiffOn ℝ ∞ (A ∘ Z) D) :
    ContDiffOn ℝ ∞ (changed A Z) D := by
  have hj := smooth_jac ho hZ
  exact ((transpose.contDiff.comp_contDiffOn hj).mul hA).mul hj

namespace Comparison

variable {p : Parameters} {η τ M H : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C) {Y : Trajectory.Field}
    (h : Buffered d H Y) {t : ℝ} (ht : t ∈ Icc 0 (width f j))

include h

theorem scales :
    η^2 / radius j ∈ Icc (0:ℝ) 1 ∧ f.enlarged η j ∈ Icc (0:ℝ) 2 := by
  have ha := d.input.small.1
  have hδ := (div_le_self (sq_nonneg η) (PhaseScales.one_le_radius j)).trans
    (pow_le_one₀ ha d.input.small.2 (n := 2))
  refine ⟨⟨div_nonneg (sq_nonneg _) (radius_pos j).le,hδ⟩,
    PhaseScales.enlarged_nonneg d.input j,?_⟩
  exact (add_le_add h.amplitude hδ).trans (by norm_num)

include ht

theorem scaled_metric_smooth :
    ContDiffOn ℝ ∞ ((f.scaled (radius j) c).spatial t) Trajectory.inner :=
  (Pullback.smooth_changed isOpen_ball ((d.trajectory h).path_smooth ht)
    ((GraphJets.induced_smooth h ht).comp ((d.trajectory h).path_smooth ht)
      (fun _ hy => graph_subset (d.projection_maps h ht hy)))).congr (d.pull_metric h ht)

theorem scaled_second_smooth :
    ContDiffOn ℝ ∞ ((f.scaled (radius j) c).k t) Trajectory.inner :=
  (Pullback.smooth_changed isOpen_ball ((d.trajectory h).path_smooth ht)
    ((GraphFields.Second.graph_smooth h ht).comp ((d.trajectory h).path_smooth ht)
      (fun _ hy => graph_subset (d.projection_maps h ht hy)))).congr (d.pull_second h ht)

theorem scaled_lapse_smooth :
    ContDiffOn ℝ ∞ ((f.scaled (radius j) c).lapse t) Trajectory.inner :=
  ((d.graphLapse_smooth h.inverse ht).comp ((d.trajectory h).path_smooth ht)
    (fun _ hy => graph_subset (d.projection_maps h ht hy))).congr (d.pull_lapse h ht)

end Comparison
end Curvature.Exterior
