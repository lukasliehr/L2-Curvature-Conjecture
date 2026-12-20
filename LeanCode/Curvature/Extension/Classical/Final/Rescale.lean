import Curvature.Extension.Classical.Final.Rescale.Convolution
import Curvature.Extension.Classical.Final.Rescale.Nonlinear
import Curvature.Extension.Classical.Final.Annulus.Convolution
import Curvature.Extension.Classical.Final.Source.Exterior

/-!
# The hypotheses of the interior estimate at every real scale

Part 8, `repair:classical-extension:theorem`, rescaled source step.
The source is the one selected by the whole-space equation. Its stated
L¹ and shell L² bounds suffice for application of the interior estimate.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Classical.Final

open Boundary Interior Residual

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

theorem rescaled_system {c : Choices} {d : Data} {s : Low.Param → Correction}
    (w : Fields c d s) {R E : ℝ} (hR : 4 ≤ R)
    (hi : Integrable w.f) (hir : Integrable (rescaleSource R w.f))
    (hsize : lpNorm (rescaleSource R w.f) 1 volume +
      lpNorm (rescaleSource R w.f) 2 (volume.restrict (shellG : Set X)) ≤ E) :
    Interior.System c.transition R E (rescaleSource R w.f) (rescaleCorrection R w.v) := by
  have hp := metricValue_positive (correction_small w.in_ball) w.v_smooth w.v_rep
  have he := source_exterior_eq (c := c) (d := d)
    w.in_ball w.f_rep w.f_smooth w.v_smooth w.v_rep
  refine ⟨hR,rescaleSource_smooth w.f_smooth R,rescaleCorrection_smooth w.v_smooth R,hir,hsize,
    rescale_Q (by linarith) w.f_smooth hi (field_convolve w hi), ?_, rescale_Nloc hR he⟩
  intro x _
  rw [metricValue_rescale]
  exact hp _ (mem_univ _)

end Curvature.Extension.Classical.Final
