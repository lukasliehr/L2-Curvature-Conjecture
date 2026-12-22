import Curvature.Exterior.GreenLapse.Metric
import Curvature.Exterior.Pointwise

/-!
# The metric and lapse on a closed-slab slice

For `st:fd094-1:lapse-size` the slice may be either cap. The
global ellipticity parameter is unchanged on passing to a slice.
-/

open Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Input

variable {p : Parameters} {η t : ℝ} {f : Fields} (d : Input p η f)
include d

theorem leaf_metric (ht : t ∈ Icc 0 f.S) : GreenLapse.Metric p.Λ (f.spatial t) :=
  ⟨p.ellipticity,contDiffOn_univ.mp (d.patch ht).smooth_metric,
    fun x => (d.patch ht).positive _ (mem_univ x),
    fun x => d.bounds _ (point_mem (f := f) ht x)⟩

theorem leaf_lapse (ht : t ∈ Icc 0 f.S) : ContDiff ℝ ∞ (f.lapse t) := by
  have hs : ContDiff ℝ ∞ (Einstein.point t) :=
    Einstein.spacetime.contDiff.comp (contDiff_const.prodMk contDiff_id)
  exact contDiffOn_univ.mp (d.geometry.lapse_smooth.comp hs.contDiffOn
    (fun x _ => point_mem (f := f) ht x))

end Curvature.Exterior.Input
