import Curvature.Einstein.BottomConstraints
import Curvature.Exterior.ModelData.Scaling
import Curvature.Exterior.ScaledFields

/-!
# Vacuum model input at an exterior centre

Step 1 of `st:fd094-1:comparison`. The two Cartesian arrays use the
same centre, dyadic scale and shell. The product lapse is positive,
so the sign of the physical second form is preserved by rescaling.
-/

open Metric Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.ModelData

open Einstein (SpatialVector point)
open Einstein.FixedCylinder (spatialNorm)

variable {p : Parameters} {η : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}

theorem metric_eq (f : Fields) (j : ℕ) (c : SpatialVector) :
    EqOn (fun y => (f.scaled (radius j) c).spatial 0 y - 1)
      ((1:ℝ) • ((fun z => f.spatial 0 (radius j • z) - 1) ∘ shellPoint (radius j) c))
      (ball 0 2) := by
  intro y _
  simp only [one_smul,Function.comp_apply,shellPoint,ModelScales.shell_scale (radius_pos j),
    Fields.spatial,Fields.scaled,placement_point,mul_zero]

theorem second_eq (d : Input p η f) (j : ℕ) (c : SpatialVector) :
    EqOn ((f.scaled (radius j) c).k 0)
      ((1/16:ℝ) • ((fun z => radius j • f.k 0 (radius j • z)) ∘ shellPoint (radius j) c))
      (ball 0 2) := by
  intro y _
  have hr := radius_pos j
  have ht := left_mem_Icc.mpr (d.scaled_data hr c).duration.le
  rw [d.scaled_second hr c ht,mul_zero,Pi.smul_apply,Function.comp_apply]
  simp only [shellPoint,ModelScales.shell_scale hr,smul_smul]
  rw [mul_comm (1/16:ℝ),mul_one_div,lengthScale]

/-- Take a supremum over words separately for each field before adding.
The same initial Hölder sum bounds the result with coefficient one. -/
theorem small (d : Input p η f) (hj : radius p.jIn ≤ radius j) (hc : c ∈ buffer (radius j) 0)
    (m : ℕ) :
    let F := f.scaled (radius j) c
    spatialNorm m (fun y => F.spatial 0 y - 1) + spatialNorm m (F.k 0) ≤
      ENNReal.ofReal (p.A m * f.amplitude j) := by
  have hr := radius_pos j
  have hp := (d.scaled_data hr c).patch
  refine le_trans (add_le_add ?_ ?_) (d.initial j hj m)
  · exact spatial_holder hr hc (by norm_num)
      ((hp.smooth_metric.mono (subset_univ _)).sub contDiffOn_const) (metric_eq f j c) m p.α
  · exact spatial_holder hr hc (by norm_num)
      (hp.smooth_second.mono (subset_univ _)) (second_eq d j c) m p.α

theorem data (d : Input p η f) (hj : radius p.jIn ≤ radius j) (hc : c ∈ buffer (radius j) 0) :
    Einstein.FixedCylinder.Data p.Λ (f.amplitude j) p.A
      ((f.scaled (radius j) c).spatial 0) ((f.scaled (radius j) c).k 0) := by
  have hr := radius_pos j
  have h := d.scaled_data hr c
  have hp := h.patch
  refine ⟨⟨isOpen_ball,fun i l => (hp.metric i l).mono (subset_univ _),
    fun i l => (hp.second i l).mono (subset_univ _),fun x _ => hp.positive x (mem_univ _),
    fun x _ => hp.symmetric x (mem_univ _)⟩,fun x _ => ?_,
    fun x _ => h.constraints x (mem_univ _),small d hj hc⟩
  exact d.bounds _ (Rescale.maps_domain _ hr c (h.bottom (mem_univ x)))

end Curvature.Exterior.ModelData
