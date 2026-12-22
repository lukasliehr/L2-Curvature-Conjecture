import Curvature.Sharp.HeatComparison
import Curvature.Sharp.Planar.Basic

/-!
# Norms on the closed interval and restricted real time

For `st:planar:norms`, the heat calculus starts with the completed
measure on the interval subtype. The slab norms use restricted real
time. The two norms agree at every exponent, including infinity.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Planar.Bands
open Sharp (time)
open Sharp.Interface (dt)
open Heat.Parameter (Time completed)
open Sharp.HeatComparison (timeNorm)

variable {T : ℝ} {E : Type*}

theorem map_dt (T : ℝ) : (dt T).map Subtype.val = time T := by
  rw [dt,(MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap]
  simp [time]
  rfl

theorem norm_time {V : Type*} [TopologicalSpace V] [ContinuousENorm V]
    (q : ℝ≥0∞) (v : ℝ → V) :
    eLpNorm v q (time T) = eLpNorm (fun t : Time T => v t) q (dt T) := by
  rw [← map_dt]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).eLpNorm_map_measure

open scoped Classical in
def extend [Zero E] (v : Time T → E) (t : ℝ) : E :=
  if ht : t ∈ Icc 0 T then v ⟨t,ht⟩ else 0

theorem extend_mem [Zero E] (v : Time T → E) (t : Time T) : extend v t = v t :=
  dif_pos t.property

theorem extend_norm {V : Type*} [Zero V] [TopologicalSpace V] [ContinuousENorm V]
    (q : ℝ≥0∞) (v : Time T → V) : eLpNorm (extend v) q (time T) = eLpNorm v q (dt T) := by
  rw [norm_time]
  simp only [extend_mem]

theorem extend_measurable [NormedAddCommGroup E] {v : Time T → E}
    (h : StronglyMeasurable[completed T] v) :
    AEStronglyMeasurable (extend v) (time T) := by
  rw [← map_dt,(MeasurableEmbedding.subtype_coe measurableSet_Icc).aestronglyMeasurable_map_iff]
  have he : extend v ∘ Subtype.val = v := funext (extend_mem v)
  rw [he]
  exact aestronglyMeasurable_of_completion (μ := dt T) h.aestronglyMeasurable

theorem timeNorm_extend (q : ℝ≥0∞) {v : Time T → ℝ≥0∞} (h : Measurable[completed T,_] v) :
    timeNorm q v = eLpNorm (extend v) q (time T) :=
  (Sharp.HeatComparison.timeNorm_eq h).trans (extend_norm q v).symm

end Curvature.Optical.Planar.Bands
