import Curvature.Initial.GraphMeasures.Volume
import Curvature.Measure.Completion

/-!
# Completion of the graph volume formula

Lemma `st:fd067-1:graph-measures`. Strict positivity of both lapse
and area density implies that an ambient null set has null preimage
for unweighted product measure as well.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Initial.GraphMeasures
open Parabolic.Graph
open Continuity (times box region a rho dV)

def source (b : ℝ) (g : Field) (f dt : Label → ℝ) :=
  (volume.restrict (box b)).withDensity (fun w => ENNReal.ofReal (a g f dt w * rho g f w))

namespace Data
variable {b : ℝ} {g : Field} {f dt : Label → ℝ} (h : Data b g f dt)
include h

theorem positive_density : volume.restrict (box b) ≪ source b g f dt := by
  refine withDensity_absolutelyContinuous'
    (((h.a_continuous.mul h.rho_continuous).aemeasurable (μ := volume)
      (measurable_box b)).ennreal_ofReal) ?_
  filter_upwards [ae_restrict_mem (measurable_box b)] with w hw
  exact (ENNReal.ofReal_pos.mpr (mul_pos ((by norm_num : (0:ℝ) < 3/4).trans_le
    (h.lapse w hw).1) ((by norm_num : (0:ℝ) < 1/2).trans_le (h.rho_bounds w hw).1))).ne'

theorem preimage_null {s : Set Ambient} (hs : (dV g).restrict (region b f) s = 0) :
    volume.restrict (box b) (Φ f ⁻¹' s) = 0 := by
  rw [← h.volume_map] at hs
  exact h.positive_density (Measure.preimage_null_of_map_null
    (h.measurable.mono' (withDensity_absolutelyContinuous _ _)) hs)

theorem completed_volume_map :
    Measure.map (α := NullMeasurableSpace Label (source b g f dt))
      (β := NullMeasurableSpace Ambient ((dV g).restrict (region b f))) (Φ f)
      (source b g f dt).completion = ((dV g).restrict (region b f)).completion := by
  have hm : AEMeasurable (Φ f) (source b g f dt) :=
    h.measurable.mono' (withDensity_absolutelyContinuous _ _)
  have hp : MeasurePreserving (hm.mk (Φ f)) (source b g f dt) ((dV g).restrict (region b f)) :=
    ⟨hm.measurable_mk,(Measure.map_congr hm.ae_eq_mk.symm).trans h.volume_map⟩
  refine Eq.trans (Measure.map_congr ?_) (measurePreserving_completion hp).map_eq
  exact hm.ae_eq_mk

end Data
end Curvature.Initial.GraphMeasures
