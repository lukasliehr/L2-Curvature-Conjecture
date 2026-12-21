import Curvature.Initial.ForcedStrip.Volume.Formula

/-!
# Borel inputs on the strip and almost-everywhere representatives

For `st:fm062-1:strip-volume`, a Borel function on the strip
extends by zero. A null set for metric volume pulls back to a
product null set, so changes of representative preserve the
leaf classes for almost every time.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Volume
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box dV)
open Norms (timeMeasure)

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase}
    (h : Datum T CL ε g k F) (w : Sphere)

def extend (F : Phase) (w : Sphere) (u : F.S w → ℝ≥0∞) : Ambient → ℝ≥0∞ :=
  Function.extend Subtype.val u (fun _ => 0)

theorem extend_mem (F : Phase) (w : Sphere) (u : F.S w → ℝ≥0∞) (x : F.S w) :
    extend F w u x = u x := Subtype.val_injective.extend_apply _ _ _

theorem extend_off (F : Phase) (w : Sphere) (u : F.S w → ℝ≥0∞) {x : Ambient} (hx : x ∉ F.S w) :
    extend F w u x = 0 := by
  have he : ¬∃ y : F.S w, y.val = x := fun ⟨y,hy⟩ => hx (hy ▸ y.property)
  exact Function.extend_apply' _ _ _ he

theorem extend_measurable {u : F.S w → ℝ≥0∞} (hu : Measurable u) :
    Measurable (extend F w u) :=
  (MeasurableEmbedding.subtype_coe (closed w F).measurableSet).measurable_extend hu measurable_const

def source (F : Phase) (g : Field) (w : Sphere) :=
  (volume.restrict (box 2)).withDensity fun z => ENNReal.ofReal (jac F g w z)

include h

theorem strip_volume {u : F.S w → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ x, u x ∂(dV g).comap Subtype.val) =
      (∫⁻ s, leafIntegral F g w (extend F w u) s ∂timeMeasure) ∧
    Measurable (fun s : times 2 => leafIntegral F g w (extend F w u) s) := by
  have he := extend_measurable w hu
  refine ⟨?_,leaf_measurable h w he⟩
  rw [← integrate h w he,← lintegral_subtype_comap (closed w F).measurableSet]
  exact lintegral_congr fun x => (extend_mem F w u x).symm

theorem volume_map :
    (source F g w).map (F.X w) = (dV g).restrict (F.S w) := by
  have hd := ((jac_continuous h w).aemeasurable (μ := volume)
    (GraphMeasures.measurable_box 2)).ennreal_ofReal
  have hm := (F.smooth_X w).continuousOn.aemeasurable (μ := volume) (GraphMeasures.measurable_box 2)
  ext s hs
  have hu : Measurable (s.indicator (1 : Ambient → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,source,
    lintegral_map' hu.aemeasurable (hm.mono' (withDensity_absolutelyContinuous _ _)),formula h w _ hu]
  exact lintegral_withDensity_eq_lintegral_mul₀ hd (hu.comp_aemeasurable hm)

theorem positive_density : volume.restrict (box 2) ≪ source F g w := by
  refine withDensity_absolutelyContinuous'
    (((jac_continuous h w).aemeasurable (μ := volume) (GraphMeasures.measurable_box 2)).ennreal_ofReal)
    ?_
  filter_upwards [ae_restrict_mem (GraphMeasures.measurable_box 2)] with z hz
  exact (ENNReal.ofReal_pos.mpr (mul_pos (lapse_pos h w z hz) (rho_pos h w z hz))).ne'

theorem pull_ae {p : Ambient → Prop} (hp : ∀ᵐ x ∂(dV g).restrict (F.S w), p x) :
    ∀ᵐ z ∂volume.restrict (box 2), p (F.X w z) := by
  rw [← volume_map h w] at hp
  have hm : AEMeasurable (F.X w) (source F g w) :=
    ((F.smooth_X w).continuousOn.aemeasurable (μ := volume)
      (GraphMeasures.measurable_box 2)).mono' (withDensity_absolutelyContinuous _ _)
  exact (ae_of_ae_map hm hp).filter_mono (positive_density h w).ae_le

theorem slice_ae {E : Type*} {u v : Ambient → E} (he : u =ᵐ[(dV g).restrict (F.S w)] v) :
    ∀ᵐ s ∂timeMeasure, (fun y => u (F.X w (s,y))) =ᵐ[F.chartArea g w s]
      (fun y => v (F.X w (s,y))) := by
  have hm := pull_ae h w (p := fun x => u x = v x) he
  rw [product] at hm
  filter_upwards [Measure.ae_ae_of_ae_prod hm] with s hs
  exact hs.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

end Curvature.Initial.ForcedStrip.Volume
