import Curvature.Initial.ForcedStrip.Volume.Density

/-!
# Transport of metric volume to the closed angular chart

Lemma `st:fm062-1:strip-volume`. Change Cartesian axes before the
one-dimensional height substitution. The argument does not assume
that the slope and lapse lie in the smaller bootstrap windows.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Volume
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV)
open Continuity.GeometricRotation (axes)
open Local (rotate)
open Norms (timeMeasure)

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase}
    (h : Datum T CL ε g k F) (w : Sphere)

theorem product :
    volume.restrict (box 2) = timeMeasure.prod (volume : Measure Plane) :=
  (Measure.restrict_prod_eq_prod_univ _).symm

theorem image (F : Phase) :
    F.S w = axes (F.orthogonal w) '' region 2 (F.f w) := by
  change F.S w = _ '' (Φ (F.f w) '' box 2)
  rw [image_image]
  rfl

theorem closed (F : Phase) : IsClosed (F.S w) := by
  rw [image]
  exact (Local.iso (F.orthogonal w)).toHomeomorph.isClosedMap _
    (F.pre w).closed_region

theorem chart_embedding (F : Phase) {s : ℝ} (hs : s ∈ times 2) :
    MeasurableEmbedding (fun y => F.X w (s,y)) :=
  ((F.chart w hs).2.2.1.isClosedEmbedding
    (F.chart w hs).2.1.continuous (F.chart w hs).1.continuous).measurableEmbedding

def jac (F : Phase) (g : Field) (w : Sphere) (z : Label) :=
  F.a g w (F.X w z) * F.rho g w z.1 z.2

include h

theorem lapse_continuous : ContinuousOn (F.a g w) (F.S w) :=
  ((h.inverse.joint_a h.ambient).restrict w).smooth.continuousOn

theorem lapse_chart : ContinuousOn (fun z => F.a g w (F.X w z)) (box 2) :=
  (lapse_continuous h w).comp (F.smooth_X w).continuousOn (fun _ hz => F.mem w hz)

theorem lapse_pos (z : Label) (hz : z ∈ box 2) : 0 < F.a g w (F.X w z) :=
  h.inverse.a_pos h.ambient.data.positive w (F.mem w hz)

theorem rho_pos (z : Label) (hz : z ∈ box 2) : 0 < F.rho g w z.1 z.2 :=
  (Norms.density_smooth h.ambient F w hz.1).2 z.2

theorem jac_eq (z : Label) (hz : z ∈ box 2) :
    jac F g w z = F.dt w z * √(g (F.X w z)).det := by
  rw [jac,lapse_rotated h w hz,rho_eq w F g hz,chart_density (rotated_positive h w),
    Continuity.GeometricRotation.det_eq (F.orthogonal w)]
  rfl

theorem jac_continuous : ContinuousOn (jac F g w) (box 2) := by
  have ht := (F.pre w).time.continuous
  have hg := h.ambient.data.metric.continuous.matrix_det.sqrt
  exact (ht.mul (hg.comp_continuousOn (F.smooth_X w).continuousOn)).congr (jac_eq h w)

theorem rho_continuous : ContinuousOn (fun z : Label => F.rho g w z.1 z.2) (box 2) := by
  refine ((jac_continuous h w).div (lapse_chart h w)
    (fun z hz => (lapse_pos h w z hz).ne')).congr ?_
  intro z hz
  change F.rho g w z.1 z.2 = jac F g w z / F.a g w (F.X w z)
  rw [jac,mul_div_cancel_left₀ _ (lapse_pos h w z hz).ne']

theorem formula (u : Ambient → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ x in F.S w, u x ∂dV g) =
      ∫⁻ z in box 2, ENNReal.ofReal (jac F g w z) * u (F.X w z) := by
  have hv := Continuity.GeometricRotation.volume_map (F.orthogonal w) g
  have he := (axes (F.orthogonal w)).measurableEmbedding
  have hp := F.pre w
  have hm := (hp.graph_smooth.continuousOn.mono
    (Continuity.box_mono hp.le_cap)).aemeasurable (μ := volume) (GraphMeasures.measurable_box 2)
  rw [image,← hv.setLIntegral_comp_emb he u]
  refine (GraphMeasures.Data.volume_of_time hp.time hp.positive hp.closed_region hm
    (Local.rotate_smooth (F.Q w) h.ambient.data.metric).continuous
    (chart_density (rotated_positive h w)) (u ∘ (axes (F.orthogonal w)))
    (hu.comp he.measurable)).trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (GraphMeasures.measurable_box 2)] with z hz
  rw [jac,lapse_rotated h w hz,rho_eq w F g hz]
  rfl

end Curvature.Initial.ForcedStrip.Volume
