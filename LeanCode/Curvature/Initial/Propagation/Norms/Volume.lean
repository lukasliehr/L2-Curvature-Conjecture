import Curvature.Initial.GraphTail
import Curvature.Initial.Continuity.Bootstrap
import Curvature.Initial.Continuity.Smooth
import Curvature.Initial.Local.Data

/-!
# Measures of a prefix before the lapse estimate

For the improved bounds in Lemma 53.29 the quantitative lapse
bound is a conclusion. Change variables using only the actual
positive time derivative on every shorter prefix.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Propagation.Norms
open Parabolic.Graph (Field Ambient Label Plane Φ slope weight labels labels_mem W W_pos)
open Continuity (times box region dV a rho Prefix box_mono)
open GraphTail (Decay chart box_measurable tail tail_pos tail_le tail_integrable)
variable {b t A : ℝ} {g k : Field} {f dt F : Label → ℝ}
    (hp : Prefix b f dt) (hd : Local.Prepared 1 g k)
    (hb : -1 ≤ b) (hs : ∀ w ∈ box b, ‖slope f w‖ ≤ 1)
    (hu : ∃ D : ℝ, ∀ w ∈ box b, dt w ≤ D) (hF : Decay b F A)

include hp in
theorem shorter (ht : t ∈ times b) : Prefix t f dt := by
  obtain ⟨c,hc,hle,hf,hh⟩ := hp.parent
  exact ⟨ht.1,ht.2.trans hp.upper,hp.start,
    fun _ hw => hp.positive _ (box_mono ht.2 hw),c,hc,ht.2.trans hle,hf,hh⟩

include hd in
theorem rho_eq (f : Label → ℝ) (w : Label) :
    rho g f w = √(g (Φ f w)).det * weight g f w := by
  rw [rho,Parabolic.Graph.metric,GraphMeasures.det_gamma (hd.positive _),
    Real.sqrt_mul (hd.positive _).det_pos.le,Real.sqrt_sq (W_pos (hd.positive _) _).le]
  rfl

include hd in
theorem density (f dt : Label → ℝ) (w : Label) :
    a g f dt w * rho g f w = dt w * √(g (Φ f w)).det := by
  have hw : 0 < weight g f w := W_pos (hd.positive _) _
  rw [a,rho_eq hd]
  field_simp

include hd in
theorem rho_pos (f : Label → ℝ) (w : Label) : 0 < rho g f w := by
  rw [rho_eq hd]
  exact mul_pos (Real.sqrt_pos.mpr (hd.positive _).det_pos) (W_pos (hd.positive _) _)

include hd hs in
theorem rho_bound (w : Label) (hw : w ∈ box b) : rho g f w ≤ 4 := by
  have H (v) : 1/2 * ‖v‖^2 ≤ RicciCoordinates.form (g (Φ f w)) v v ∧
      RicciCoordinates.form (g (Φ f w)) v v ≤ 2 * ‖v‖^2 := by
    obtain ⟨hl,hr⟩ := hd.bounds (Φ f w) v
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith [Parabolic.Continuation.ε₀_le])
      (sq_nonneg _)).trans hl,hr.trans (mul_le_mul_of_nonneg_right
      (by linarith [Parabolic.Continuation.ε₀_le]) (sq_nonneg _))⟩
  have ht := EntireGraph.density (hd.metric_symm _) H (hs w hw)
  exact ht.2.trans ((EntireGraph.areaBound_le 1).trans_eq (by norm_num [EntireGraph.M]))

include hp in
theorem continuous_Φ : ContinuousOn (Φ f) (box b) :=
  Parabolic.Graph.pointMap.continuous.comp_continuousOn
    (continuousOn_snd.prodMk hp.spatial_regular.continuous)

include hp hd in
theorem continuous_rho : ContinuousOn (rho g f) (box b) := by
  rw [funext (rho_eq hd f)]
  exact (hd.metric.continuous.matrix_det.sqrt.comp_continuousOn (continuous_Φ hp)).mul
    ((hp.smooth_weight hd.metric hd.positive).continuousOn.mono (box_mono hp.le_cap))

include hp hd in
theorem continuous_a : ContinuousOn (a g f dt) (box b) :=
  (hp.smooth_a hd.metric hd.positive).continuousOn.mono (box_mono hp.le_cap)

include hp hd in
theorem volume_map : Measure.map (Φ f) (chart b g f dt) = (dV g).restrict (region b f) := by
  have hm := (continuous_Φ hp).aemeasurable (μ := volume) (box_measurable b)
  have hm' : AEMeasurable (Φ f) (chart b g f dt) := hm.mono' (withDensity_absolutelyContinuous _ _)
  have hc : AEMeasurable (fun w => ENNReal.ofReal (a g f dt w * rho g f w))
      (volume.restrict (box b)) :=
    (((continuous_a hp hd).mul (continuous_rho hp hd)).aemeasurable (μ := volume)
      (box_measurable b)).ennreal_ofReal
  ext s hs'
  have hi : Measurable (s.indicator (1 : Ambient → ℝ≥0∞)) := measurable_const.indicator hs'
  rw [← lintegral_indicator_one hs',← lintegral_indicator_one hs',
    lintegral_map' hi.aemeasurable hm',
    GraphMeasures.Data.volume_of_time hp.time hp.positive hp.closed_region hm
      hd.metric.continuous (density hd _ _) _ hi]
  exact lintegral_withDensity_eq_lintegral_mul₀ hc (hi.comp_aemeasurable hm)

include hp hd hF in
theorem transfer (p : ℝ≥0∞) :
    Continuity.bulk b g f p F = eLpNorm F p (chart b g f dt) := by
  have hm := (continuous_Φ hp).aemeasurable (μ := volume) (box_measurable b)
  have hm' : AEMeasurable (Φ f) (chart b g f dt) := hm.mono' (withDensity_absolutelyContinuous _ _)
  have hc : ContinuousOn (F ∘ labels (times b) f) (region b f) :=
    hF.cont.comp hp.continuous_inverse fun _ hx => labels_mem hx
  have he := volume_map hp hd
  rw [Continuity.bulk,← he,eLpNorm_map_measure
    (by rw [he]; exact hc.aestronglyMeasurable hp.closed_region.measurableSet)
    hm']
  refine eLpNorm_congr_ae ?_
  exact ((ae_restrict_mem (box_measurable b)).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le).mono fun w hw => congrArg F (hp.inverse hw)

include hp hd hF in
theorem sup_eq (h : -2 < b) :
    Continuity.bulk b g f ⊤ F = ⨆ w ∈ box b, ‖F w‖ₑ := by
  rw [transfer hp hd hF]
  exact GraphTail.chart_sup h hF.cont (continuous_rho hp hd) (fun w _ => rho_pos hd _ _)
    (continuous_a hp hd) (fun w hw => div_pos (hp.positive w hw) (W_pos (hd.positive _) _))

include hp hd hb in
theorem pointwise (_hs : ∀ w ∈ box b, ‖slope f w‖ ≤ 1)
    (_hu : ∃ D : ℝ, ∀ w ∈ box b, dt w ≤ D) (hF : Decay b F A) (w : Label) (hw : w ∈ box b) : ‖F w‖ₑ ≤ Continuity.bulk b g f ⊤ F := by
  rw [sup_eq hp hd hF (by linarith)]
  exact le_iSup₂_of_le w hw le_rfl

end Curvature.Initial.Propagation.Norms
