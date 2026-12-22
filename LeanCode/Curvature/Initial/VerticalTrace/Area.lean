import Curvature.Initial.Bounds.Area

/-!
# Uniform surface area on a global phase graph

For `st:fd089-2:traces`, the area of each regular level is
transported by the graph coordinates supplied with the datum.
The comparison is uniform in the direction and the level.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Bounds
open Angular (Sphere Space)
open Parabolic.Graph (Field Plane point pointMap)
open Sobolev (classicalGradient Gradient)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {w : Sphere}

namespace GraphData

theorem area_constant : EntireGraph.areaBound (1/2) = √5 := by
  apply (sq_eq_sq₀ (EntireGraph.areaBound_pos _).le (Real.sqrt_nonneg _)).mp
  rw [EntireGraph.areaBound,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  norm_num

variable (d : GraphData g u) (w : Sphere) (s : ℝ)

theorem density_bounds (y : Plane) :
    1/2 ≤ (d.coords w).density g s y ∧ (d.coords w).density g s y ≤ √5 := by
  have hh := EntireGraph.rho_bounds (d.coords w).orthogonal d.metric.positive d.comparable
    ((d.coords w).slope s) y
  rw [← area_constant]
  exact ⟨hh.1,hh.2.1⟩

theorem closed_ball {R : ℝ} (hR : 0 < R) :
    d.area w s {x | x.val ∈ closedBall (0:Space) R} ≤ ENNReal.ofReal (√5 * π * R^2) := by
  let c := d.coords w
  have hb := (EntireGraph.balls c.orthogonal d.metric.positive d.comparable
    (c.slice_smooth s) (c.slope s) (0:Space) hR).2.1
  rw [area_constant,← d.area_eq w s,Measure.map_apply measurable_subtype_coe
    ((EntireGraph.closed c.orthogonal (c.slice_smooth s)).measurableSet.inter
      measurableSet_closedBall)] at hb
  refine le_trans (measure_mono ?_) hb
  intro x hx
  exact ⟨by rw [← d.level_eq w s]; exact x.property,hx⟩

theorem trace_square {E : Type*} [NormedAddCommGroup E] {F : Space → E}
    (hc : Continuous F) :
    eLpNorm (fun x => F x.val) 2 (d.area w s)^2 =
      ∫⁻ y, ENNReal.ofReal ((d.coords w).density g s y) *
        ‖F ((d.coords w).chart (s,y))‖ₑ ^ 2 := by
  let c := d.coords w
  have hm : Measurable (fun x => ‖F x‖ₑ ^ 2) := hc.enorm.measurable.pow_const _
  have hρ : Measurable fun y => ENNReal.ofReal (c.density g s y) := by
    have hh := (EntireGraph.induced_regular (c.slice_smooth s) d.metric.smooth c.Q).continuousOn
    have hh' : Continuous (c.gamma g s) := by
      refine continuous_matrix fun i j => ?_
      simp_rw [← RicciCoordinates.form_axis]
      exact ((continuousOn_univ.mp hh).clm_apply continuous_const).clm_apply continuous_const
    exact hh'.matrix_det.sqrt.measurable.ennreal_ofReal
  have hsq : eLpNorm (fun x => F x.val) 2 (d.area w s)^2 =
      ∫⁻ x, ‖F x.val‖ₑ ^ 2 ∂d.area w s := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := fun x => F x.val)
      (μ := d.area w s) (p := 2) two_ne_zero
  rw [hsq,← lintegral_map hm measurable_subtype_coe,d.area_eq,EntireGraph.area,
    lintegral_map hm (EntireGraph.smooth (c.slice_smooth s) c.Q).continuous.measurable,
    EntireGraph.chartArea]
  refine (lintegral_withDensity_eq_lintegral_mul volume hρ
    (hm.comp (EntireGraph.smooth (c.slice_smooth s) c.Q).continuous.measurable)).trans ?_
  refine lintegral_congr fun y => ?_
  rw [(d.coords w).graph s]
  rfl

theorem trace_density {E : Type*} [NormedAddCommGroup E] {F : Space → E}
    (hc : Continuous F) :
    eLpNorm (fun x => F x.val) 2 (d.area w s)^2 ≤ ENNReal.ofReal (√5) *
      eLpNorm (fun y => F ((d.coords w).chart (s,y))) 2 volume ^ 2 := by
  let G := fun y => F ((d.coords w).chart (s,y))
  have hm : Measurable (fun y => ‖G y‖ₑ ^ 2) :=
    (hc.comp ((d.coords w).chart.continuous.comp (continuous_const.prodMk continuous_id))).enorm.measurable.pow_const _
  have hsq : eLpNorm G 2 volume ^ 2 = ∫⁻ y, ‖G y‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := G) (μ := volume) (p := 2) two_ne_zero
  rw [d.trace_square w s hc,hsq,← lintegral_const_mul _ hm]
  exact lintegral_mono fun y =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (d.density_bounds w s y).2) _

end GraphData
end Curvature.Initial.Bounds
