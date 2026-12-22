import Curvature.Exterior.Column.Reflected.Forms
import Curvature.Exterior.Rescale.Metric

/-!
# Vacuum on a reflected cylinder

For `st:fd094-1:comparison`, first dilate by ρ with the constant
metric factors cancelled. The remaining reflection is an isometry
between the resulting product cylinders. The original model is used
on its entire two-sided domain.
-/

open Filter Metric Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Column.Reflected

open Einstein (X SpatialVector Sym point spacePart metric eta)
open Einstein.FixedCylinder (Development)
open Registration.SmallGraph (entryLength cylinder_open)
open Registration.EndModel (asForm form_bound)

def box := Registration.SmallGraph.cylinder 1 6

theorem opened : IsOpen box := cylinder_open _ _

variable {ρ τ a K δ R η S : ℝ} {M : ℕ → ℝ} {h k : Einstein.ConstraintFields.Field}
    {V : Set X} {G : X → Sym 4} {p : SpatialVector} {z : X}

theorem image (hρ : ρ ∈ Ioc (0:ℝ) (min (1/32) (τ/4)))
    (hp : p ∈ ball (0:SpatialVector) (1/2)) (hz : z ∈ box) :
    C ρ p z 0 ∈ Icc (-τ) τ ∧ spacePart (C ρ p z) ∈ ball (0:SpatialVector) (5/4) := by
  obtain ⟨hl,hu⟩ := le_min_iff.mp hρ.2
  constructor
  · rw [mem_Icc,← abs_le,C_time,abs_mul,abs_neg,abs_of_pos hρ.1]
    exact (mul_le_of_le_one_right hρ.1.le hz.1.le).trans (by linarith only [hu,hρ.1])
  rw [C_space,mem_ball_zero_iff]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,Real.norm_of_nonneg hρ.1.le]
  linarith only [mem_ball_zero_iff.mp hp,hu,hl,mul_le_mul_of_nonneg_left hz.2.le hρ.1.le]

theorem maps (d : Development τ a M h k V G) (hρ : ρ ∈ Ioc (0:ℝ) (min (1/32) (τ/4)))
    (hp : p ∈ ball (0:SpatialVector) (1/2)) : MapsTo (C ρ p) box V := by
  intro z hz
  obtain ⟨ht,hx⟩ := image hρ hp hz
  simpa only [Einstein.point_spacePart] using d.contains _ ht _ hx

set_option maxHeartbeats 550000 in
theorem low (d : Development τ a M h k V G) (hc : ∀ q, 0 < M q)
    (hb : ModelScales.Bounds K δ (M 0) (M 1) τ R η S a)
    (hp : p ∈ ball (0:SpatialVector) (1/2)) (hz : z ∈ box) :
    let y := C (ModelScales.column δ R) p z
    ‖metric G y - flat‖ ≤ 1/400 ∧ entryLength (fderiv ℝ (metric G) y) ≤ 1 := by
  intro y
  obtain ⟨ht,hx⟩ := image hb.column_mem hp hz
  have hh := ModelData.low d hc hb ht hx
  rw [Einstein.point_spacePart] at hh
  refine ⟨?_,hh.2⟩
  change ‖asForm (G y) - asForm eta‖ ≤ _
  rw [← map_sub]
  exact (form_bound (G y - eta)).trans
    ((Einstein.op_le_entryNorm (G y - eta)).trans hh.1)

theorem close (he : ‖metric G (C ρ p z) - flat‖ ≤ 1/400) :
    ‖model ρ p G z - flat‖ ≤ 1/400 := by
  rw [model,← flat_reflected,← map_sub]
  exact (both_norm _).trans he

theorem regular (d : Development τ a M h k V G) (hm : MapsTo (C ρ p) box V)
    (he : ∀ z ∈ box, ‖metric G (C ρ p z) - flat‖ ≤ 1/400) :
    Chart.IsMetricOn (model ρ p G) box := by
  refine ⟨opened,both.contDiff.comp_contDiffOn
    ((Einstein.metric_smooth d.smooth).comp (C_smooth _ _).contDiffOn hm),?_,
    fun _ hz => invertible (close (he _ hz))⟩
  intro y _ v w
  exact RicciCoordinates.form_symm (Einstein.symm (G (C ρ p y))) (D v) (D w)

theorem reflection (d : Development τ a M h k V G) (hm : MapsTo (C ρ p) box V)
    (he : ∀ z ∈ box, ‖metric G (C ρ p z) - flat‖ ≤ 1/400) :
    Chart.MetricPullbackOn D (model ρ p G) (metric G ∘ placement (16*ρ) p) box box box := by
  have hp : MapsTo (placement (16*ρ) p) box V := by
    intro z hz
    simpa only [C_placement,D_D] using hm (D_maps hz)
  have ht : Chart.IsMetricOn (metric G ∘ placement (16*ρ) p) box := by
    refine ⟨opened,(Einstein.metric_smooth d.smooth).comp (Rescale.placement_smooth _ _).contDiffOn hp,
      fun y _ u v => RicciCoordinates.form_symm (Einstein.symm _) u v,fun y hy => ?_⟩
    have hh := he (D y) (D_maps hy)
    rw [C_placement,D_D] at hh
    exact invertible hh
  refine ⟨regular d hm he,ht,D.contDiff.contDiffOn,opened.uniqueDiffOn,Subset.rfl,
    D_maps,rfl,fun x _ u v => ?_⟩
  rw [D.hasFDerivAt.fderiv,model_apply,C_placement,Function.comp_apply]

theorem vacuum (d : Development τ a M h k V G) (hm : MapsTo (C ρ p) box V)
    (he : ∀ z ∈ box, ‖metric G (C ρ p z) - flat‖ ≤ 1/400) (hz : z ∈ box) :
    Chart.ricci (model ρ p G) z = 0 := by
  ext u v
  rw [(reflection d hm he).ricci_map hz,Rescale.ricci,← C_placement,
    (d.vacuum _ (hm hz)).1,smul_zero,zero_apply,zero_apply,zero_apply,zero_apply]

end Curvature.Exterior.Column.Reflected
