import Curvature.Initial.GraphExtension.Decay.Inputs
import Curvature.Initial.Continuity.Flat.Basic

/-!
# Flat exterior formulas for the normal, lapse and two metrics

On the open end the ambient metric is constant. The remaining
nonconstant factors depend smoothly on the slope near zero and
the speed near one. The assertions refer to ordinary jets in a
neighbourhood of each end point, including both time faces.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.GraphExtension.Chart

open Parabolic.Graph (Field Plane Label Ambient Φ strip speed slope weight)
open Parabolic
open Sobolev (axis)
open RicciCoordinates (form)
open Decay (Fast)

variable {b c : ℝ} {g k : Field} {f : Label → ℝ} (h : Chart g k b c f)

theorem large {w : Label} (hw : 1 < ‖w.2‖) : 1 < ‖Φ f w‖ := by
  refine hw.trans_le (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [Φ,Graph.point_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

include h

theorem metric_one {w : Label} (hw : 1 < ‖w.2‖) : g (Φ f w) = 1 :=
  (h.prepared.exterior _ (large hw)).1

theorem ambient_metric_fast :
    Fast b (fun w => form (g (Φ f w))) (form (1 : RicciCoordinates.Mat 3)) := by
  refine h.flat_germ (Fast.const _) fun w _ hw => ?_
  rw [h.metric_one hw]

theorem weight_fast : Fast b (weight g f) 1 := by
  let W := fun p : Plane => √(1+‖p‖^2)
  have hc : ContDiff ℝ ∞ W :=
    (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt (fun _ => by dsimp; positivity)
  have hh := h.slope_fast.apply hc
  rw [show W 0 = 1 by simp [W]] at hh
  refine h.flat_germ hh fun w _ hw => ?_
  rw [weight,h.metric_one hw,Graph.Coefficient.W_one]

theorem lapse_fast : Fast b (lapse c g f ∘ Φ f) 1 := by
  have hh := h.speed_fast.mul (h.weight_fast.inv one_ne_zero)
  rw [inv_one,mul_one] at hh
  refine h.on_open hh fun w hw => ?_
  rw [Function.comp_apply,h.lapse_value hw,Continuity.a,div_eq_mul_inv]

theorem normal_fast : Fast b (normal c g f ∘ Φ f) (axis (Fin.last 2)) := by
  have hh := (h.weight_fast.inv one_ne_zero).smul h.conormal_fast
  rw [inv_one,one_smul] at hh
  refine h.flat_germ hh fun w hw hw' => ?_
  rw [Function.comp_apply,h.normal_value hw,Graph.normal,Graph.N,weight,h.metric_one hw']
  simp [euclideanOperator_one]

theorem induced_metric_fast :
    Fast b (fun w => form (Graph.metric g f w)) (form (1 : RicciCoordinates.Mat 2)) := by
  apply Fast.clm
  intro u
  apply Fast.clm
  intro v
  let H := fun p : Plane => ⟪Graph.lift p u,Graph.lift p v⟫
  have hl (z : Plane) : ContDiff ℝ ∞ (fun p => Graph.lift p z) :=
    Graph.pointMap.contDiff.comp
      (contDiff_const.prodMk (contDiff_id.inner ℝ contDiff_const))
  have hs : ContDiff ℝ ∞ H := (hl u).inner ℝ (hl v)
  have h₀ : H 0 = form 1 u v := by
    simp [H,Graph.lift_apply,Graph.point_inner,Graph.form_one]
  have hh := h.slope_fast.apply hs
  rw [h₀] at hh
  refine h.flat_germ hh fun w _ hw => ?_
  rw [Graph.metric,h.metric_one hw,Graph.gamma_form,Graph.form_one]

end Curvature.Initial.GraphExtension.Chart
