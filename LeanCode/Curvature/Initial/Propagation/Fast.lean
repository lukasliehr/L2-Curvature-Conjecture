import Curvature.Initial.Propagation.Ambient

/-!
# Decay of the ingredients of the bootstrap lengths

The ambient gradients and the projected second form have rapid jets.
On the exterior, the connection is zero and the fixed frame is the
Cartesian basis. This reduces both remaining covariant derivatives
to ordinary derivatives with rapidly controlled projections.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.Propagation
open Parabolic
open Parabolic.Graph (Field Plane Label Ambient Φ)
open GraphExtension (U lapse normal projection covD second gauss)
open GraphExtension.Decay (Fast)
open Continuity (frame length)
open RicciCoordinates (form field)
open Sobolev (axis classicalGradient)
set_option synthInstance.maxSize 1024

variable {b c : ℝ} {g k : Field} {f : Label → ℝ}
    (h : GraphExtension.Chart g k b c f)
include h

theorem gradient_fast : Fast b (gradient c g f ∘ Φ f) 0 := by
  have hh : Fast b (classicalGradient (GraphExtension.lapse c g f) ∘ Φ f) 0 :=
    Fast.euclidean fun i =>
      (h.ambient_fast h.smooth_lapse h.lapse_fast).clm_apply (Fast.const (axis i))
  refine h.flat_germ hh fun w _ hw => ?_
  simp [gradient,Graph.metricGradient,h.metric_one hw,euclideanOperator_one]

theorem shape_fast : Fast b (shape c g f ∘ Φ f) 0 := by
  apply Fast.clm
  intro v
  apply Fast.clm
  intro w
  exact h.on_open (h.second_fast v w) fun _ _ => shape_eq h _ _ _

theorem christ_zero {w : Label} (hw : 1 < ‖w.2‖) (v z : Ambient) :
    Chart.christoffel (field g) (Φ f w) v z = 0 := by
  have hd := Local.of_radius h.prepared.toData
  rw [← Graph.connection_eq_christoffel hd.patch.metric₂ hd.metric.contDiffOn
    (mem_univ (Φ f w)),Continuity.Flat.grad_zero h.prepared (GraphExtension.Chart.large hw).le]
  ext i
  simp [Graph.connection,RicciCoordinates.G,RicciCoordinates.L]

theorem tangent_fast (i : Fin 3) :
    Fast b (fun w => tangent c g f (Φ f w) (frame (g (Φ f w)) i)) 0 := by
  have hh := (h.ambient_fast (grad_smooth h) (gradient_fast h)).clm_apply (h.projection_fast (axis i))
  refine h.flat_germ hh fun w _ hw => ?_
  rw [tangent,Continuity.derivative,christ_zero h hw,add_zero,h.metric_one hw,Continuity.frame_one]
  rfl

theorem derivative_fast (i j l : Fin 3) :
    Fast b (fun w => derivativeShape c g f (Φ f w) (frame (g (Φ f w)) i)
      (frame (g (Φ f w)) j) (frame (g (Φ f w)) l)) 0 := by
  have hh := (((h.ambient_fast (shape_smooth h) (shape_fast h)).clm_apply
    (Fast.const (axis i))).clm_apply (Fast.const (axis j))).clm_apply (Fast.const (axis l))
  refine h.flat_germ hh fun w _ hw => ?_
  rw [derivativeShape,christ_zero h hw,christ_zero h hw,map_zero,zero_apply,map_zero,
    add_zero,sub_zero,h.metric_one hw]
  simp [Continuity.frame_one]

end Curvature.Initial.Propagation
