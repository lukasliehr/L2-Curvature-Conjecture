import Curvature.Initial.GraphExtension.Decay.Geometry
import Curvature.Initial.GraphExtension.Decay.Curvature
import Curvature.Initial.GraphExtension.Decay.Pull
import Curvature.Initial.GraphExtension.Smooth

/-!
# Cartesian decay of the geometric fields in the extended chart

Lemma 53.11 (`st:fd067-1:graph-extension`), decay assertion.
The normal derivative and the second form are ambient expressions.
The Gauss curvature is computed from the induced metric by the
two-dimensional connection, curvature operator and trace. Each
derivative is taken in the open chart before restriction.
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

include h

theorem gauss_fast : Fast b (gauss c g f ∘ Φ f) 0 :=
  h.on_open (Decay.scalar h.induced_metric_fast
    (RicciCoordinates.form_invertible (by simp))) (fun _ hw => h.gauss_value hw)

theorem Na_fast : Fast b (Na c g f ∘ Φ f) 0 :=
  (h.ambient_fast h.smooth_lapse h.lapse_fast).clm_apply h.normal_fast

theorem projection_fast (v : Ambient) :
    Fast b (fun w => projection c g f (Φ f w) v)
      (v - form 1 (axis (Fin.last 2)) v • axis (Fin.last 2)) :=
  (Fast.const v).sub (((h.ambient_metric_fast.clm_apply h.normal_fast).clm_apply
    (Fast.const v)).smul h.normal_fast)

theorem covD_fast (v : Ambient) :
    Fast b (fun w => covD c g f (Φ f w) (projection c g f (Φ f w) v)) 0 := by
  have hh := (h.ambient_fast h.smooth_normal h.normal_fast).clm_apply (h.projection_fast v)
  refine h.flat_germ hh fun w _ hw => ?_
  have hz : RicciCoordinates.grad g (Φ f w) = 0 :=
    Continuity.Flat.grad_zero h.prepared (large hw).le
  have he (u z : Ambient) : Graph.connection (g (Φ f w)) (RicciCoordinates.grad g (Φ f w)) u z = 0 := by
    rw [hz]
    ext i
    simp [Graph.connection,RicciCoordinates.G,RicciCoordinates.L]
  rw [covD,he,add_zero]
  rfl

theorem second_fast (v u : Ambient) :
    Fast b (fun w => second c g f (Φ f w) v u) 0 := by
  have hh := (h.ambient_metric_fast.clm_apply (h.covD_fast v)).clm_apply (h.projection_fast u)
  rw [map_zero,zero_apply] at hh
  exact hh

theorem theta_fast : Fast b (theta c g f ∘ Φ f) 0 :=
  Fast.euclidean fun ij => h.second_fast (axis ij.1) (axis ij.2)

theorem rapid_lapse (j : ℕ) : Rapid b (Φ f) j (fun x => lapse c g f x - 1) := by
  have hh := h.lapse_fast.sub (Fast.const 1)
  rw [sub_self] at hh
  exact h.rapid_of_fast (h.smooth_lapse.sub contDiffOn_const) hh j

theorem rapid_normal (j : ℕ) : Rapid b (Φ f) j (fun x => normal c g f x - axis (Fin.last 2)) := by
  have hh := h.normal_fast.sub (Fast.const (axis (Fin.last 2)))
  rw [sub_self] at hh
  exact h.rapid_of_fast (h.smooth_normal.sub contDiffOn_const) hh j

theorem rapid_theta (j : ℕ) : Rapid b (Φ f) j (theta c g f) :=
  h.rapid_of_fast h.smooth_theta h.theta_fast j

theorem rapid_gauss (j : ℕ) : Rapid b (Φ f) j (gauss c g f) :=
  h.rapid_of_fast h.smooth_gauss h.gauss_fast j

theorem rapid_Na (j : ℕ) : Rapid b (Φ f) j (Na c g f) :=
  h.rapid_of_fast h.smooth_Na h.Na_fast j

theorem fields : Fields b c g f :=
  ⟨h.rapid_lapse,h.rapid_normal,h.rapid_theta,h.rapid_gauss,h.rapid_Na⟩

end Curvature.Initial.GraphExtension.Chart
