import Curvature.Initial.GraphExtension.Smooth.Basic
import Curvature.Initial.GraphExtension.Smooth.Curvature

/-!
# Smooth Gauss curvature in the open chart

The leaf metric uses the actual tangent vectors of the graph.
The curvature is formed on each slice before composing with the
smooth inverse labels.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension.Chart
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels weight slope strip q)
open RicciCoordinates (form field coord)
open Sobolev (axis)

variable {b c : ℝ} {g k : Field} {f : Label → ℝ} (h : Chart g k b c f)
include h

theorem smooth_tangent (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun w => Parabolic.Graph.X (slope f w) i) (strip (Iio c)) :=
  Graph.pointMap.contDiff.comp_contDiffOn
    (contDiffOn_const.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      h.smooth_slope))

theorem smooth_metric_entry (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun w => Graph.metric g f w i j) (strip (Iio c)) :=
  ((h.smooth_form.comp h.rising.smooth_Φ h.maps).clm_apply (h.smooth_tangent i)).clm_apply
    (h.smooth_tangent j)

theorem smooth_metric :
    ContDiffOn ℝ ∞ (fun w => form (Graph.metric g f w)) (strip (Iio c)) := by
  unfold form
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (h.smooth_metric_entry i j).smul contDiffOn_const

theorem smooth_graph_gauss : ContDiffOn ℝ ∞ (Continuity.gauss g f) (strip (Iio c)) :=
  contDiffOn_const.mul (Leaf.scalar isOpen_Iio h.smooth_metric
    fun _ _ => RicciCoordinates.form_invertible
      (Graph.gamma_positive (h.prepared.positive _) _).det_pos.ne')

theorem smooth_gauss : ContDiffOn ℝ ∞ (gauss c g f) (U c f) :=
  h.smooth_graph_gauss.comp h.rising.smooth_labels fun _ hx => Graph.labels_mem hx

end Curvature.Initial.GraphExtension.Chart
