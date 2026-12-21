import Curvature.Initial.GraphExtension.Core
import Curvature.Initial.Local.Phase

/-!
# Smooth lapse and normal in the open chart

The inverse time has a nonzero differential. Lapse is computed
using the strictly positive speed and the norm of the graph conormal.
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

theorem smooth_slope : ContDiffOn ℝ ∞ (slope f) (strip (Iio c)) :=
  (contDiffOn_piLp 2).mpr fun i => (Graph.spatial_regular_step isOpen_Iio h.rising.smooth i).1

theorem smooth_q : ContDiffOn ℝ ∞ (fun w => q (slope f w)) (strip (Iio c)) :=
  Graph.pointMap.contDiff.comp_contDiffOn (h.smooth_slope.neg.prodMk contDiffOn_const)

theorem smooth_inverse : ContDiffOn ℝ ∞ (fun w => (g (Φ f w))⁻¹) (strip (Iio c)) :=
  (Graph.inverse_smooth h.prepared.metric h.prepared.positive).comp_contDiffOn h.rising.smooth_Φ

theorem smooth_raised : ContDiffOn ℝ ∞ (Graph.raised g f) (strip (Iio c)) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  change ContDiffOn ℝ ∞ (fun w => ∑ j, (g (Φ f w))⁻¹ i j * q (slope f w) j) _
  exact ContDiffOn.sum fun j _ =>
    ((coord i j).contDiff.comp_contDiffOn h.smooth_inverse).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn h.smooth_q)

theorem smooth_weight : ContDiffOn ℝ ∞ (weight g f) (strip (Iio c)) := by
  have hh : ContDiffOn ℝ ∞ (Graph.squareWeight g f) (strip (Iio c)) := by
    unfold Graph.squareWeight
    simp only [RicciCoordinates.form_apply]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((coord i j).contDiff.comp_contDiffOn h.smooth_inverse).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn h.smooth_q).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn h.smooth_q))
  exact hh.sqrt fun _ _ => (Graph.form_positive (h.prepared.positive _).inv (Graph.q_ne _)).ne'

theorem smooth_graph_normal : ContDiffOn ℝ ∞ (Graph.normal g f) (strip (Iio c)) :=
  (h.smooth_weight.inv fun _ _ => (Graph.W_pos (h.prepared.positive _) _).ne').smul h.smooth_raised

theorem smooth_graph_lapse : ContDiffOn ℝ ∞ (Continuity.a g f (speed f)) (strip (Iio c)) :=
  h.rising.smooth_speed.div h.smooth_weight fun _ _ => (Graph.W_pos (h.prepared.positive _) _).ne'

theorem smooth_normal : ContDiffOn ℝ ∞ (normal c g f) (U c f) :=
  h.smooth_graph_normal.comp h.rising.smooth_labels fun _ hx => Graph.labels_mem hx

theorem smooth_lapse : ContDiffOn ℝ ∞ (lapse c g f) (U c f) :=
  h.smooth_graph_lapse.comp h.rising.smooth_labels fun _ hx => Graph.labels_mem hx

theorem smooth_Na : ContDiffOn ℝ ∞ (Na c g f) (U c f) :=
  (h.smooth_lapse.fderiv_of_isOpen h.open_U (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply h.smooth_normal

theorem smooth_form : ContDiffOn ℝ ∞ (field g) (U c f) :=
  RicciCoordinates.field_regular h.prepared.metric.contDiffOn

theorem smooth_projection (v : Ambient) :
    ContDiffOn ℝ ∞ (fun x => projection c g f x v) (U c f) :=
  contDiffOn_const.sub (((h.smooth_form.clm_apply h.smooth_normal).clm_apply
    contDiffOn_const).smul h.smooth_normal)

theorem smooth_covD {v : Ambient → Ambient} (hv : ContDiffOn ℝ ∞ v (U c f)) :
    ContDiffOn ℝ ∞ (fun x => covD c g f x (v x)) (U c f) := by
  have hg := Local.of_radius h.prepared.toData
  refine ((h.smooth_normal.fderiv_of_isOpen h.open_U
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply hv).add ?_
  have hc := hg.patch.chart.smooth_christoffel.mono (subset_univ (U c f))
  exact ((hc.clm_apply hv).clm_apply h.smooth_normal).congr fun x _ =>
    Graph.connection_eq_christoffel hg.patch.metric₂ hg.metric.contDiffOn (mem_univ x) _ _

theorem smooth_second (v w : Ambient) :
    ContDiffOn ℝ ∞ (fun x => second c g f x v w) (U c f) :=
  (h.smooth_form.clm_apply (h.smooth_covD (h.smooth_projection v))).clm_apply
    (h.smooth_projection w)

theorem smooth_theta : ContDiffOn ℝ ∞ (theta c g f) (U c f) :=
  (contDiffOn_piLp 2).mpr fun ij => h.smooth_second (axis ij.1) (axis ij.2)

end Curvature.Initial.GraphExtension.Chart
