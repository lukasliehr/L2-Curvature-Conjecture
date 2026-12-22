import Curvature.Exterior.Pullback.Flow
import Curvature.Harmonic.MetricChange.Geometry

/-!
# Returning both spatial forms to the original labels

Lemma 70.19 (`st:fd094-1:pullback`). At fixed time the inverse graph
differential cancels the differential of the spatial projection in
both covariant slots. The rescaled second form includes one factor of
the dilation length.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior

open Einstein (Mat SpatialVector point metric)
open Trajectory (slice)
open Sobolev (axis)
open RicciCoordinates (form form_axis)
open Harmonic.MetricChange (jac jac_apply changed)

theorem changed_entry (A : SpatialVector → Mat 3) (Z : SpatialVector → SpatialVector)
    (y : SpatialVector) (i k : Fin 3) :
    changed A Z y i k =
      form (A (Z y)) (fderiv ℝ Z y (axis i)) (fderiv ℝ Z y (axis k)) := by
  simp only [changed,Matrix.mul_apply,Matrix.transpose_apply,jac_apply,
    RicciCoordinates.form_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace Comparison

variable {p : Parameters} {η τ M H : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C) {Y : Trajectory.Field}
    (h : Buffered d H Y) {t : ℝ} (ht : t ∈ Icc 0 (width f j))

theorem graphSecond_apply (Y : Trajectory.Field) (t : ℝ) (z v w : SpatialVector) :
    form (d.graphSecond Y t z) v w =
      -metric d.G (d.graph Y t z)
        (fderiv ℝ (d.graphNormal Y t) z v +
          Chart.christoffel (metric d.G) (d.graph Y t z)
            (d.graphTangent Y t z v) (d.graphNormal Y t z))
        (d.graphTangent Y t z w) := by
  let L := fderiv ℝ (d.graphNormal Y t) z +
    ((Chart.christoffel (metric d.G) (d.graph Y t z)).flip (d.graphNormal Y t z)).comp
      (d.graphTangent Y t z)
  have he : form (d.graphSecond Y t z) =
      -((metric d.G (d.graph Y t z)).bilinearComp L (d.graphTangent Y t z)) :=
    Graph.axis_ext fun i => Graph.axis_ext fun k => form_axis _ i k
  rw [he]
  rfl

include h ht

theorem pull_metric :
    EqOn ((f.scaled (radius j) c).spatial t)
      (changed (d.graphMetric Y t) (slice d.projection t)) Trajectory.inner := by
  intro y hy
  ext i k
  rw [changed_entry,d.graph_metric_pullback h.inverse ht
    (graph_subset (d.projection_maps h ht hy))]
  change _ = form (f.g (placement (radius j) c (point t (Y (t,d.projection (t,y)))))).val
    (fderiv ℝ (fun x => Y (t,x)) (d.projection (t,y))
      (fderiv ℝ (slice d.projection t) y (axis i)))
    (fderiv ℝ (fun x => Y (t,x)) (d.projection (t,y))
      (fderiv ℝ (slice d.projection t) y (axis k)))
  rw [d.projection_inverse h ht hy,d.relabel_derivative h ht hy,
    d.relabel_derivative h ht hy]
  exact (form_axis _ i k).symm

theorem pull_second :
    EqOn ((f.scaled (radius j) c).k t)
      (changed (d.graphSecond Y t) (slice d.projection t)) Trajectory.inner := by
  intro y hy
  ext i k
  rw [changed_entry,graphSecond_apply,d.graph_second_pullback h.inverse ht
    (graph_subset (d.projection_maps h ht hy))]
  change _ = form ((f.scaled (radius j) c).k t (Y (t,d.projection (t,y))))
    (fderiv ℝ (fun x => Y (t,x)) (d.projection (t,y))
      (fderiv ℝ (slice d.projection t) y (axis i)))
    (fderiv ℝ (fun x => Y (t,x)) (d.projection (t,y))
      (fderiv ℝ (slice d.projection t) y (axis k)))
  rw [d.projection_inverse h ht hy,d.relabel_derivative h ht hy,
    d.relabel_derivative h ht hy]
  exact (form_axis _ i k).symm

theorem pull_lapse :
    EqOn ((f.scaled (radius j) c).lapse t)
      (d.graphLapse Y t ∘ slice d.projection t) Trajectory.inner := by
  intro y hy
  rw [Function.comp_apply,graphLapse,slice,d.projection_inverse h ht hy]
  rfl

theorem pull_second_physical :
    EqOn (fun y => lengthScale (radius j) •
      f.k (lengthScale (radius j)*t) (c + lengthScale (radius j) • y))
      (changed (d.graphSecond Y t) (slice d.projection t)) Trajectory.inner :=
  fun y hy => (d.input.scaled_second (radius_pos j) c ht y).symm.trans (d.pull_second h ht hy)

end Comparison
end Curvature.Exterior
