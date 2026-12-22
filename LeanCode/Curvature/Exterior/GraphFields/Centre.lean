import Curvature.Exterior.Buffered
import Curvature.Exterior.GraphFields.Centre.Length
import Curvature.Exterior.GraphGeometry.Second
import Curvature.Exterior.Interior.Basic

/-!
# Physical second form at the comparison centre

The last step of `st:fd094-1:graph-fields` evaluates the graph fields
at the projection of the source centre. The inverse returns the exact
source point, including on both time faces.
-/

open Metric Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphFields

open Einstein (SpatialVector point)
open Einstein.BottomConstraints (domain mem_domain)
open Initial.Continuity (tensorLength)
open RicciCoordinates (form form_axis)
open Interior (O)
open Sobolev (axis)

variable {p : Parameters} {η τ M H r t : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}

def centreTime (j : ℕ) (t : ℝ) := t / lengthScale (radius j)

def centrePoint (d : Comparison p η f j c τ M C) (t : ℝ) :=
  d.projection (centreTime j t,0)

theorem projection_zero (h : Buffered d H Y) (hr : r ∈ Icc 0 (width f j)) :
    d.projection (r,0) ∈ O (1/32) := by
  have hm := d.projection_motion hr (mem_ball_self (by norm_num))
  rw [sub_zero] at hm
  exact mem_ball_zero_iff.mpr (hm.trans_lt
    ((mul_le_mul_of_nonneg_left hr.2 (zero_le_one.trans d.size)).trans_lt h.short))

theorem centre_time (j : ℕ) (ht : t ∈ Icc 0 f.S) : centreTime j t ∈ Icc 0 (width f j) :=
  ⟨div_nonneg ht.1 (scale_pos (radius_pos j)).le,
    div_le_div_of_nonneg_right ht.2 (scale_pos (radius_pos j)).le⟩

theorem centre_placement (j : ℕ) (c : SpatialVector) (t : ℝ) :
    placement (radius j) c (point (centreTime j t) 0) = point t c := by
  rw [placement_point,centreTime,mul_div_cancel₀ _ (scale_pos (radius_pos j)).ne',smul_zero,
    add_zero]

variable (h : Buffered d H Y) (ht : t ∈ Icc 0 f.S)
include h ht

theorem centre_mem : centrePoint d t ∈ O (1/32) :=
  projection_zero h (centre_time j ht)

private theorem centre_domain : centrePoint d t ∈ O (3/8) :=
  ball_subset_ball (by norm_num : (1:ℝ)/32 ≤ 3/8) (centre_mem h ht)

theorem centre_inverse : Y (centreTime j t,centrePoint d t) = 0 :=
  (h.inverse.unique _ (centre_time j ht) _ (centre_domain h ht) 0
    (mem_ball_self (by norm_num)) rfl).symm

theorem centre_metric (v w : SpatialVector) :
    let r := centreTime j t
    let z := centrePoint d t
    let L := fderiv ℝ (fun y => Y (r,y)) z
    form (d.graphMetric Y r z) v w = form (f.spatial t c) (L v) (L w) := by
  have he := d.graph_metric_pullback h.inverse (centre_time j ht) (centre_domain h ht) v w
  rw [centre_inverse h ht,centre_placement] at he
  exact he

theorem centre_second (v w : SpatialVector) :
    let r := centreTime j t
    let z := centrePoint d t
    let L := fderiv ℝ (fun y => Y (r,y)) z
    form (d.graphSecond Y r z) v w = form (lengthScale (radius j) • f.k t c) (L v) (L w) := by
  intro r z L
  have hd : point r 0 ∈ domain (width f j) univ :=
    mem_domain.mpr ⟨centre_time j ht,mem_univ _⟩
  suffices he : form (d.graphSecond Y r z) =
      (form (lengthScale (radius j) • f.k t c)).bilinearComp L L by rw [he]; rfl
  refine Graph.axis_ext fun i => Graph.axis_ext fun k => ?_
  have hp := d.graph_second_pullback h.inverse (centre_time j ht) (centre_domain h ht)
    (axis i) (axis k)
  rw [centre_inverse h ht,width,Rescale.second (radius_pos j) c d.input.geometry hd,
    centre_placement] at hp
  exact (form_axis _ i k).trans hp

theorem centre_length :
    tensorLength (d.graphMetric Y (centreTime j t)) (d.graphSecond Y (centreTime j t))
      (centrePoint d t) = lengthScale (radius j) * tensorLength (f.spatial t) (f.k t) c :=
  length_pullback ((d.input.patch ht).positive c (mem_univ _))
    (h.spacelike _ (centre_time j ht) _ (centre_domain h ht))
    (d.inverse_invertible h.inverse (centre_time j ht) (centre_domain h ht))
    (scale_pos (radius_pos j)).le (centre_metric h ht) (centre_second h ht)

theorem centre_bound {B : ℝ}
    (hb : ∀ z ∈ O (1/4), ‖d.graphSecond Y (centreTime j t) z‖ ≤ B) :
    tensorLength (f.spatial t) (f.k t) c ≤ 12 * B / lengthScale (radius j) := by
  rw [le_div_iff₀ (scale_pos (radius_pos j)),mul_comm,← centre_length h ht]
  have hz := centre_domain h ht
  have hr := centre_time j ht
  exact (length_le (h.spacelike _ hr _ hz) (h.bounds _ hr _ hz)
    (d.graphSecond Y _ (centrePoint d t))).trans (mul_le_mul_of_nonneg_left
      (hb _ (ball_subset_ball (by norm_num : (1:ℝ)/32 ≤ 1/4) (centre_mem h ht))) (by norm_num))

end Curvature.Exterior.GraphFields
