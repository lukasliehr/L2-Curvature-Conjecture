import Curvature.Exterior.Column.Match
import Curvature.Exterior.Column.Unscale
import Curvature.Exterior.Column.Agreement
import Curvature.Exterior.Column.Glue
import Curvature.Exterior.Velocity.Christoffel

/-!
# From a canonical development to a comparison chart

For `st:fd094-1:comparison` all columns use the same model and the
same positive scale. The unit maps are obtained independently and the
change of scale is undone before comparing maps along the vertical
segments. The time caps remain in the domain during gluing.
-/

open Filter Metric Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym point spacePart metric eta)
open Einstein.BottomConstraints (domain)
open ModelScales (column)

def delta := min 1 (Registration.SmallGraph.delta 1 (1/100) 1 1)

theorem delta_mem : delta ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min zero_lt_one (Registration.SmallGraph.delta_pos one_pos (by norm_num)
    zero_le_one le_rfl),min_le_left _ _⟩

variable {P : Parameters} {η τ : ℝ} {M : ℕ → ℝ} {f : Fields} {j : ℕ}
    {c : SpatialVector} {G : X → Sym 4} {V : Set X}

variable (d : Input P η f) (dev : Einstein.FixedCylinder.Development τ (f.amplitude j) M
    ((f.scaled (radius j) c).spatial 0) ((f.scaled (radius j) c).k 0) V G)
    (e : ModelData.Matching τ (f.amplitude j) M ((f.scaled (radius j) c).spatial 0) ((f.scaled (radius j) c).k 0) G)
    (hc : ∀ q, 0 < M q)
    (hb : ModelScales.Bounds P.K delta (M 0) (M 1) τ (radius j) η f.S (f.amplitude j))

include dev hc hb in
theorem target_metric :
    ∃ U, Chart.IsMetricOn (metric G) U ∧ target τ ⊆ U := by
  let U := V ∩ G ⁻¹' Einstein.regular
  have ho : IsOpen U := dev.smooth.continuousOn.isOpen_inter_preimage
    dev.opened Einstein.isOpen_regular
  refine ⟨U,Einstein.isMetricOn ho (dev.smooth.mono inter_subset_left) inter_subset_right,
    fun z hz => ⟨ModelData.target_subset dev hz,?_⟩⟩
  have ht : z 0 ∈ Icc (-τ) τ :=
    ⟨(neg_nonpos.mpr (hz.1.1.trans hz.1.2)).trans hz.1.1,hz.1.2⟩
  have h := (ModelData.low dev hc hb ht (x := spacePart z) hz.2).1
  rw [Einstein.point_spacePart] at h
  have hi := (Comparison.close_inverse (h.trans (by norm_num))).1
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (by rw [← Einstein.gram_metric]; exact Chart.gram_det_ne_zero hi _))

include d dev e hc hb

theorem piece {p : SpatialVector} (hp : p ∈ ball (0:SpatialVector) (1/2)) :
    ∃ Z : X → X, Piece (f.scaled (radius j) c) (ball p (column delta (radius j))) (metric G) τ Z := by
  obtain ⟨Y,hY⟩ := unit_map (c := c) d dev e hc hb (min_le_right _ _) hp
  have hl : ∀ z ∈ domain (f.scaled (radius j) c).S univ, (f.scaled (radius j) c).n z ≤ 1 :=
    fun z hz => (d.lapse _ (Rescale.maps_domain _ (radius_pos j) c hz)).2
  exact unscale (f := f.scaled (radius j) c) (d.scaled_data (radius_pos j) c) hl hb.column_mem hp hY

theorem construct (hj : radius P.jIn ≤ radius j) (hcentre : c ∈ buffer (radius j) 0)
    (ht : 0 < τ) :
    Nonempty (Comparison P η f j c τ 2 (fun q => ((q:ℝ)+1)^4 * M q)) := by
  have hg := d.scaled_data (radius_pos j) c
  obtain ⟨U,hu,hsub⟩ := target_metric (c := c) dev hc hb
  have hlocal := fun p (hp : p ∈ ball (0:SpatialVector) (1/2)) => piece (c := c) d dev e hc hb hp
  choose! Z hZ using hlocal
  obtain ⟨W,hw⟩ := glue isOpen_ball hb.column_mem.1 hg.duration Z hZ
    (fun p hp q hq => agreement hg isOpen_ball isOpen_ball hu hsub (hZ p hp) (hZ q hq))
  exact comparison d hj hcentre ht hc dev hw

end Curvature.Exterior.Column
