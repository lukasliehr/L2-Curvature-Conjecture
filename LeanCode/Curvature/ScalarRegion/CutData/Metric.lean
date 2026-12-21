import Curvature.ScalarRegion.CutData.Basic
import Curvature.Bel.GraphInput.Weight
import Curvature.Geometry.Gram

/-!
# Time and graph densities for shifted slices

Definition 124.5 (`st:fm187-1:cut-data`). The time axis inserted
before the three graph columns has determinant one. Replacing it by
the future unit normal gives the same formula for a time slice and
for the tilted graph.
-/

open Filter MeasureTheory Module Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel Bel.BoundaryAlgebra
open Sobolev (axis)

def graphRow (d : ChartSpace →L[ℝ] ℝ) : row :=
  ContinuousLinearMap.fst ℝ ℝ ChartSpace - d.comp GraphInput.proj

theorem graphRow_apply (d : ChartSpace →L[ℝ] ℝ) (Y : ChartPoint) :
    graphRow d Y = Y.1 - d Y.2 := rfl

theorem column_injective (d : ChartSpace →L[ℝ] ℝ) : Function.Injective (column d) :=
  fun _ _ h => congrArg Prod.snd h

namespace CutData

variable (R : CutData) {p : ChartPoint} {x : ChartSpace} {N : ChartPoint}
    {d : ChartSpace →L[ℝ] ℝ}

/-- The optical construction can be localized to any open set in the
chart. Only the time faces are included by relative closure. -/
def optics (W : Set ChartPoint) (ho : IsOpen W) (hs : W ⊆ R.tube) : OpticalChart where
  W := W
  times := R.J
  openW := ho
  closedTimes := isClosed_Icc
  O := W ∩ R.allowed
  restricted := rfl
  unique := by
    rw [inter_comm W]
    exact R.unique_time.inter ho
  g := R.g
  T := R.T
  n := R.n
  density := R.density
  density_eq := rfl
  smoothg := fun p hp => by
    obtain ⟨G,U,hu,hp',hG,he⟩ := R.smoothg p ⟨hs hp.1,hp.2⟩
    exact ⟨G,U,hu,hp',hG,fun _ h => he ⟨⟨hs h.1.1,h.1.2⟩,h.2⟩⟩
  smoothn := fun p hp => by
    obtain ⟨G,U,hu,hp',hG,he⟩ := R.smoothn p ⟨hs hp.1,hp.2⟩
    exact ⟨G,U,hu,hp',hG,fun _ h => he ⟨⟨hs h.1.1,h.1.2⟩,h.2⟩⟩
  lapse_pos := fun p hp => R.lapse p ⟨hs hp.1,hp.2⟩
  unit := fun p hp => R.unit p ⟨hs hp.1,hp.2⟩
  normal := fun p hp => R.normal p ⟨hs hp.1,hp.2⟩
  symmetric := fun _ hp => R.symm ⟨hs hp.1,hp.2⟩
  regular := fun _ hp => R.invertible ⟨hs hp.1,hp.2⟩
  frame := fun p hp => R.frame p ⟨hs hp.1,hp.2⟩

abbrev chart := R.optics R.tube R.open_tube Subset.rfl

theorem ortho_positive (hp : p ∈ R.O) (hu : R.g p N N = -1)
    {Y : ChartPoint} (hy : R.g p N Y = 0) (hn : Y ≠ 0) : 0 < R.g p Y Y := by
  obtain ⟨_,hb⟩ := R.frame p hp
  have hh := hb.observer_pos (R.symm hp) hu hn
  rw [R.symm hp] at hy
  simpa only [Observer.form_apply,ContinuousLinearMap.toBilinForm_apply,hy,mul_zero,add_zero] using hh

theorem spatial_positive (hp : p ∈ R.O) {Y : ChartPoint} (hy : Y.1 = 0)
    (hn : Y ≠ 0) : 0 < R.g p Y Y :=
  R.ortho_positive hp (R.unit p hp) (by rw [R.normal p hp,hy,mul_zero]) hn

theorem negative_time (hp : p ∈ R.O) (hu : R.g p N N = -1)
    (hf : R.g p N (R.T p) < 0) : R.g p N timeAxis < 0 := by
  have hn := R.lapse p hp
  rw [R.symm hp,R.normal p hp] at hf
  have ht : 0 < N.1 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hn.le) h)) hf
  have he : 0 ≤ R.g p (N - N.1 • timeAxis) (N - N.1 • timeAxis) := by
    by_cases hz : N - N.1 • timeAxis = 0
    · rw [hz,map_zero]
    · exact (R.spatial_positive hp (by simp [timeAxis]) hz).le
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hu,
    R.symm hp timeAxis N] at he
  by_contra! h
  nlinarith only [he,mul_nonneg ht.le h,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N.1) (R.timelike p hp).le]

theorem normal_row (ho : ∀ v, R.g p N (column d v) = 0) (Y : ChartPoint) :
    R.g p N Y = R.g p N timeAxis * graphRow d Y := by
  have he : graphRow d Y • timeAxis + column d Y.2 = Y := by
    ext <;> simp [graphRow_apply,timeAxis,column]
  conv_lhs => rw [← he]
  rw [map_add,map_smul,ho,add_zero,smul_eq_mul,mul_comm]

theorem tangent_iff (hp : p ∈ R.O) (hu : R.g p N N = -1)
    (hf : R.g p N (R.T p) < 0) (ho : ∀ v, R.g p N (column d v) = 0)
    (Y : ChartPoint) : R.g p N Y = 0 ↔ ∃ v, column d v = Y := by
  constructor
  · intro hy
    rw [R.normal_row ho,mul_eq_zero] at hy
    have hz := hy.resolve_left (R.negative_time hp hu hf).ne
    exact ⟨Y.2,Prod.ext (sub_eq_zero.mp hz).symm rfl⟩
  · rintro ⟨v,rfl⟩
    exact ho v

theorem column_weight (hp : p ∈ R.O) (hu : R.g p N N = -1)
    (hf : R.g p N (R.T p) < 0) (ho : ∀ v, R.g p N (column d v) = 0) :
    R.density p = -R.g p N timeAxis * areaWeight (R.g p) d := by
  let L := R.chart.flat hp
  let Y := fun i => column d (axis i)
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let B := (R.g p).toBilinForm.comp (column d).toLinearMap (column d).toLinearMap
  have he : Y = (column d).toLinearMap ∘ e := by
    funext i; simp [Y,e,axis]
  have hs : Submodule.span ℝ (range Y) = LinearMap.ker (L N) := by
    rw [he,Set.range_comp,← Submodule.map_span,e.span_eq,Submodule.map_top]
    ext X
    exact (R.tangent_iff hp hu hf ho X).symm
  have hd : 0 < (Matrix.of fun i j => L (Y i) (Y j)).det := by
    have heq : B.toMatrix e = Matrix.of fun i j => L (Y i) (Y j) := by
      ext i j
      rw [he,LinearMap.BilinForm.toMatrix_apply,Matrix.of_apply]
      rfl
    rw [← heq]
    apply gram_det_positive e B (fun u v => R.symm hp (column d u) (column d v))
    exact fun v hv => R.ortho_positive hp hu (ho v)
      ((map_ne_zero_iff _ (column_injective d)).mpr hv)
  have hw : weight L timeAxis Y = R.density p := by
    have hj : GraphInput.proj.comp (column d) = ContinuousLinearMap.id ℝ ChartSpace := rfl
    rw [weight_eq _ Region.basis.orientation Region.dimension,volume_eq _ rfl,volumeIn,
      AlternatingMap.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      Basis.det_apply,GraphInput.det_axis,hj]
    rw [show (ContinuousLinearMap.id ℝ ChartSpace).det = 1 from LinearMap.det_id,abs_one,mul_one]
    rfl
  rw [← hw,weight_eq _ Region.basis.orientation Region.dimension,
    insertion_pairing _ _ N timeAxis N _ hs hu,abs_mul,
    ← weight_eq _ _ Region.dimension,weight_spacelike L _ _ hu (fun _ => ho _) hd.le,
    abs_of_pos (show 0 < -L N timeAxis from neg_pos.mpr (R.negative_time hp hu hf))]
  rfl

theorem leaf_factor (hp : p ∈ R.O) : R.density p = R.n p * R.leafDensity p := by
  have h := R.column_weight hp (R.unit p hp) ((R.unit p hp).trans_lt neg_one_lt_zero)
    (d := 0) (fun v => by rw [R.normal p hp]; simp [column])
  rw [R.normal p hp] at h
  simpa only [leafDensity,timeAxis,mul_one,neg_neg] using h

theorem graph_factor (hx : x ∈ R.B) :
    R.density (R.graph x) = -R.g (R.graph x) (R.T₀ x) timeAxis * R.graphDensity x :=
  R.column_weight (R.graph_sub hx) (R.graph_unit x hx) (R.graph_future x hx)
    (R.graph_ortho x hx)

theorem graphDensity_pos (hx : x ∈ R.B) : 0 < R.graphDensity x := by
  have h := R.density_pos (R.graph_sub hx)
  rw [R.graph_factor hx] at h
  exact pos_of_mul_pos_right h (neg_pos.mpr
    (R.negative_time (R.graph_sub hx) (R.graph_unit x hx) (R.graph_future x hx))).le

end CutData
end Curvature.ScalarRegion
