import Curvature.Geometry.ChartChange
import Curvature.Optical.FixedFace.Current.Frame
import Curvature.Optical.FixedFace.Null

/-!
# The adapted frame of a leaf in the full chart

For `st:fd109-1:cutoff-flux`. The chart `Φ_t` pulls the leaf metric and the adapted spatial frame
back to the coordinates `(w,y)`, with `w = U`. On the half leaf `w ≤ v` this is a smooth
orthonormal frame up to the face. Its derivatives and its connection coefficients are those of
the leaf at the image point, by the transformation law of the Christoffel symbols.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base)
open Heat.Plane (X)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) {t : ℝ} {v : ℝ} {z : Base}

/-- The coordinates of the half leaf `{U ≤ v}`. -/
abbrev half (v : ℝ) : Set Base := ProductDivergence.domain 2 (Iic v)

/-- The point of the slab at time `t` with leaf coordinates `z = (w,y)`. -/
def onLeaf (t : ℝ) (z : Base) : ChartPoint := (t,C.Φ t z)

/-- The leaf metric in the coordinates `(w,y)`. -/
def leafForm (t : ℝ) (z : Base) : Form Base :=
  pullForm (fderiv ℝ (C.Φ t) z) (B.g (C.onLeaf t z))

/-- The adapted spatial frame in the coordinates `(w,y)`. -/
def leafFrame (t : ℝ) (i : Fin 3) (z : Base) : Base :=
  (fderiv ℝ (C.Φ t) z).inverse (B.e i.succ (C.onLeaf t z)).2

theorem leafForm_apply (u w : Base) : C.leafForm t z u w =
    B.g (C.onLeaf t z) (fderiv ℝ (C.Φ t) z u) (fderiv ℝ (C.Φ t) z w) := rfl

theorem push_leafFrame (i : Fin 3) :
    fderiv ℝ (C.Φ t) z (C.leafFrame t i z) = (B.e i.succ (C.onLeaf t z)).2 :=
  (C.slice_invertible t z).self_apply_inverse _

theorem slice_contDiff (t : ℝ) : ContDiff ℝ ∞ (C.Φ t) := (C.Φ t).contMDiff.contDiff

theorem slice_fderiv (t : ℝ) : ContDiff ℝ ∞ (fderiv ℝ (C.Φ t)) :=
  (C.slice_contDiff t).fderiv_right (by simp)

theorem onLeaf_smooth (t : ℝ) : ContDiff ℝ ∞ (C.onLeaf t) :=
  contDiff_const.prodMk (C.slice_contDiff t)

theorem half_unique (v : ℝ) : UniqueDiffOn ℝ (half v) :=
  ProductDivergence.unique (uniqueDiffOn_Iic v)

theorem half_dense (v : ℝ) : half v ⊆ closure (interior (half v)) := by
  rw [interior_prod_eq,closure_prod_eq,interior_Iic,closure_Iio,interior_univ,closure_univ]

theorem frame_metric {p : ChartPoint} (hp : p ∈ Lapse.slab S) (i j : Fin 3) :
    B.g p (B.e i.succ p).2 (B.e j.succ p).2 = if i = j then 1 else 0 := by
  have h := B.frame_pair hp i.succ j.succ
  rw [B.e_succ hp i,B.e_succ hp j,slice_metric,Connection.sign_succ] at h
  simpa only [Fin.succ_inj] using h

variable (ht : t ∈ Icc 0 S)
include ht

theorem onLeaf_mem (z : Base) : C.onLeaf t z ∈ Lapse.slab S := ⟨ht,mem_univ _⟩

theorem comp_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPoint → F}
    (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) : ContDiff ℝ ∞ fun z => f (C.onLeaf t z) := by
  rw [← contDiffOn_univ]
  exact hf.comp (C.onLeaf_smooth t).contDiffOn fun z _ => C.onLeaf_mem ht z

theorem leafForm_smooth : ContDiff ℝ ∞ (C.leafForm t) := by
  have hg := C.comp_smooth ht (Lapse.Framed.regular B.smooth_g)
  exact ((ContinuousLinearMap.compL ℝ Base ChartSpace ℝ).flip.contDiff.comp
    (C.slice_fderiv t)).clm_comp (hg.clm_comp (C.slice_fderiv t))

theorem leafFrame_smooth (i : Fin 3) : ContDiff ℝ ∞ (C.leafFrame t i) := by
  have hi : ContDiff ℝ ∞ fun z => (fderiv ℝ (C.Φ t) z).inverse := contDiff_iff_contDiffAt.mpr
    fun z => ((C.slice_invertible t z).contDiffAt_map_inverse).comp z (C.slice_fderiv t).contDiffAt
  exact hi.clm_apply (C.comp_smooth ht (B.e_snd_smooth i))

theorem leafForm_symm (z u w : Base) : C.leafForm t z u w = C.leafForm t z w u :=
  B.symmetric _ (C.onLeaf_mem ht z) _ _

theorem leafForm_pos (z : Base) {u : Base} (hu : u ≠ 0) : 0 < C.leafForm t z u u := by
  refine B.positive (C.onLeaf_mem ht z) _ fun h => hu ?_
  exact (C.slice_invertible t z).injective (h.trans (map_zero _).symm)

/-- The adapted frame is a smooth orthonormal frame of the half leaf, up to the face. -/
theorem leaf_faceFrame (v : ℝ) : FaceFrame (C.leafForm t) (half v) (C.leafFrame t) where
  unique := half_unique v
  dense := half_dense v
  metric := ⟨(C.leafForm_smooth ht).contDiffOn,fun z _ => C.leafForm_symm ht z,
    fun z _ _ => C.leafForm_pos ht z⟩
  smooth i := (C.leafFrame_smooth ht i).contDiffOn
  ortho z _ i j := by
    rw [leafForm_apply,push_leafFrame,push_leafFrame,frame_metric (C.onLeaf_mem ht z)]
  dim := by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]

/-- The derivative of a function of the slab along the leaf coordinates. -/
theorem onLeaf_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPoint → F}
    (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) (z u : Base) :
    fderiv ℝ (fun z => f (C.onLeaf t z)) z u =
      fderivWithin ℝ f (Lapse.slab S) (C.onLeaf t z) (0,fderiv ℝ (C.Φ t) z u) := by
  have h₁ := ((hf _ (C.onLeaf_mem ht z)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h₂ : HasFDerivAt (C.onLeaf t) ((0 : Base →L[ℝ] ℝ).prod (fderiv ℝ (C.Φ t) z)) z :=
    (hasFDerivAt_const t z).prodMk
      ((C.slice_contDiff t).differentiable (by simp) z).hasFDerivAt
  have h₃ := h₁.comp (s := univ) z h₂.hasFDerivWithinAt fun y _ => C.onLeaf_mem ht y
  rw [hasFDerivWithinAt_univ] at h₃
  exact DFunLike.congr_fun h₃.fderiv u

omit ht in
theorem within_half {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Base → F}
    (hf : ContDiff ℝ ∞ f) (hz : z ∈ half v) : fderivWithin ℝ f (half v) z = fderiv ℝ f z :=
  fderivWithin_eq_fderiv (half_unique v z hz) (hf.differentiable (by simp) z)

theorem along_leaf {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Lapse.slab S)) (hz : z ∈ half v)
    (i : Fin 3) : along (half v) (C.leafFrame t) (fun z => f (C.onLeaf t z)) i z =
      B.ds f i (C.onLeaf t z) := by
  rw [along,within_half (C.comp_smooth ht hf) hz,C.onLeaf_deriv ht hf,push_leafFrame,
    ← B.e_succ (C.onLeaf_mem ht z)]
  rfl

theorem leaf_pullback :
    Chart.MetricPullbackOn (C.Φ t) (C.leafForm t) (B.leafMetric t) univ univ univ where
  source := ⟨isOpen_univ,(C.leafForm_smooth ht).contDiffOn,fun z _ => C.leafForm_symm ht z,
    fun z _ => (C.leaf_faceFrame ht z.1).invertible (mk_mem_prod self_mem_Iic (mem_univ _))⟩
  target := CoordinateDensity.metric_on (d := 3) (B.leaf_riemannian ht)
  smooth := (C.slice_contDiff t).contDiffOn
  unique := uniqueDiffOn_univ
  subset := subset_rfl
  mapsTo := mapsTo_univ _ _
  dim := by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  metric _ _ _ _ := rfl

/-- The connection of the coordinate metric is the leaf connection of the adapted frame. -/
theorem push_cov (hz : z ∈ half v) (i j : Fin 3) : fderiv ℝ (C.Φ t) z
    (Chart.covWithin (C.leafForm t) (half v) (C.leafFrame t j) z (C.leafFrame t i z)) =
      ∑ m : Fin 3, B.A i.succ (C.onLeaf t z) m.succ j.succ • (B.e m.succ (C.onLeaf t z)).2 := by
  have hp := C.onLeaf_mem ht z
  have h₁ : Chart.connectionWithin (C.leafForm t) (half v) z =
      Chart.christoffel (C.leafForm t) z := by
    rw [Chart.connectionWithin,within_half (C.leafForm_smooth ht) hz]
    rfl
  have h₂ := (C.leaf_pullback ht).christoffel_map (mem_univ z) (C.leafFrame t i z)
    (C.leafFrame t j z)
  have h₃ : fderiv ℝ (C.Φ t) z (fderiv ℝ (C.leafFrame t j) z (C.leafFrame t i z)) +
      fderiv ℝ (fderiv ℝ (C.Φ t)) z (C.leafFrame t i z) (C.leafFrame t j z) =
        (fderivWithin ℝ (B.e j.succ) (Lapse.slab S) (C.onLeaf t z)
          (B.e i.succ (C.onLeaf t z))).2 := by
    have hl := (((C.slice_fderiv t).differentiable (by simp) z).hasFDerivAt.clm_apply
      ((C.leafFrame_smooth ht j).differentiable (by simp) z).hasFDerivAt).fderiv
    have he : (fun y => fderiv ℝ (C.Φ t) y (C.leafFrame t j y)) =
        fun y => (B.e j.succ (C.onLeaf t y)).2 := funext fun y => C.push_leafFrame j
    rw [he] at hl
    have hr := C.onLeaf_deriv ht (B.e_snd_smooth j) z (C.leafFrame t i z)
    rw [push_leafFrame,← B.e_succ hp] at hr
    have hd := ((B.e_smooth j.succ _ hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hs := ((ContinuousLinearMap.snd ℝ ℝ ChartSpace).hasFDerivAt.comp_hasFDerivWithinAt _
      hd).fderivWithin (B.unique _ hp)
    refine (DFunLike.congr_fun hl (C.leafFrame t i z)).symm.trans (hr.trans ?_)
    exact DFunLike.congr_fun hs _
  rw [Chart.covWithin_apply,h₁,within_half (C.leafFrame_smooth ht j) hz,map_add,h₂,
    ← add_assoc,h₃,push_leafFrame,push_leafFrame]
  exact B.leaf_frame hp i j

theorem conn_leaf (hz : z ∈ half v) (i l j : Fin 3) :
    conn (C.leafForm t) (half v) (C.leafFrame t) i l j z =
      B.A i.succ (C.onLeaf t z) l.succ j.succ := by
  rw [conn,leafForm_apply,C.push_cov ht hz,push_leafFrame]
  simp only [map_sum,map_smul,sum_apply,smul_apply,frame_metric (C.onLeaf_mem ht z),smul_eq_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end Curvature.Optical.FixedFace.Charts
