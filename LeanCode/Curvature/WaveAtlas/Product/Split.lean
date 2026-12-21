import Curvature.WaveAtlas.Product.Glue

/-!
# Recovering the smooth lapse and the family of spatial metrics

The ambient coefficients in any product chart determine both the
lapse and all spatial coefficients. The resulting foliation data
recover the original field, with no change of charts or smooth atlas.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Split

open Harmonic (X)
open NormalFoliation (box box_source box_target box_atlas time leaf_deriv Data)
open NormalFoliation.Data (timeField)
open Curvature.Atlas (coefficients_apply)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {a : ℝ} {G : BilinearField A₄ (OpenSlab a Y)}
    {χ : OpenPartialHomeomorph Y X}

open Classical in
def lapse (G : BilinearField A₄ (OpenSlab a Y)) (q : ℝ × Y) :=
  if ht : q.1 ∈ interval a then
    let p : OpenSlab a Y := (⟨q.1,ht⟩,q.2)
    Real.sqrt (-G p (timeField X p) (timeField X p))
  else 0

open Classical in
def spatial (G : BilinearField A₄ (OpenSlab a Y)) (t : ℝ) : BilinearField S Y :=
  if ht : t ∈ interval a then
    inducedField S A₄ (fun x : Y => ((⟨t,ht⟩ : interval a),x)) G
  else 0

omit [IsManifold S ∞ Y] in
theorem lapse_apply (G : BilinearField A₄ (OpenSlab a Y)) (q : OpenSlab a Y) :
    lapse G (q.1.val,q.2) = Real.sqrt (-G q (timeField X q) (timeField X q)) := by
  rw [lapse,dif_pos q.1.property]

omit [IsManifold S ∞ Y] in
theorem spatial_apply (G : BilinearField A₄ (OpenSlab a Y)) (s : interval a) (x : Y)
    (u v : TangentSpace S x) :
    spatial G s.val x u v = G (s,x) (0,u) (0,v) := by
  rw [spatial,dif_pos s.property,inducedField_apply,leaf_deriv,leaf_deriv]
  rfl

variable (h : Split G)
include h

omit [IsManifold S ∞ Y] in
theorem lapse_positive (s : ℝ) (hs : s ∈ interval a) (x : Y) : 0 < lapse G (s,x) := by
  rw [lapse_apply G (⟨s,hs⟩,x)]
  exact Real.sqrt_pos.mpr (neg_pos.mpr (h.negative _))

theorem spatial_chart (s : interval a) (hχ : χ ∈ maximalAtlas S ∞ Y) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => Curvature.Atlas.coefficients χ (spatial G z.1) z.2)
      ((interval a : Set ℝ) ×ˢ χ.target) := by
  let c := box s χ
  have hc := box_atlas s hχ
  rw [← box_target s χ]
  let R : Chart.Form (ℝ × X) →L[ℝ] Chart.Form X :=
    LinearMap.toContinuousLinearMap {
      toFun := pullForm (NormalFoliation.spaceL X)
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  refine (R.contDiff.comp_contDiffOn (h.smooth.chart_metric hc).smooth).congr fun z hz => ?_
  obtain ⟨q,hq,rfl⟩ := c.surjOn hz
  ext u v
  change _ = Curvature.Atlas.coefficients c G (c q) (0,u) (0,v)
  rw [coefficients_apply hc hq,Data.box_inverse s hχ,Data.box_inverse s hχ]
  change Curvature.Atlas.coefficients χ (spatial G q.1.val) (χ q.2) u v = _
  rw [coefficients_apply hχ hq.2,spatial_apply]
  rfl

theorem lapse_chart (s : interval a) (hχ : χ ∈ maximalAtlas S ∞ Y) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => lapse G (z.1,χ.symm z.2))
      ((interval a : Set ℝ) ×ˢ χ.target) := by
  let c := box s χ
  have hc := box_atlas s hχ
  have H := ((h.smooth.chart_metric hc).smooth.clm_apply
    (contDiffOn_const (c := time X))).clm_apply (contDiffOn_const (c := time X))
  have he (q : OpenSlab a Y) (hq : q ∈ c.source) :
      Curvature.Atlas.coefficients c G (c q) (time X) (time X) = G q (timeField X q) (timeField X q) := by
    rw [coefficients_apply hc hq,Data.box_inverse s hχ]
    simp [timeField,time]
    rfl
  rw [← box_target s χ]
  refine (H.neg.sqrt ?_).congr ?_
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := c.surjOn hz
    exact (neg_pos.mpr ((he q hq).trans_lt (h.negative q))).ne'
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := c.surjOn hz
    change lapse G (q.1.val,χ.symm (χ q.2)) =
      Real.sqrt (-(Curvature.Atlas.coefficients c G (c q) (time X) (time X)))
    rw [χ.left_inv hq.2,he q hq,lapse_apply]

theorem riemannian (s : ℝ) (hs : s ∈ interval a) : IsRiemannian S (spatial G s) := by
  let t : interval a := ⟨s,hs⟩
  have hm (x) (u v : TangentSpace S x) : spatial G s x u v = G (t,x) (0,u) (0,v) :=
    spatial_apply G t x u v
  apply isRiemannian_iff_bundle.mpr
  apply (Atlas.smoothEntries_iff_riemannianMetric (finBasis ℝ X) ?_ ?_).mp
  · apply (Atlas.smoothEntries_iff_preferred _).mpr
    intro x
    have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
    have hd : ContDiffOn ℝ ∞ (Curvature.Atlas.coefficients (chartAt X x) (spatial G s)) (chartAt X x).target :=
      (h.spatial_chart t hc).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hy => ⟨hs,hy⟩)
    exact hd.contDiffAt ((chartAt X x).open_target.mem_nhds
      ((chartAt X x).map_source (mem_chart_source X x)))
  · intro x u v
    rw [hm,hm,h.smooth.symm]
  · intro x u hu
    rw [hm]
    exact h.positive (t,x) u hu

def data (h : Split G) (ha : 0 < a) : Data (E := X) (interval a) Y where
  interval := ordConnected_Ioo
  dimension := by simp [Harmonic.X]
  n := lapse G
  h := spatial G
  positive := h.lapse_positive
  riemannian := h.riemannian
  lapse := fun _ hχ => h.lapse_chart (center ha) hχ
  spatial := fun _ hχ => h.spatial_chart (center ha) hχ

theorem recovers (ha : 0 < a) : (h.data ha).metric = G := by
  funext p
  ext u v
  rw [Data.metric_apply,h.block p u v]
  change -(lapse G (p.1.val,p.2))^2 * _ * _ + spatial G p.1.val p.2 _ _ = _
  rw [lapse_apply,Real.sq_sqrt (neg_pos.mpr (h.negative p)).le,neg_neg,spatial_apply]

end Curvature.WaveAtlas.Split
