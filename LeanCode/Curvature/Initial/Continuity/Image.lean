import Curvature.Initial.Continuity.Prefix
import Curvature.Initial.Continuity.Data
import Curvature.Parabolic.Graph.Identities.Coordinates
import Curvature.Measure.ProductVolume

/-!
# Closed image and null end leaves

Definition 45.1(A3), `st:initial-cont:setting`. At a fixed horizontal
point the graph fills exactly the interval between the two heights.
Compactness of the time interval gives continuity of the inverse
even on its two faces. A single graph has zero volume by sections.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity
open Parabolic.Graph

def region (b : ℝ) (f : Label → ℝ) := Parabolic.Graph.image (times b) f
def leaf (s : ℝ) (f : Label → ℝ) := range fun y => Φ f (s,y)

theorem volume_point : MeasurePreserving pointMap (volume.prod volume) volume := by
  let e := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  have he : ⇑pointMap = (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 1)).symm ∘
      Prod.map (id : Plane → Plane) e := by
    funext p
    apply PiLp.ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (point_vertical _ _).trans ((concat_natAdd p.1 (e p.2) (0 : Fin 1)).trans
        (OrthonormalBasis.singleton_repr _ _)).symm
    · exact (point_horizontal _ _ j).trans (concat_castAdd p.1 (e p.2) j).symm
  rw [he]
  exact (measurePreserving_concat 2 1).comp ((MeasurePreserving.id volume).prod e.measurePreserving)

variable {b s : ℝ} {f dt : Label → ℝ}

theorem mem_leaf (x : Ambient) : x ∈ leaf s f ↔ vertical x = f (s,horizontal x) := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [vertical_Φ,horizontal_Φ]
  · intro hx
    refine ⟨horizontal x,?_⟩
    change point (horizontal x) (f (s,horizontal x)) = _
    rw [← hx,point_split]

namespace Prefix
variable (h : Prefix b f dt)
include h

theorem mem_region (x : Ambient) :
    x ∈ region b f ↔ -2 ≤ vertical x ∧ vertical x ≤ f (b,horizontal x) := by
  have h₀ : (-2:ℝ) ∈ times b := left_mem_Icc.mpr h.lower
  have hb : b ∈ times b := right_mem_Icc.mpr h.lower
  have hm := h.time.strictMono h.positive
  constructor
  · rintro ⟨⟨t,y⟩,ht,rfl⟩
    rw [vertical_Φ,horizontal_Φ]
    exact ⟨(h.start y).symm.trans_le ((hm y).monotoneOn h₀ ht.1 ht.1.1),
      (hm y).monotoneOn ht.1 hb ht.1.2⟩
  · intro hx
    have hc : ContinuousOn (fun t => f (t,horizontal x)) (times b) :=
      fun t ht => (h.time.derivative t ht _).continuousWithinAt
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc h.lower hc
      (show vertical x ∈ Icc (f (-2,horizontal x)) (f (b,horizontal x)) by rw [h.start]; exact hx)
    change f (t,horizontal x) = vertical x at he
    exact ⟨(t,horizontal x),⟨ht,trivial⟩,by
      change point (horizontal x) (f (t,horizontal x)) = x
      rw [he,point_split]⟩

theorem closed_region : IsClosed (region b f) := by
  have hc := (slice_continuous h.spatial_regular.continuous
    (right_mem_Icc.mpr h.lower)).comp horizontal.continuous
  rw [show region b f = {x | -2 ≤ vertical x} ∩ {x | vertical x ≤ f (b,horizontal x)} from
    Set.ext h.mem_region]
  exact (isClosed_le continuous_const vertical.continuous).inter
    (isClosed_le vertical.continuous hc)

theorem closed_leaf (hs : s ∈ times b) : IsClosed (leaf s f) := by
  rw [show leaf s f = {x | vertical x = f (s,horizontal x)} from Set.ext mem_leaf]
  exact isClosed_eq vertical.continuous
    ((slice_continuous h.spatial_regular.continuous hs).comp horizontal.continuous)

theorem leaf_zero (g : Field) (hs : s ∈ times b) : dV g (leaf s f) = 0 := by
  apply dV_ac g
  have hm := (h.closed_leaf hs).measurableSet
  rw [← volume_point.map_eq,Measure.map_apply pointMap.continuous.measurable hm,
    Measure.prod_apply (pointMap.continuous.measurable hm)]
  have he (y : Plane) : Prod.mk y ⁻¹' (pointMap ⁻¹' leaf s f) = {f (s,y)} := by
    ext z
    change point y z ∈ leaf s f ↔ z = f (s,y)
    rw [mem_leaf,vertical_point,horizontal_point]
  simp_rw [he,Real.volume_singleton]
  exact lintegral_zero

theorem continuous_inverse : ContinuousOn (labels (times b) f) (region b f) := by
  let L := labels (times b) f
  intro x hx
  have hr : ∀ᶠ z in 𝓝[region b f] x, z ∈ region b f := self_mem_nhdsWithin
  have hm : ∀ᶠ z in 𝓝[region b f] x, L z ∈ box b :=
    hr.mono fun _ hz => labels_mem hz
  have hy : Tendsto (fun z => (L z).2) (𝓝[region b f] x) (𝓝 (horizontal x)) :=
    (horizontal.continuous.continuousWithinAt (x := x)).congr'
      (hr.mono fun _ hz => (labels_horizontal hz).symm)
  have ht : Tendsto (fun z => (L z).1) (𝓝[region b f] x) (𝓝 (L x).1) := by
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (s := times b) (hm.mono fun _ hz => hz.1) ?_
    intro t ht hc
    obtain ⟨p,hp,hp'⟩ := hc.exists_seq_tendsto
    have hl : Tendsto (L ∘ p) atTop (𝓝[box b] (t,horizontal x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hp.prodMk_nhds (hy.comp hp'),hp'.eventually hm⟩
    have hv : ContinuousOn (Φ f) (box b) := pointMap.continuous.comp_continuousOn
      (continuousOn_snd.prodMk h.spatial_regular.continuous)
    have he : Φ f (t,horizontal x) = x :=
      tendsto_nhds_unique ((hv _ ⟨ht,trivial⟩).tendsto.comp hl)
        ((tendsto_nhdsWithin_iff.mp hp').1.congr'
          ((tendsto_nhdsWithin_iff.mp hp').2.mono fun _ hz => (labels_right hz).symm))
    exact congrArg Prod.fst (h.injective ⟨ht,trivial⟩ (labels_mem hx)
      (he.trans (labels_right hx).symm))
  rw [← show (L x).2 = horizontal x from labels_horizontal hx] at hy
  exact ht.prodMk_nhds hy

end Prefix
end Curvature.Initial.Continuity
