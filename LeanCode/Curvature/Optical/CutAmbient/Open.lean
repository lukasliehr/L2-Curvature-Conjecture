import Curvature.Optical.CutAmbient.Box
import Curvature.Geometry.NormalWave.Coordinates

/-!
# Ambient boxes for open normal optical data

The chart can be any maximal-atlas spatial chart through the point.
The vector identities use the differential of the original product
chart, so the resulting extensions represent the intrinsic fields.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative

open NormalFoliation Chart Atlas CutAmbient

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)} (f : Negative a O)
    {χ : OpenPartialHomeomorph M E} {p q : I × M}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

theorem phase_coords (t : I) (hχ : χ ∈ maximalAtlas S ∞ M) :
    ContDiffOn ℝ ∞ (f.U ∘ (box t χ).symm)
      ((box t χ).target ∩ (box t χ).symm ⁻¹' O) :=
  contMDiffOn_iff_contDiffOn.mp (f.smooth.comp
    ((contMDiffOn_symm_of_mem_maximalAtlas (box_atlas t hχ)).mono inter_subset_left)
    inter_subset_right)

private theorem phase_diff (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    (hq : q ∈ O) (hx : q ∈ (box t χ).source) :
    DifferentiableAt ℝ (f.U ∘ (box t χ).symm) (box t χ q) :=
  ((f.phase_coords t hχ).contDiffAt (((box t χ).isOpen_inter_preimage_symm f.isOpen).mem_nhds
    ⟨(box t χ).map_source hx,by rwa [mem_preimage,(box t χ).left_inv hx]⟩)).differentiableAt
      (by simp)

theorem time_in_box (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    (hq : q ∈ O) (hx : q ∈ (box t χ).source) :
    act a.T f.U q = (a.lapseIn χ (box t χ q))⁻¹ *
      fderiv ℝ (f.U ∘ (box t χ).symm) (box t χ q) (time E) := by
  have he : f.U =ᶠ[𝓝 q] (f.U ∘ (box t χ).symm) ∘ box t χ := by
    filter_upwards [(box t χ).open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply,(box t χ).left_inv hy]
  rw [act_coord (box_atlas t hχ) hx he (f.phase_diff t hχ hq hx),
    a.T_coordinates t hχ hx,NormalFoliation.normal,map_smul,smul_eq_mul]

theorem gradU_in_box (t : I) (hχ : χ ∈ maximalAtlas S ∞ M)
    (hq : q ∈ O) (hx : q ∈ (box t χ).source) :
    differential hχ hx.2 (f.gradU q) =
      grad (a.spatialIn χ) (f.U ∘ (box t χ).symm) (box t χ q) := by
  let u := fun x => f.U (q.1,x)
  have hd : MDifferentiableAt S 𝓘(ℝ,ℝ) u q.2 :=
    ((f.smooth.contMDiffAt (f.isOpen.mem_nhds hq)).mdifferentiableAt (by simp)).comp q.2
      ((leaf_smooth q.1 q.2).mdifferentiableAt (by simp))
  have hg := (a.riemannian _ q.1.property).toSmoothMetric.scalarGradient_coords hχ hx.2 hd
  have ht : (chartAt ℝ t).symm q.1.val = q.1 :=
    (chartAt ℝ t).left_inv (show q.1 ∈ (chartAt ℝ t).source by rw [time_source]; trivial)
  have he : slice (f.U ∘ (box t χ).symm) (box t χ q).1 = u ∘ χ.symm := by
    funext y
    change f.U ((chartAt ℝ t).symm q.1.val,χ.symm y) = f.U (q.1,χ.symm y)
    rw [ht]
  rw [vectorCoords_apply hχ hx.2,scalarGradient] at hg
  rw [grad,spatialD,← slice_derivative (f.phase_diff t hχ hq hx),he]
  exact hg

/-- All representatives on this box are obtained by restriction from
the product chart. In particular its entire coordinate image is physical. -/
structure InBox (f : Negative a O) (t : I) (χ : OpenPartialHomeomorph M E)
    (D : Box E) : Prop where
  chart : χ ∈ maximalAtlas S ∞ M
  target : D.W ⊆ (box t χ).target ∩ (box t χ).symm ⁻¹' O
  lapse : D.n = a.lapseIn χ
  spatial : D.h = a.spatialIn χ
  ambient : D.g = coefficients (box t χ) a.metric
  phase : D.U = f.U ∘ (box t χ).symm

/-- The open-data case of `st:ff098-1:ambient`. -/
theorem ambient_box (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ O) (hx : p.2 ∈ χ.source) :
    ∃ D : Box E, box p.1 χ p ∈ D.W ∧ f.InBox p.1 χ D := by
  let t := p.1
  let φ := box t χ
  have hm : p ∈ φ.source := by rw [show φ = _ from rfl,box_source]; exact ⟨mem_univ _,hx⟩
  have ho := φ.isOpen_inter_preimage_symm f.isOpen
  have hz : φ p ∈ φ.target ∩ φ.symm ⁻¹' O :=
    ⟨φ.map_source hm,by rwa [mem_preimage,φ.left_inv hm]⟩
  obtain ⟨J,Y,hJ,hj,hY,hy,hs⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds hz)
  have hb : J ×ˢ Y ⊆ (I : Set ℝ) ×ˢ χ.target :=
    fun _ h => (box_target t χ).subset (hs h).1
  have H := a.block t hχ
  have H' : NormalFoliation.Block (J ×ˢ Y) (a.lapseIn χ) (a.spatialIn χ)
      (coefficients φ a.metric) :=
    ⟨H.ambient.mono (hJ.prod hY) hb,H.lapse.mono hb,fun z h => H.positive z (hb h),
      H.spatial.mono hb,fun z h => H.spacelike z (hb h),fun z h => H.block z (hb h)⟩
  have hn : ∀ z ∈ J ×ˢ Y, (a.lapseIn χ z)⁻¹ *
      fderiv ℝ (f.U ∘ φ.symm) z (time E) < 0 := by
    intro z h
    obtain ⟨q,hq,rfl⟩ := φ.surjOn (hs h).1
    have hu : q ∈ O := by
      have hh := (hs h).2
      rwa [mem_preimage,φ.left_inv hq] at hh
    exact (f.time_in_box t hχ hu hq) ▸ f.negative q hu
  exact ⟨⟨f.dimension,J,Y,hJ,hY,_,_,_,_,H',(f.phase_coords t hχ).mono hs,hn⟩,
    ⟨hj,hy⟩,hχ,hs,rfl,rfl,rfl,rfl⟩

namespace InBox

variable {f} {t : I} {D : Box E} (h : f.InBox t χ D)
include h

theorem domain (hq : ((q.1:ℝ),q.2) ∈ D.domain χ) : q ∈ O := by
  have hx : q ∈ (box t χ).source := by rw [box_source]; exact ⟨mem_univ _,hq.2.1⟩
  have ho := (h.target (show box t χ q ∈ D.W from ⟨hq.1,hq.2.2⟩)).2
  rwa [mem_preimage,(box t χ).left_inv hx] at ho

theorem vacuum {z : ℝ × E} (hz : z ∈ D.W) : ricci D.g z = 0 := by
  obtain ⟨q,hq,rfl⟩ := (box t χ).surjOn (h.target hz).1
  rw [h.ambient]
  exact a.vacuum_inChart t h.chart hq (f.vacuum q)

theorem values (hq : q ∈ (box t χ).source) (hz : box t χ q ∈ D.W) :
    D.b (box t χ q) = f.b q ∧
    space (D.V (box t χ q)) = differential (box_atlas t h.chart) hq (f.V q) ∧
    D.L (box t χ q) = differential (box_atlas t h.chart) hq (f.L q) ∧
    D.B (box t χ q) = differential (box_atlas t h.chart) hq (f.B q) ∧
    Real.log (D.b (box t χ q)) = Real.log (f.b q) := by
  have hu : q ∈ O := h.domain (q := q) ⟨hz.1,hq.2,hz.2⟩
  have hb : D.b (box t χ q) = f.b q := by
    rw [Box.b,Box.TU,h.lapse,h.phase,f.b_eq,f.time_in_box t h.chart hu hq]
  have hv : space (D.V (box t χ q)) = differential (box_atlas t h.chart) hq (f.V q) := by
    rw [Box.V,hb,h.spatial,h.phase,← f.gradU_in_box t h.chart hu hq,
      box_deriv t h.chart hq,f.V_eq hu]
    exact Prod.ext rfl (map_smul (differential h.chart hq.2) _ _).symm
  have ht : D.T (box t χ q) = differential (box_atlas t h.chart) hq (a.T q) := by
    rw [D.T_eq,h.lapse,a.T_coordinates t h.chart hq]
  refine ⟨hb,hv,?_,?_,congrArg Real.log hb⟩
  · change D.L _ = differential _ _ (a.T q + f.V q)
    rw [D.L_eq,map_add,ht,hv]
  · change D.B _ = differential _ _ (a.T q - f.V q)
    rw [D.B_eq,map_sub,ht,hv]

end InBox
end Curvature.Optical.Negative
