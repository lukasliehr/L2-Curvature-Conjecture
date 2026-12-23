import Curvature.Geometry.OrientedVolume.Atlas
import Curvature.Optical.FixedFace.Ordinary.SectionRows

/-!
# The orientation of the slab by its adapted frame

For `st:fd109-2:ordinary-data`. The determinant of the spatial adapted frame in a fixed basis is
continuous and never zero on the connected slab, so its sign does not change. The adapted frame
at one point therefore gives constant coordinates in which every adapted frame is positive.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry.NormalSlab
open Atlas (coordinateBasis coordinateBasis_apply differential)
open Bel (ChartPoint ChartSpace)
open NormalFoliation
open NormalFoliation.OrientedVolume (timeFirst det_cons box_basis)
open Projection

local notation "𝓢" => 𝓘(ℝ,ChartSpace)
local notation "𝓐" => 𝓘(ℝ,ℝ × ChartSpace)

variable {S Λ η : ℝ} (B : Lapse.Data S Λ η) {p : ChartPoint}

/-- The spatial part of the adapted frame. -/
def spatialPart (p : ChartPoint) (i : Fin 3) : ChartSpace := (B.e i.succ p).2

include B in
theorem origin_mem : ((0,0) : ChartPoint) ∈ Lapse.slab S :=
  ⟨left_mem_Icc.mpr B.time.1.le,mem_univ _⟩

/-- The spatial adapted frame at the origin of the slab. -/
def referenceBasis : Basis (Fin 3) ℝ ChartSpace := B.leafFrame (origin_mem B)

theorem frame_eq (hp : p ∈ Lapse.slab S) :
    ⇑(B.frame p) = Fin.cons ((B.n p)⁻¹,0) fun i => (0,spatialPart B p i) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (B.adapted p hp).trans rfl
  · exact B.e_succ hp i

theorem frame_det (b : Basis (Fin 3) ℝ ChartSpace) (hp : p ∈ Lapse.slab S) :
    (timeFirst b).det (B.frame p) = (B.n p)⁻¹ * b.det (spatialPart B p) := by
  rw [frame_eq B hp,det_cons]

/-- The adapted frames of the slab have one orientation. -/
theorem reference_positive (hp : p ∈ Lapse.slab S) :
    0 < (referenceBasis B).det (spatialPart B p) := by
  have hc : ContinuousOn (fun p => (referenceBasis B).det (spatialPart B p)) (Lapse.slab S) := by
    have h (i j : Fin 3) : ContinuousOn
        (fun p => (referenceBasis B).toMatrix (spatialPart B p) i j) (Lapse.slab S) :=
      ((referenceBasis B).coord i).continuous_of_finiteDimensional.comp_continuousOn
        (continuous_snd.comp_continuousOn (B.e_smooth j.succ).continuousOn)
    exact continuousOn_iff_continuous_restrict.mpr (Continuous.matrix_det
      (continuous_matrix fun i j => continuousOn_iff_continuous_restrict.mp (h i j)))
  have hn (p) (hp : p ∈ Lapse.slab S) : (referenceBasis B).det (spatialPart B p) ≠ 0 := by
    have h := ((timeFirst (referenceBasis B)).isUnit_det (B.frame p)).ne_zero
    rw [frame_det B _ hp] at h
    exact right_ne_zero_of_mul h
  have h₀ : (referenceBasis B).det (spatialPart B (0,0)) = 1 := by
    rw [show spatialPart B (0,0) = ⇑(referenceBasis B) from
      funext fun i => (B.leafFrame_apply (origin_mem B) i).symm,Basis.det_self]
  have hS : IsPreconnected (Lapse.slab S) := isPreconnected_Icc.prod isPreconnected_univ
  by_contra hneg
  obtain ⟨x,hx,hx₀⟩ := hS.intermediate_value hp (origin_mem B) hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨not_lt.mp hneg,by rw [h₀]; exact zero_le_one⟩)
  exact hn x hx hx₀

theorem frame_orientation (hp : p ∈ Lapse.slab S) :
    (timeFirst (referenceBasis B)).orientation = (B.frame p).orientation := by
  rw [Basis.orientation_eq_iff_det_pos,frame_det B _ hp]
  exact mul_pos (inv_pos.mpr (B.n_pos hp)) (reference_positive B hp)

namespace Charts

variable {B} {K : ℝ} (C : Charts B K)

private theorem coordinate_self (b : Basis (Fin 3) ℝ ChartSpace) (x : ChartSpace)
    (hx : x ∈ (chartAt ChartSpace x).source) :
    coordinateBasis (chart_mem_maximalAtlas (I := 𝓢) (n := ∞) x) hx b = b := by
  refine Basis.eq_of_apply_eq fun i => ?_
  rw [coordinateBasis_apply,ContinuousLinearEquiv.symm_apply_eq]
  refine Eq.symm ?_
  change mfderiv 𝓢 𝓢 (chartAt ChartSpace x) x (b i) = b i
  rw [show ⇑(chartAt ChartSpace x) = id from rfl,mfderiv_id]
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The orientation of the signed data in which the adapted frames are positive. -/
def orientation : C.signed.Oriented where
  basis := referenceBasis B
  fibre q := (B.frame (slabPoint q)).orientation
  local_positive p _ := by
    refine ⟨chartAt ChartSpace p.2,chart_mem_maximalAtlas (I := 𝓢) (n := ∞) p.2,
      Eventually.of_forall fun q => ?_⟩
    have hq : q ∈ (box p.1 (chartAt ChartSpace p.2)).source := by
      rw [box_source]
      exact ⟨mem_univ _,mem_univ _⟩
    refine ⟨hq,?_⟩
    rw [box_basis (referenceBasis B) p.1 (chart_mem_maximalAtlas (I := 𝓢) (n := ∞) p.2) hq]
    refine Eq.trans ?_ (frame_orientation B (slabPoint_mem q))
    exact congrArg (fun b => (timeFirst b).orientation)
      (coordinate_self (referenceBasis B) q.2 (mem_univ _))

end Charts
end Curvature.Optical.FixedFace
