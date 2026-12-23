import Curvature.Geometry.OrientedVolume.Atlas
import Curvature.Optical.AngularGeometry.SlabOrientation
import Curvature.Optical.Lapse.Leaf.Regular

/-!
# The orientation of a framed product

For `st:fd152-2:inputs`. The determinant of the adapted frame in a fixed basis is continuous and
nowhere zero on the connected slab. The frame therefore defines one orientation, in which constant
Cartesian coordinates of suitable sign are positive.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.Provisional

open Atlas (coordinateBasis_apply)
open Bel (ChartPoint ChartSpace)
open NormalFoliation.OrientedVolume (timeFirst det_cons)
open Optical.Lapse (Framed slab)

variable {S : ℝ} (B : Framed S) {z : ChartPoint}

/-- The spatial components of the adapted frame. -/
def spatialFrame (z : ChartPoint) (i : Fin 3) : ChartSpace := (B.e i.succ z).2

include B in
theorem origin_slab : ((0,0) : ChartPoint) ∈ slab S := ⟨left_mem_Icc.mpr B.length.le,mem_univ _⟩

/-- The spatial frame at the origin. -/
def originFrame : Basis (Fin 3) ℝ ChartSpace := B.leafFrame (origin_slab B)

theorem frame_determinant (b : Basis (Fin 3) ℝ ChartSpace) (hz : z ∈ slab S) :
    (timeFirst b).det (B.frame z) = (B.n z)⁻¹ * b.det (spatialFrame B z) := by
  have h : ⇑(B.frame z) = Fin.cons ((B.n z)⁻¹,0) fun i => (0,spatialFrame B z i) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (B.adapted z hz).trans rfl
    · exact B.frame_succ hz i
  rw [h,det_cons]

/-- The determinant of the spatial frame does not change sign on the slab. -/
theorem spatial_positive (hz : z ∈ slab S) : 0 < (originFrame B).det (spatialFrame B z) := by
  have hc : ContinuousOn (fun z => (originFrame B).det (spatialFrame B z)) (slab S) := by
    have h (i j : Fin 3) : ContinuousOn
        (fun z => (originFrame B).toMatrix (spatialFrame B z) i j) (slab S) :=
      ((originFrame B).coord i).continuous_of_finiteDimensional.comp_continuousOn
        (continuous_snd.comp_continuousOn (B.e_smooth j.succ).continuousOn)
    exact continuousOn_iff_continuous_restrict.mpr (Continuous.matrix_det
      (continuous_matrix fun i j => continuousOn_iff_continuous_restrict.mp (h i j)))
  have hn (z) (hz : z ∈ slab S) : (originFrame B).det (spatialFrame B z) ≠ 0 := by
    have h := ((timeFirst (originFrame B)).isUnit_det (B.frame z)).ne_zero
    rw [frame_determinant B _ hz] at h
    exact right_ne_zero_of_mul h
  have h₀ : (originFrame B).det (spatialFrame B (0,0)) = 1 := by
    rw [show spatialFrame B (0,0) = ⇑(originFrame B) from
      funext fun i => (B.leafFrame_apply (origin_slab B) i).symm,Basis.det_self]
  have hS : IsPreconnected (slab S) := isPreconnected_Icc.prod isPreconnected_univ
  by_contra hneg
  obtain ⟨x,hx,hx₀⟩ := hS.intermediate_value hz (origin_slab B) hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨not_lt.mp hneg,by rw [h₀]; exact zero_le_one⟩)
  exact hn x hx hx₀

theorem frame_oriented (hz : z ∈ slab S) :
    (timeFirst (originFrame B)).orientation = (B.frame z).orientation := by
  rw [Basis.orientation_eq_iff_det_pos,frame_determinant B _ hz]
  exact mul_pos (inv_pos.mpr (B.n_pos hz)) (spatial_positive B hz)

/-- The orientation of the product in which every adapted frame is positive. -/
def oriented : B.product.Oriented where
  basis := originFrame B
  fibre z := (B.frame z).orientation
  local_positive p _ := by
    refine ⟨chartAt ChartSpace p.2,chart_mem_maximalAtlas p.2,mem_chart_source _ _,?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    refine ⟨mem_univ _,?_⟩
    refine Eq.trans ?_ (frame_oriented B ⟨hq.1,mem_univ _⟩)
    refine congrArg (fun b : Basis (Fin 3) ℝ ChartSpace => (timeFirst b).orientation) ?_
    refine Basis.eq_of_apply_eq fun i => ?_
    rw [coordinateBasis_apply,ContinuousLinearEquiv.symm_apply_eq]
    refine Eq.symm ?_
    change mfderiv 𝓘(ℝ,ChartSpace) 𝓘(ℝ,ChartSpace) (chartAt ChartSpace p.2) q.2 _ = _
    rw [show ⇑(chartAt ChartSpace p.2) = id from rfl,mfderiv_id]
    rfl

end Curvature.Strategy.Provisional
