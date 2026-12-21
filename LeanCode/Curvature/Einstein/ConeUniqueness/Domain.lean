import Curvature.Einstein.Ricci
import Curvature.Einstein.Spacetime
import Curvature.Wave.FinitePropagation

/-!
# Signed cones in spacetime

For `st:a3-end-wave:cones`, use one half-space and its relative
neighbourhoods for either orientation. The comparison with the
first-order wave system uses nonnegative time, with the time column
of the coordinate change multiplied by the chosen sign.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cone
open Wave (Eucl Point)
open Sobolev (axis)

structure Data where
  center : Eucl 3
  speed : ℝ
  radius : ℝ
  height : ℝ
  sign : ℝ
  speed_pos : 0 < speed
  radius_pos : 0 < radius
  time : 0 ≤ height
  short : height < radius / speed
  orientation : sign = -1 ∨ sign = 1

namespace Data
variable (K : Data)

/-- The closed spacetime cone, including the base and terminal slice. -/
def closed : Set X :=
  {x | K.sign * x 0 ∈ Icc 0 K.height ∧
    dist (spacePart x) K.center ≤ K.radius - K.speed * |x 0|}

def side : Set X := {x | 0 ≤ K.sign * x 0}

def forward : Set (Point 3) := Wave.cone K.height K.radius K.speed K.center
def forwardClosed : Set (Point 3) := Wave.closedCone K.height K.radius K.speed K.center

def reflect : Point 3 →L[ℝ] X :=
  spacetime.toContinuousLinearMap.comp
    ((K.sign • ContinuousLinearMap.fst ℝ ℝ (Eucl 3)).prod
      (ContinuousLinearMap.snd ℝ ℝ (Eucl 3)))

theorem reflect_apply (p : Point 3) : K.reflect p = point (K.sign * p.1) p.2 := rfl
theorem sign_sq : K.sign * K.sign = 1 := by rcases K.orientation with h|h <;> norm_num [h]
theorem abs_sign : |K.sign| = 1 := by rcases K.orientation with h|h <;> norm_num [h]

theorem reflect_zero (y : Eucl 3) : K.reflect (0,y) = point 0 y := by
  rw [reflect_apply]; simp

theorem reflect_time : K.reflect (1,0) = K.sign • axis 0 := by
  rw [← spacetime_time,← map_smul]
  simp [reflect_apply]

theorem reflect_space (j : Fin 3) : K.reflect (0,axis j) = axis j.succ := by
  rw [reflect_zero]
  exact spacetime_space j

theorem reflect_involutive (x : X) :
    K.reflect (K.sign * x 0,spacePart x) = x := by
  simp only [reflect_apply,← mul_assoc,K.sign_sq,one_mul,point_spacePart]

theorem reflect_closed (p : Point 3) : K.reflect p ∈ K.closed ↔ p ∈ K.forwardClosed := by
  simp only [closed,mem_setOf,reflect_apply,point_time,spacePart_point,← mul_assoc,K.sign_sq,one_mul,
    abs_mul,K.abs_sign,forwardClosed,Wave.closedCone]
  exact and_congr_right fun hp => by rw [abs_of_nonneg hp.1,dist_eq_norm]

theorem closed_side : K.closed ⊆ K.side := fun _ hx => hx.1.1

theorem reflect_maps : MapsTo K.reflect K.forwardClosed K.closed :=
  fun p hp => (K.reflect_closed p).mpr hp

theorem forward_subset : K.forward ⊆ K.forwardClosed := fun _ hp => ⟨hp.1,hp.2.le⟩

theorem base_mem {y : Eucl 3} (hy : y ∈ closedBall K.center K.radius) :
    point 0 y ∈ K.closed := by
  simp only [closed,mem_setOf,point_time,mul_zero,spacePart_point,abs_zero,sub_zero]
  exact ⟨⟨le_rfl,K.time⟩,hy⟩

theorem relative_open : Wave.RelOpen K.height K.forward :=
  Wave.relOpen_cone _ _ _ _

theorem radius_at {s : ℝ} (hs : s ∈ Icc 0 K.height) : 0 < K.radius - K.speed*s := by
  rw [sub_pos,mul_comm,← lt_div_iff₀ K.speed_pos]
  exact hs.2.trans_lt K.short

theorem side_convex : Convex ℝ K.side :=
  (convex_Ici (0:ℝ)).linear_preimage
    ((K.sign • (EuclideanSpace.proj 0 : X →L[ℝ] ℝ)).toLinearMap)

theorem side_interior_nonempty : (interior K.side).Nonempty := by
  have hc : Continuous (fun x : X => K.sign * x 0) :=
    continuous_const.mul (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous
  have hs : {x : X | 0 < K.sign * x 0} ⊆ K.side := fun x hx => (show (0:ℝ) < K.sign * x 0 from hx).le
  refine ⟨point K.sign 0,interior_maximal hs (isOpen_lt continuous_const hc) ?_⟩
  simp [K.sign_sq]

theorem side_uniqueDiff : UniqueDiffOn ℝ K.side :=
  uniqueDiffOn_convex K.side_convex K.side_interior_nonempty

theorem side_closure : K.side ⊆ closure (interior K.side) := by
  rw [K.side_convex.closure_interior_eq_closure_of_nonempty_interior K.side_interior_nonempty]
  exact subset_closure

theorem uniqueDiff {W : Set X} (ho : IsOpen W) : UniqueDiffOn ℝ (K.side ∩ W) :=
  K.side_uniqueDiff.inter ho

theorem dense {W : Set X} (ho : IsOpen W) : K.side ∩ W ⊆ closure (interior (K.side ∩ W)) := by
  rw [interior_inter,ho.interior_eq]
  exact (inter_subset_inter_left _ K.side_closure).trans ho.closure_inter

end Data
end Curvature.Einstein.Cone
