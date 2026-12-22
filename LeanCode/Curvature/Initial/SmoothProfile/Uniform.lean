import Curvature.Initial.SmoothProfile.Hessian
import Curvature.Initial.SmoothProfile.Mixed

/-!
# A single profile constant before the geometric input
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open scoped ENNReal

theorem before (P : Parameters) (W : Word) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ε : ℝ}, ∀ D : Input P ε, BoundsBeforeNormalization D W C := by
  obtain ⟨K,h⟩ := control W
  let L := lowCost P.C K
  let M := angularCost P.C K
  let H := mixedCost P.C K
  let T := spatialCost P.C K
  let J := hessianCost P.C K
  let S : Finset ℝ := {1,5*K,5*K+L,L,M,H,T,J}
  obtain ⟨C,hC⟩ := S.finite_toSet.bddAbove
  have hc : 1 ≤ C := hC (by simp [S])
  have hl : L ≤ C := hC (by simp [S])
  have hm : M ≤ C := hC (by simp [S])
  have hh : H ≤ C := hC (by simp [S])
  have ht : T ≤ C := hC (by simp [S])
  have hj : J ≤ C := hC (by simp [S])
  have hb : 5*K ≤ C := hC (by simp [S])
  have ha : 5*K+L ≤ C := hC (by simp [S])
  have hL : 0 ≤ L := by
    have := h.pos
    have := P.pos
    have := PacketSobolev.cost_pos P.one
    unfold L lowCost
    positivity
  refine ⟨C,hc,?_⟩
  intro ε D
  have hε := D.small.1.le
  have hv := (W.size D.small).1
  have hp := hε.trans hv
  have he {A : ℝ} (hA : A ≤ C) : ENNReal.ofReal (A * ε) ≤ ENNReal.ofReal (C * ε) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA hε)
  refine {
    one := hc
    domain := fun x w => Z_mem D w x
    smooth := amplitude_smooth D W
    off := fun x w => off D W w x
    background := fun w => (h.background D w).trans (mul_le_mul_of_nonneg_right hb hp)
    value := ?_
    low := fun x w => (h.low D w x).trans (mul_le_mul_of_nonneg_right hl hε)
    angular := fun x w => (h.angular D w x).trans (mul_le_mul_of_nonneg_right hm hε)
    mixed := fun w => (mixed_bound D w h).trans (he hh)
    two := fun w => (spatial_two D w h).trans (he ht)
    four := fun w => (spatial_four D w h).trans (he ht)
    leaf := fun w => (spatial_leaf D w h).trans (he ht)
    hessian := fun w => (hessian D w h).trans (he hj) }
  intro x w
  have hb' : ‖W.background w‖ ≤ 5*K * W.V ε :=
    (le_add_of_nonneg_right (show 0 ≤ backgroundSize W w from Real.sqrt_nonneg _)).trans
      (h.background D w)
  refine (norm_le_norm_sub_add (W.amplitude D plus (x,w)) (W.background w)).trans ?_
  refine (add_le_add ((h.low D w x).trans (mul_le_mul_of_nonneg_left hv hL)) hb').trans ?_
  rw [← add_mul,add_comm]
  exact mul_le_mul_of_nonneg_right ha hp

end Curvature.Initial.SmoothProfile
