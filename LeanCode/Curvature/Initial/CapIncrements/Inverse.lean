import Curvature.Initial.CapIncrements.Algebra

/-!
# Reciprocal bounds for the scaled angle
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapIncrements
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart frame)
open Coercivity (velocity size smallDisk)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {R C c : ℝ} {u : Plane → ℝ} {z : Plane}

def firstInv (C c : ℝ) := c⁻¹ + C * c⁻¹^2
def invCost (C c : ℝ) :=
  let M := firstInv C c
  max M (2*(2*(2*1*M)*M)*C)

theorem velocity_inv (hu : DifferentiableAt ℝ u z) (hp : u z ≠ 0) (v : Plane) :
    velocity (fun y => (u y)⁻¹) v z = -1 * (u z)⁻¹ * (u z)⁻¹ * velocity u v z := by
  refine (DFunLike.congr_fun ((hasFDerivAt_inv hp).comp _ hu.hasFDerivAt).fderiv v).trans ?_
  change velocity u v z * (-(u z ^ 2)⁻¹) = _
  rw [← inv_pow]
  ring

theorem FirstAt.inv (hu : FirstAt C u z) (hc : 0 < c) (hp : c ≤ u z) :
    FirstAt (firstInv C c) (fun y => (u y)⁻¹) z := by
  have ha := hc.trans_le hp
  have hb : ‖(u z)⁻¹‖ ≤ c⁻¹ := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact inv_anti₀ hc hp
  refine ⟨hu.smooth.inv ha.ne',hb.trans (le_add_of_nonneg_right
    (mul_nonneg hu.nonneg (sq_nonneg _))),fun i => ?_⟩
  rw [velocity_inv hu.diff ha.ne',norm_mul,norm_mul,norm_mul,norm_neg,norm_one,
    one_mul,← sq,mul_comm]
  exact (mul_le_mul (hu.first i) (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    (sq_nonneg _) hu.nonneg).trans (le_add_of_nonneg_left (inv_nonneg.mpr hc.le))

theorem Bound.inv (hu : Bound R C u) (hc : 0 < c)
    (hp : ∀ z ∈ closedBall (0:Plane) R, c ≤ u z) :
    Bound R (invCost C c) (fun y => (u y)⁻¹) := by
  refine at_iff.mpr fun z hz => ?_
  obtain ⟨ht,hd⟩ := at_iff.mp hu z hz
  have hi := ht.inv hc (hp z hz)
  have he := hc.trans_le (hp z hz)
  refine ⟨hi.mono (le_max_left ..),fun j => ?_⟩
  have hn : FirstAt 1 (fun _ => (-1:ℝ)) z := FirstAt.const (by norm_num)
  have hv := (((hn.mul hi).mul hi).mul (hd j))
  refine (hv.mono (show _ ≤ invCost C c from
    le_trans ?_ (le_max_right _ (2*(2*(2*1*firstInv C c)*firstInv C c)*C)))).congr ?_
  · exact le_of_eq (by ring)
  filter_upwards [differentiable_near ht.smooth,ht.smooth.continuousAt.eventually_ne he.ne']
    with y hy hy'
  exact velocity_inv hy hy' _

end Curvature.Initial.CapIncrements
