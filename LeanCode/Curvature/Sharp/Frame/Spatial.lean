import Curvature.Sharp.Frame.Spatial.Slot
import Curvature.Sharp.Frame.Pure

/-!
# The spatial component formula and the adjoint trace

Proposition `sc:sharp:frame-comparison`, smooth identities in
(ii) and (iii). The first covariant slot in W is kept apart
from its old tensor indices. Taking its trace with the new
derivative slot gives exactly the formal adjoint.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)
open Tensor (Entries MatrixJet transition frameMatrix covar act)
variable {K : ℝ} {p q : ℕ}

local notation "I₀" => 𝓘(ℝ,X)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

def adjoint (P : Comparable K) (W : X → Tensor X p (q+1)) (x : X) : Tensor X p q :=
  -∑ i, ∑ j, ((P.matrix x)⁻¹ i j) • Tensor.insert 0 (axis j) (spatial P W x (axis i))

namespace Leaf

open Sobolev (Complexified)
open Sobolev.Complexified (embed)
variable (L : Leaf K)

def formRows (W : X → Tensor X p (q+1)) : (L.bundle (p+q)).Form :=
  fun x j => L.pureSection (L.list (slot W j)) x

theorem formRows_apply (W : X → Tensor X p (q+1)) (x : X) (j : Fin 2) :
    L.formRows W x j =
      embed (components (L.e x) p q (Tensor.insert 0 (axis j) (W x))) :=
  L.pureSection_apply _ x

theorem induced_spatial {W : X → Tensor X p (q+1)} (hw : Regular W)
    (x : X) (i j : Fin 2) :
    (L.bundle (p+q)).induced L.P (L.formRows W) x i j =
      L.pureSection (fun y => components (L.e y) p q
        (Tensor.insert 0 (axis j) (spatial L.P W y (axis i)))) x := by
  rw [Heat.Plane.BundleData.induced,show (fun y => L.formRows W y j) =
    L.pureSection (L.list (slot W j)) from rfl,L.pureSection_cov,
    ← L.spatial_apply (Spatial.slot_regular hw j),L.pureSection_apply,
    ← Spatial.slot_spatial L.P W x i j]
  rw [map_sub,map_sub,map_sum,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,map_smul,L.formRows_apply,Complex.coe_smul]
  rfl

theorem adjoint_spatial {W : X → Tensor X p (q+1)} (hw : Regular W) :
    (L.bundle (p+q)).formalAdjoint L.P (L.formRows W) =
      L.pureSection (L.list (adjoint L.P W)) := by
  funext x
  rw [Heat.Plane.BundleData.formalAdjoint,L.pureSection_apply,list,adjoint,map_neg,map_neg,
    map_sum,map_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L.induced_spatial hw,L.pureSection_apply,map_smul,map_smul,Complex.coe_smul]
  rfl

end Leaf
end Curvature.Sharp.Frame
