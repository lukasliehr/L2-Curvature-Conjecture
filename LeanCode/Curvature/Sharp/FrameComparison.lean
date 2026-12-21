import Curvature.Sharp.FrameComparison.Interpolation
import Curvature.Sharp.FrameComparison.Weights
import Curvature.Sharp.Frame.Endpoint
import Curvature.Sharp.Frame.Slab

/-!
# Fractional norms of the frame maps and their adjoints

Proposition `sc:sharp:frame-comparison` (iv), (v). The two direct
bounds hold without differentiating the density. A single bound
depending on its gradient gives both adjoint estimates.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Frame

open Sobolev (L2Class Hs)
open Euclidean (realSize)
open scoped Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

variable {K s T : ℝ}

def frameFactor (K : ℝ) (r : ℕ) (s : ℝ) :=
  max (readFactor K (orderOne K r) s) (unreadFactor K (orderOne K r) s)

theorem frameFactor_pos (hK : 0 < K) (r : ℕ) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < frameFactor K r s :=
  (readFactor_pos hK hs).trans_le (le_max_left _ _)

def adjointFactor (K : ℝ) (r : ℕ) (s : ℝ) := frameFactor K r s * densityFactor K s

theorem adjointFactor_pos (hK : 0 < K) (r : ℕ) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < adjointFactor K r s :=
  mul_pos (frameFactor_pos hK r hs) (densityFactor_pos hK hs)

namespace Leaf

variable (L : Leaf K) (r : ℕ) (hs : s ∈ Ioo (0:ℝ) 1)

include hs

theorem fractional_read (u : L.Pivot r) :
    realSize s (L.read r u) ≤ ENNReal.ofReal (frameFactor K r s) * (L.pair r).size s u :=
  (L.read_estimate (B := orderOne K r) (L.include₁ r) (L.include₁_injective r)
    (L.read₁ r).toContinuousLinearMap (L.read₁_apply r) (L.read₁_bound r) hs u).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)

theorem fractional_unread (v : L2Class 2 (ListSpace r)) :
    (L.pair r).size s ((L.read r).symm v) ≤ ENNReal.ofReal (frameFactor K r s) * realSize s v :=
  (L.unread_estimate (B := orderOne K r) (L.include₁ r) (L.include₁_injective r)
    (L.read₁ r).symm.toContinuousLinearMap (L.unread₁_apply r) (L.unread₁_bound r) hs v).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)

theorem fractional_read_adjoint (hL : L.density) (C : Cutoff) (v : L2Class 2 (ListSpace r)) :
    (L.pair r).size s (ContinuousLinearMap.adjoint (L.read r).toContinuousLinearMap v) ≤
      ENNReal.ofReal (adjointFactor K r s) * realSize s v := by
  rw [L.read_adjoint,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    adjointFactor,ENNReal.ofReal_mul (frameFactor_pos L.P.pos r hs).le,mul_assoc]
  exact (L.fractional_unread r hs _).trans (mul_le_mul_right (L.weights hL C hs v).2 _)

theorem fractional_unread_adjoint (hL : L.density) (C : Cutoff) (u : L.Pivot r) :
    realSize s (ContinuousLinearMap.adjoint (L.read r).symm.toContinuousLinearMap u) ≤
      ENNReal.ofReal (adjointFactor K r s) * (L.pair r).size s u := by
  rw [L.unread_adjoint,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    adjointFactor,ENNReal.ofReal_mul (frameFactor_pos L.P.pos r hs).le,mul_comm (ENNReal.ofReal _),
    mul_assoc]
  exact (L.weights hL C hs (L.read r u)).1.trans (mul_le_mul_right (L.fractional_read r hs u) _)

end Leaf

theorem Slab.comparison (A : Slab K T) (r : ℕ) (C : Cutoff) (hs : s ∈ Ioo (0:ℝ) 1)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    let L := A.leaf t ht
    (∀ u, realSize s (L.read r u) ≤ ENNReal.ofReal (frameFactor K r s) * (L.pair r).size s u) ∧
    (∀ v, (L.pair r).size s ((L.read r).symm v) ≤ ENNReal.ofReal (frameFactor K r s) * realSize s v) ∧
    (∀ v, (L.pair r).size s (ContinuousLinearMap.adjoint (L.read r).toContinuousLinearMap v) ≤
      ENNReal.ofReal (adjointFactor K r s) * realSize s v) ∧
    (∀ u, realSize s (ContinuousLinearMap.adjoint (L.read r).symm.toContinuousLinearMap u) ≤
      ENNReal.ofReal (adjointFactor K r s) * (L.pair r).size s u) :=
  ⟨(A.leaf t ht).fractional_read r hs,(A.leaf t ht).fractional_unread r hs,
    (A.leaf t ht).fractional_read_adjoint r hs (A.leaf_density ht) C,
    (A.leaf t ht).fractional_unread_adjoint r hs (A.leaf_density ht) C⟩

end Curvature.Sharp.Frame
