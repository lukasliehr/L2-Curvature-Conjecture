import Curvature.Sharp.FrameComparison.Adjoint
import Curvature.Sharp.Euclidean.Tuples
import Curvature.Sharp.Interpolation

/-!
# Comparing the two interpolation norms on a framed plane

Keep the endpoint identification explicit. The normalization
factors in the two directions are reciprocal to one another.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal Real
noncomputable section

namespace Curvature.Sharp.Frame

open Sobolev (L2Class Hs)
open Curvature.Interpolation (Pair inclusion c c_pos)
open Sharp.Interpolation (realPair real_total real_size)
open Euclidean (realSize)

def readFactor (K B s : ℝ) : ℝ := (√(c s))⁻¹ * max (√K) B
def unreadFactor (K B s : ℝ) : ℝ := max (√K) B * √(c s)

theorem readFactor_pos {K B s : ℝ} (hK : 0 < K) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < readFactor K B s :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (c_pos hs)))
    ((Real.sqrt_pos.mpr hK).trans_le (le_max_left _ _))

theorem unreadFactor_pos {K B s : ℝ} (hK : 0 < K) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < unreadFactor K B s :=
  mul_pos ((Real.sqrt_pos.mpr hK).trans_le (le_max_left _ _)) (Real.sqrt_pos.mpr (c_pos hs))

namespace Leaf

variable {K s B : ℝ} {r : ℕ} (L : Leaf K)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem read_estimate (j : V →L[ℝ] L.Pivot r) (hj : Function.Injective j)
    (e : V →L[ℝ] Hs.realSpace 1 2 (ListSpace r))
    (he : ∀ u, Hs.realPhysical zero_le_one (e u) = L.read r (j u))
    (hb : ∀ u, ‖e u‖ ≤ B * ‖u‖) (hs : s ∈ Ioo (0:ℝ) 1) (u : L.Pivot r) :
    realSize s (L.read r u) ≤ ENNReal.ofReal (readFactor K B s) *
      (inclusion j.toLinearMap hj).size s u := by
  have ht : Pair.Transfers (inclusion j.toLinearMap hj) (realPair (ListSpace r))
      (√K) B u (L.read r u) := by
    intro x y hxy
    refine ⟨L.read r x,e y,?_,L.read_bound r x,hb y⟩
    change x + j y = u at hxy
    change L.read r x + Hs.realPhysical zero_le_one (e y) = _
    rw [he,← map_add,hxy]
  have hc := Real.sqrt_pos.mpr (c_pos hs)
  have hc' := (ENNReal.ofReal_pos.mpr hc).ne'
  have hh := ht.size_max (Pair.mem_inclusion _ u) (Real.sqrt_nonneg _) s
  rw [real_size hs] at hh
  rw [readFactor,ENNReal.ofReal_mul (inv_pos.mpr hc).le,ENNReal.ofReal_inv_of_pos hc,mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hh _)
  rw [← mul_assoc,ENNReal.inv_mul_cancel hc' ENNReal.ofReal_ne_top,one_mul]
  exact le_rfl

theorem unread_estimate (j : V →L[ℝ] L.Pivot r) (hj : Function.Injective j)
    (e : Hs.realSpace 1 2 (ListSpace r) →L[ℝ] V)
    (he : ∀ u, j (e u) = (L.read r).symm (Hs.realPhysical zero_le_one u))
    (hb : ∀ u, ‖e u‖ ≤ B * ‖u‖) (hs : s ∈ Ioo (0:ℝ) 1) (v : L2Class 2 (ListSpace r)) :
    (inclusion j.toLinearMap hj).size s ((L.read r).symm v) ≤
      ENNReal.ofReal (unreadFactor K B s) * realSize s v := by
  have ht : Pair.Transfers (realPair (ListSpace r)) (inclusion j.toLinearMap hj)
      (√K) B v ((L.read r).symm v) := by
    intro x y hxy
    refine ⟨(L.read r).symm x,e y,?_,L.unread_bound r x,hb y⟩
    change x + Hs.realPhysical zero_le_one y = v at hxy
    change (L.read r).symm x + j (e y) = _
    rw [he,← map_add,hxy]
  have hh := ht.size_max (real_total v) (Real.sqrt_nonneg _) s
  rw [real_size hs] at hh
  rw [unreadFactor,ENNReal.ofReal_mul ((Real.sqrt_nonneg _).trans (le_max_left _ _)),mul_assoc]
  exact hh

end Leaf
end Curvature.Sharp.Frame
