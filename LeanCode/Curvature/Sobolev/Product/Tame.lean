import Curvature.Sobolev.Product.Recurrence

/-!
# Keeping the leading product term sharp

The current order of the undifferentiated second factor drops
by one in each error term. Thus the scalar recurrence for its
coefficient is `a(k+1) = a(k) + 2^k`.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Sobolev.Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem leading (u v : 𝓢(X,E)) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ x, ‖u x‖ ≤ B) :
    size 1 (dot u v) ≤ B * size 1 v + c 2 * size 4 u * size 0 v := by
  refine (step (k := 0) (m := 0) (n := 0) (l := 3) u v (A := B) (B := 0)
    (C := c 2 * size 0 v) hb le_rfl (mul_nonneg (c_nonneg _) (size_nonneg _ _))
    (fun w => ?_) (fun w => ?_)).trans_eq (by ring)
  · rw [zero_mul,add_zero]
    exact undifferentiated u w hb hu
  · rw [mul_right_comm]
    exact undifferentiated_left w v (by decide)

theorem tame (k : ℕ) (hmax : k ≤ 3) (u v : 𝓢(X,E)) {B : ℝ} (hb : 0 ≤ B) (hu : ∀ x, ‖u x‖ ≤ B) :
    size (k+1) (dot u v) ≤ B * size (k+1) v + (2^(k+1) - 1) * c 2 * size 4 u * size k v := by
  induction k generalizing v with
  | zero => simpa [show (2:ℝ) - 1 = 1 by norm_num] using leading u v hb hu
  | succ k ih =>
    have h₀ := c_nonneg 2
    have hu' := size_nonneg 4 u
    have hv := size_nonneg (k+1) v
    have hk : 0 ≤ (2:ℝ)^(k+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have h : k+1 ≤ 3 := hmax
    refine (step (k := k+1) (m := k+1) (n := k) (l := 3) u v (A := B)
        (B := (2^(k+1)-1)*c 2*size 4 u) (C := 2^(k+1)*c 2*size (k+1) v)
        hb (by positivity) (by positivity) (ih (by omega)) (fun w => ?_)).trans_eq (by ring)
    rw [mul_right_comm _ (size (k+1) v)]
    exact coarse h le_rfl (by omega) w v

theorem tame_four (u v : 𝓢(X,E)) {B : ℝ} (hb : 0 ≤ B) (hu : ∀ x, ‖u x‖ ≤ B) :
    size 4 (dot u v) ≤ B * size 4 v + 15 * c 2 * size 4 u * size 3 v := by
  simpa only [show (2:ℝ)^(3+1) - 1 = 15 by norm_num] using tame 3 le_rfl u v hb hu

end Curvature.Sobolev.Product
