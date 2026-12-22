import Curvature.Optical.Massive.Sobolev.Pivot
import Curvature.Optical.Massive.Sobolev.Orders

/-!
# Order one in the ambient list

The estimates on different full tensor types have a common bound
depending only on K and the ranks. The output lists and their
Fourier lifts have the given physical values.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf ListSpace)
open scoped Sharp.Frame.Leaf
open Sobolev (L2Class Hs)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 550000

variable {ι : Type*} [Fintype ι] {K : ℝ} (L : Leaf K) {p q : ι → ℕ}

private theorem sum_bound {a b : ι → ℝ} {x y : ℝ}
    (hx : x^2 = ∑ i, a i ^ 2) (hy : y^2 = ∑ i, b i ^ 2) (h : 0 ≤ y)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (he : ∀ i, a i ≤ Sharp.Frame.orderOne K (p i + q i) * b i) :
    x ≤ endpoint K p q * y := by
  apply le_of_sq_le_sq _ (mul_nonneg endpoint_nonneg h)
  rw [hx,mul_pow,hy,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (ha i) ((he i).trans (mul_le_mul_of_nonneg_right
    (endpoint_order i) (hb i))) _

theorem full_forward (u : FullGraph L p q) :
    ∃ z : Hs.realSpace 1 2 (Ambient p q),
      Hs.realPhysical zero_le_one z = read L p q (Graph.inclusion L p q u) ∧
        ‖z‖ ≤ endpoint K p q * ‖u‖ := by
  let v (i : ι) := L.read₁ (p i + q i) (u i)
  have he (i) : Hs.realPhysical zero_le_one (v i) =
      Sums.part i (read L p q (Graph.inclusion L p q u)) := by
    rw [part_read,Graph.inclusion_part]
    exact L.read₁_apply _ _
  have h := Sums.merge_order (V := fun i => ListSpace (p i + q i))
    zero_le_one (read L p q (Graph.inclusion L p q u)) v he
  exact ⟨h.choose,h.choose_spec.1,sum_bound (p := p) (q := q)
    (a := fun i => ‖v i‖) (b := fun i => ‖u i‖) h.choose_spec.2 (Graph.norm_sq L u)
    (norm_nonneg u) (fun i => norm_nonneg (v i)) (fun i => norm_nonneg (u i))
    (fun i => L.read₁_bound _ (u i))⟩

theorem full_reverse (v : Hs.realSpace 1 2 (Ambient p q)) :
    ∃ u : FullGraph L p q, Graph.inclusion L p q u =
      (read L p q).symm (Hs.realPhysical zero_le_one v) ∧ ‖u‖ ≤ endpoint K p q * ‖v‖ := by
  have h := Sums.split_order (V := fun i => ListSpace (p i + q i)) zero_le_one v
  let z := h.choose
  let u : FullGraph L p q := WithLp.toLp 2 fun i => (L.read₁ (p i + q i)).symm (z i)
  refine ⟨u,Sums.ext fun i => ?_,sum_bound (p := p) (q := q)
    (a := fun i => ‖u i‖) (b := fun i => ‖z i‖) (Graph.norm_sq L u) h.choose_spec.2
    (norm_nonneg v) (fun i => norm_nonneg (u i)) (fun i => norm_nonneg (z i))
    (fun i => L.unread₁_bound _ (z i))⟩
  exact (Graph.inclusion_part L u i).trans ((L.unread₁_apply _ (z i)).trans
    ((congrArg (L.read (p i + q i)).symm (h.choose_spec.1 i)).trans (part_unread L _ i).symm))

end Curvature.Optical.Massive
