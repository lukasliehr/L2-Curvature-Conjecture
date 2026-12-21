import Curvature.Hilbert.Commuted.Alignment
import Curvature.Hilbert.Commuted.Recursion
import Curvature.Hilbert.Commuted.List

/-!
# Commutation of the rough Laplacian with scalar jets

Lemma 6.26 (`st:hilbert-b:commuted`). The lists and the maximum
of their costs use only the order. The statement includes order
zero, with an empty sum and zero cost.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Hilbert.Commuted
open Tensor Tensor.WeightedContractions
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s t u : ℕ} {p : M}
local notation "b" => Initial.basis
local notation "Rg" => Tensor.RegularOn b ∞
local notation "D" => Tensor.covariantDerivative b hg.toSmoothMetric

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] tangent
open Harmonic (laplacian)
variable {m : ℕ}

def scheme (m : ℕ) (i : Fin m) : List (Op (4+i.val) (m-i.val) m) :=
  group (terms m) i

def constant : ℕ → ℝ
  | 0 => 0
  | m+1 => Finset.univ.sup' Finset.univ_nonempty fun i => cost (scheme (m+1) i)

theorem cost_le (i : Fin m) : cost (scheme m i) ≤ constant m := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m => exact Finset.le_sup' (fun j => cost (scheme (m+1) j)) (Finset.mem_univ i)

theorem constant_nonneg (m : ℕ) : 0 ≤ constant m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact (cost_nonneg _).trans (cost_le (0 : Fin (m+1)))

def contraction (m : ℕ) (i : Fin m) (p : M) :
    Tensor (TangentSpace I p) 0 (4+i.val) →ₗ[ℝ]
    Tensor (TangentSpace I p) 0 (m-i.val) →ₗ[ℝ] Tensor (TangentSpace I p) 0 m :=
  evaluate hg p (scheme m i)

theorem contraction_bound (m : ℕ) (i : Fin m) (p : M)
    (P : Tensor (TangentSpace I p) 0 (4+i.val)) (Q : Tensor (TangentSpace I p) 0 (m-i.val)) :
    hg.tensorNorm (contraction hg m i p P Q) ≤ constant m * hg.tensorNorm P * hg.tensorNorm Q := by
  rw [mul_assoc]
  exact (evaluate_bound hg _ _ _).trans
    (mul_le_mul_of_nonneg_right (cost_le i) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

variable {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w)
include hw

/-- All differentiation indices retain their order, with the newest first. -/
theorem commuted (m : ℕ) (p : M) :
    rough hg (jet hg w m) p = jet hg (laplacian hg w) m p +
      ∑ i : Fin m, contraction hg m i p (hg.jetTensor i.val p) (jet hg w (m-i.val) p) := by
  rw [rough_jet hg hw,Pi.sub_apply,← grouped hg (terms m) w,Finset.sum_apply,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    (evaluate_fields hg (scheme m i) (hg.jetTensor i.val) (jet hg w (m-i.val)) p).symm)

theorem commuted_bound (m : ℕ) (p : M) :
    hg.tensorNorm (rough hg (jet hg w m) p - jet hg (laplacian hg w) m p) ≤ constant m *
      ∑ i : Fin m, hg.tensorNorm (hg.jetTensor i.val p) * hg.tensorNorm (jet hg w (m-i.val) p) := by
  rw [commuted hg hw,add_sub_cancel_left,Finset.mul_sum]
  refine (norm_sum hg _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_assoc]
  exact contraction_bound hg m i p _ _

end Curvature.Hilbert.Commuted
