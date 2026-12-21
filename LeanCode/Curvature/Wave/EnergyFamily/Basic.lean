import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Finite square sums for symmetric systems

For `st:fd029-1:energy-family` and `st:a3-linear-wave:support-independent`,
use the same real square sum for the spatial fields and the forces.
The index can range over an arbitrary finite set of multi-indices.
-/

open Filter Set
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Wave

variable {ι E : Type*} [NormedAddCommGroup E] (S : Finset ι)

def familyNorm (u : ι → E) : ℝ := Real.sqrt (∑ i ∈ S, ‖u i‖ ^ 2)

theorem familyNorm_nonneg (u : ι → E) : 0 ≤ familyNorm S u := Real.sqrt_nonneg _

theorem familyNorm_sq (u : ι → E) : familyNorm S u ^ 2 = ∑ i ∈ S, ‖u i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem familyNorm_continuous {B : Type*} [TopologicalSpace B] {A : Set B} {u : ι → B → E}
    (hu : ∀ i ∈ S, ContinuousOn (u i) A) :
    ContinuousOn (fun t => familyNorm S (fun i => u i t)) A :=
  (continuousOn_finsetSum S fun i hi => (hu i hi).norm.pow 2).sqrt

theorem familyNorm_add_le (u v : ι → E) :
    familyNorm S (fun i => u i + v i) ≤ familyNorm S u + familyNorm S v := by
  apply le_of_sq_le_sq _ (add_nonneg (familyNorm_nonneg S u) (familyNorm_nonneg S v))
  rw [familyNorm_sq,add_sq,familyNorm_sq,familyNorm_sq]
  calc
    _ ≤ ∑ i ∈ S, (‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc,← add_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc]
      exact add_le_add_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt S
          (fun i => ‖u i‖) (fun i => ‖v i‖)) zero_le_two) _) _

theorem family_pairing_le [InnerProductSpace ℝ E] (u v : ι → E) :
    ∑ i ∈ S, ⟪u i,v i⟫ ≤ familyNorm S u * familyNorm S v :=
  (Finset.sum_le_sum fun i _ =>
    (le_abs_self ⟪u i,v i⟫).trans (abs_real_inner_le_norm (u i) (v i))).trans
      (Real.sum_mul_le_sqrt_mul_sqrt S (fun i => ‖u i‖) (fun i => ‖v i‖))

end Curvature.Wave
