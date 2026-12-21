import Curvature.Registration.Prefix.Source.Finite
import Curvature.Algebra.Linearity

/-!
# Projection after the contraction

For `jet:source`, expand the fixed linear operator on arrays only
after estimating each contracted component. The resulting finite
constant is independent of the member and the derivative order.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.Prefix.Source

abbrev FourIndices := Slot × Slot × Slot × Slot

def singleEntry (I : FourIndices) : Components :=
  fun i j k l => if (i,j,k,l) = I then 1 else 0

def projectRow (a b c d : Slot) (I : FourIndices) :=
  WeylArray.project (singleEntry I) a b c d

def projectCost : ℝ≥0∞ :=
  ∑ J : FourIndices, ∑ I, ‖projectRow J.1 J.2.1 J.2.2.1 J.2.2.2 I‖ₑ

theorem projectCost_finite : projectCost < ⊤ := by
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top

theorem project_expansion (U : Components) (a b c d : Slot) :
    WeylArray.project U a b c d =
      ∑ I : FourIndices, projectRow a b c d I * U I.1 I.2.1 I.2.2.1 I.2.2.2 := by
  have he : U = ∑ I : FourIndices, U I.1 I.2.1 I.2.2.1 I.2.2.2 • singleEntry I := by
    funext i j k l
    simp [Finset.sum_apply, singleEntry, mul_ite]
  have h := congrArg WeylArray.projectLinear he
  rw [map_sum] at h
  have hh := congrArg (fun V => V a b c d) h
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  refine hh.trans (Finset.sum_congr rfl fun I _ => mul_comm _ _)

theorem Bound.project {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {U : X → Components} {H : ℝ≥0∞}
    (h : ∀ a b c d, Bound μ (fun x => U x a b c d) H) (a b c d : Slot) :
    Bound μ (fun x => WeylArray.project (U x) a b c d) (projectCost * H) := by
  have hs (I : FourIndices) :=
    (h I.1 I.2.1 I.2.2.1 I.2.2.2).scale (projectRow a b c d I)
  refine ((Bound.sum hs).congr (fun x => (project_expansion (U x) a b c d).symm)).mono ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_left (Finset.single_le_sum (f := fun J : FourIndices =>
    ∑ I, ‖projectRow J.1 J.2.1 J.2.2.1 J.2.2.2 I‖ₑ)
    (fun _ _ => zero_le) (Finset.mem_univ (a,b,c,d))) _

end Curvature.Registration.Prefix.Source
