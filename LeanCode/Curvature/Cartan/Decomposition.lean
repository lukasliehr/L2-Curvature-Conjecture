import Curvature.Cartan.Decomposition.Matrix

/-!
# Exact Cartan reconstruction and both alternating pairs

Lemma 122.12 (`st:cartan-wave:decomposition`). The matrix result holds
for any frame setting. Lowering its error defines an actual covariant
four-tensor on the full ambient fibre at each slab point. No cyclic
identity or symmetry interchanging the two pairs is imposed on it.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan
open Bel Tensor Tensor.WeightedContractions

private theorem skew_of_entries {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (b : Basis Slot ℝ V) (F : Tensor V 0 4)
    (h : ∀ i j k l, Bel.entries b F i j k l = -Bel.entries b F j i k l ∧
      Bel.entries b F i j k l = -Bel.entries b F i j l k) :
    Tensor.covariantEquiv V 4 F ∈ twoPairs ℝ V := by
  have h₁ : F = -permute (Equiv.swap (0 : Slot) 1) F := by
    refine entries_ext b fun i j k l => ?_
    rw [entries_neg,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,entries_permute]
    exact (h i j k l).1
  have h₂ : F = -permute (Equiv.swap (2 : Slot) 3) F := by
    refine entries_ext b fun i j k l => ?_
    rw [entries_neg,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,entries_permute]
    exact (h i j k l).2
  have hv (A : Tensor V 0 4) (x y z w : V) :
      value (-A) x y z w = -value A x y z w := by simp [value]
  intro x y z w
  exact ⟨(congrArg (fun A => value A x y z w) h₁).trans
      ((hv _ x y z w).trans (congrArg Neg.neg (value_permute _ _ x y z w))),
    (congrArg (fun A => value A x y z w) h₂).trans
      ((hv _ x y z w).trans (congrArg Neg.neg (value_permute _ _ x y z w)))⟩

namespace Potential

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} (P : Potential I M) (C : Connection.Setting I g t)

def remainder (p : M) : Tensor (TangentSpace I p) 0 4 :=
  letI := tangent_finite I p
  (components (C.frame p) 0 4).symm fun J => P.Z C p (J.2 0) (J.2 1) (J.2 2) (J.2 3)

theorem entries_remainder (p : M) :
    letI := tangent_finite I p
    entries (C.frame p) (P.remainder C p) = P.Z C p := by
  letI := tangent_finite I p
  funext i j k l
  rw [entries,remainder,LinearEquiv.apply_symm_apply]
  rfl

theorem two_pairs (p : M) :
    letI := tangent_finite I p
    Tensor.covariantEquiv _ 4 (P.remainder C p) ∈ twoPairs ℝ (TangentSpace I p) := by
  letI := tangent_finite I p
  apply skew_of_entries (C.frame p)
  rw [P.entries_remainder]
  exact P.Z_skew C p

end Potential
end Curvature.Cartan
