import Curvature.Sequence.Bundle.Tensorial.Expand

/-!
# Tensoriality in all tangent slots

Definition `st:sequence:bundle-setting` (2). Replace the local fields
one at a time. This gives pointwise independence for the full tuple,
including the empty tuple for bundle sections of order zero.
-/

open Filter Module Set IsManifold Bundle FiberBundle Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Sequence.Bundle

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]
    [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
    {i : ℕ} {p : M} {O : Set M} {g : BilinearField 𝓘(ℝ,E) M}
    {U : Field E V i} {Y Z : Fin i → Vector E M}
    (hg : SmoothMetric 𝓘(ℝ,E) g) (D : CovariantDerivative 𝓘(ℝ,E) A V)

local notation "I" => 𝓘(ℝ,E)

theorem rate_congr (hU : Regular A ∞ O U) (ho : IsOpen O) (hp : p ∈ O) (u : TangentSpace I p)
    (hY : ∀ j, ContMDiffOn I (I).tangent ∞ (T% (Y j)) O)
    (hZ : ∀ j, ContMDiffOn I (I).tangent ∞ (T% (Z j)) O)
    (he : ∀ j, Y j p = Z j p) :
    rate hg D U p u Y = rate hg D U p u Z := by
  let W := fun (s : Finset (Fin i)) (j : Fin i) => if j ∈ s then Z j else Y j
  have hw (s) (j) : ContMDiffOn I (I).tangent ∞ (T% (W s j)) O := by
    unfold W
    split
    · exact hZ j
    · exact hY j
  have H (s : Finset (Fin i)) : rate hg D U p u Y = rate hg D U p u (W s) := by
    induction s using Finset.induction_on with
    | empty => simp [W]
    | insert j s hj ih =>
      have h₀ : update (W s) j (Y j) = W s := update_eq_self_iff.mpr (by simp [W,hj])
      have h₁ : update (W s) j (Z j) = W (insert j s) := by
        funext k
        by_cases hk : k = j
        · subst k
          simp [W]
        · simp [W,hk]
      have h := rate_slot hg D hU ho hp u (hw s) j (hY j) (hZ j) (he j)
      rw [h₀,h₁] at h
      exact ih.trans h
  simpa only [W,Finset.mem_univ,if_true] using H Finset.univ

omit [VectorBundle ℝ A V] in
theorem rate_scalar (s : ∀ q : M, V q) (p : M) (u : TangentSpace I p)
    (Y : Fin 0 → Vector E M) :
    rate hg D (scalar E s) p u Y = D s p u := by
  rw [rate,Finset.sum_eq_zero (fun j _ => Fin.elim0 j),sub_zero]
  rfl

end Curvature.Sequence.Bundle
