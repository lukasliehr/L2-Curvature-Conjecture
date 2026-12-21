import Curvature.Tensor.WeightedContractions.Slots

/-!
# Taking all designated metric traces

Each pair contributes one inverse Gram matrix entry. The component
formula is valid in arbitrary bases, before any choice of spatial
orthonormal frame.

See `st:fd189-1:contractions`.
-/

open Module
noncomputable section

namespace Curvature.Tensor.WeightedContractions

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V) {s m : ℕ}

/-- Raise the second index and contract it against the first. -/
def tracePair (T : Tensor V 0 (s + 1 + 1)) : Tensor V 0 s :=
  contract 0 0 ((lower L 0 (0 : Fin (s+1)).succ).symm T)

/-- Trace in order from the head of the permuted array. -/
def traces (s : ℕ) : (m : ℕ) → Tensor V 0 (pairedRank m s) → Tensor V 0 s
  | 0, T => T
  | m+1, T => traces s m (tracePair L T)

variable [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) (hs : ∀ u v, L u v = L v u)

omit [Fintype ι] [DecidableEq ι] in
private theorem fill_cons (J : Fin s → ι) (P : Fin m → ι × ι) (i j : ι) :
    fill J (m+1) ((Fin.consEquiv (fun _ : Fin (m+1) => ι × ι)) ((i,j),P)) =
      Fin.cons i (Fin.cons j (fill J m P)) := by
  change fill J (m+1) (Fin.cons (α := fun _ => ι × ι) (i,j) P) = _
  rw [fill,Fin.cons_zero,Fin.tail_cons]

include hs

theorem tracePair_components (T : Tensor V 0 (s + 1 + 1)) (J : Fin s → ι) :
    components b 0 s (tracePair L T) (Fin.elim0,J) =
      ∑ i, ∑ j, (Matrix.of fun a c => L (b a) (b c))⁻¹ i j *
        components b 0 _ T (Fin.elim0,Fin.cons i (Fin.cons j J)) := by
  rw [tracePair,contract_components]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raise_components _ _ hs]
  simp only [Fin.insertNth_zero',Fin.insertNth_succ_cons]

theorem traces_components (T : Tensor V 0 (pairedRank m s)) (J : Fin s → ι) :
    components b 0 s (traces L s m T) (Fin.elim0,J) =
      ∑ P : Fin m → ι × ι,
        (∏ i, (Matrix.of fun a c => L (b a) (b c))⁻¹ (P i).1 (P i).2) *
          components b 0 _ T (Fin.elim0,fill J m P) := by
  induction m with
  | zero =>
    rw [traces,Fintype.sum_subsingleton _ Fin.elim0,fill,Finset.univ_eq_empty,
      Finset.prod_empty,one_mul]
    rfl
  | succ m ih =>
    rw [traces,ih,← (Fin.consEquiv (fun _ : Fin (m+1) => ι × ι)).sum_comp,
      Fintype.sum_prod_type,Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [tracePair_components L b hs,Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_succ]
    rw [fill_cons]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

end Curvature.Tensor.WeightedContractions
