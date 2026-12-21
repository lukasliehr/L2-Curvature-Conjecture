import Curvature.Bel.NullCancellation

/-!
# Changing the null insertion slot

For `st:fd181-1:regional-algebra`, the last-slot contraction is the
negative of the first-slot contraction with the free slots cycled.
This uses the Weyl pair symmetries only. The free slots range over
all four directions, with the time direction counted positively.
-/

open Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Regional

open Bel DivCurl

private def cycle : (Fin 3 → Slot) ≃ (Fin 3 → Slot) where
  toFun j := ![j 2,j 0,j 1]
  invFun j := ![j 1,j 2,j 0]
  left_inv j := by funext i; fin_cases i <;> rfl
  right_inv j := by funext i; fin_cases i <;> rfl

theorem insert_last_component {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis Slot ℝ V) {F : Tensor V 0 4} (h : PairSymm (entries b F))
    (L : V) (j : Fin 3 → Slot) :
    Tensor.components b 0 3 (insertLast F L) (Fin.elim0,j) =
      -Tensor.components b 0 3 (Tensor.insert 0 L F) (Fin.elim0,![j 2,j 0,j 1]) := by
  rw [insertLast,Tensor.insert_components,Tensor.insert_first,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Fin.insertNth (α := fun _ => Slot) (3 : Fin 4) i j =
      ![j 0,j 1,j 2,i] := by funext k; fin_cases k <;> rfl
  have he : Fin.cons i (![j 2,j 0,j 1] : Fin 3 → Slot) = ![i,j 2,j 0,j 1] := by
    funext k; fin_cases k <;> rfl
  rw [hi,he]
  change _ * entries b F _ _ _ _ = -(_ * entries b F _ _ _ _)
  rw [h.exchange,h.first (j 2),mul_neg]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField I M} {p : M}
    {o : TimeOrientation I g} {w : Orientation ℝ (TangentSpace I p) Slot}
    {T : TangentSpace I p} {b : Basis Slot ℝ (TangentSpace I p)}
    {F : Tensor (TangentSpace I p) 0 4}

theorem insertion_eq (hb : TFrame o w T b) (hg : IsLorentzian I g)
    (hF : letI := tangent_finite I p
          IsWeyl (hg.flat p) F) (L : TangentSpace I p) :
    hg.observerNorm hb.future.2 (insertLast F L) =
      hg.observerNorm hb.future.2 (Tensor.insert 0 L F) := by
  letI := tangent_finite I p
  have hp := (IsWeyl.entries hF (show Observer.LorentzFrame (hg.flat p).toLinearMap b 0
    from hb.frame)).toPairSymm
  apply congrArg Real.sqrt
  change hg.observerSquared hb.future.2 _ = hg.observerSquared hb.future.2 _
  rw [hg.observerSquared_ortho hb.future.2 hb.frame hb.head,
    hg.observerSquared_ortho hb.future.2 hb.frame hb.head,
    Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0,Fintype.sum_subsingleton _ Fin.elim0]
  refine Fintype.sum_equiv cycle _ _ fun j => ?_
  rw [insert_last_component b hp,neg_sq]
  rfl

end Curvature.Regional
