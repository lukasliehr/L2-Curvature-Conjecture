import Curvature.Bel.MaxwellDual
import Curvature.Bel.Q
import Curvature.Bel.Reconstruction

/-!
# The four-index tensor as a family of two-forms

Lemma 19.10 (`st:bel:Q-maxwell`). Fixing the last two arguments
commutes with the dual on the first two. The remaining contraction
uses the inverse metric in the chosen coordinates.
-/

open Module
noncomputable section

namespace Curvature.Bel.Maxwell
open Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def slice (F : Tensor V 0 4) (x y : V) : Tensor V 0 2 :=
  Tensor.insert 2 x (insertLast F y)

theorem slice_apply (F : Tensor V 0 4) (x y z w : V) :
    evaluate Fin.elim0 ![x,y] (slice F z w) = evaluate Fin.elim0 ![x,y,z,w] F := by
  unfold slice insertLast
  induction F using Tensor.induction (finBasis ℝ V) with
  | zero => simp
  | add A B hA hB => simp [hA,hB]
  | smul a A hA => simp [hA]
  | elem u v =>
    rw [insert_elementary,map_smul,insert_elementary,map_smul,map_smul,
      evaluate_elementary,evaluate_elementary]
    simp only [Finset.univ_eq_empty,Finset.prod_empty,one_mul,Fin.prod_univ_four,
      Fin.prod_univ_two,smul_eq_mul]
    change v 3 w * (v 2 z * (v 0 x * v 1 y)) = v 0 x * v 1 y * v 2 z * v 3 w
    ring

variable {L : V ≃ₗ[ℝ] Dual ℝ V} {F : Tensor V 0 4}

theorem slice_alternating (h : PairSkew (value F)) (z w : V) : alternating (slice F z w) := by
  intro x y
  rw [slice_apply,slice_apply,← covariant_apply,← covariant_apply]
  exact h.first x y z w

theorem form_slice (b : Basis Slot ℝ V) (F : Tensor V 0 4) (a i c j : Slot) :
    form b (slice F (b c) (b j)) a i = entries b F a i c j := by
  rw [form_apply,slice_apply,← covariant_apply,entries_apply]
  rfl

theorem dual_slice (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)
    (b : Basis Slot ℝ V) (F : Tensor V 0 4) (c j : Slot) :
    leftDual L o (slice F (b c) (b j)) = slice (leftDual L o F) (b c) (b j) := by
  refine form_ext b fun a i => ?_
  have h₂ (u v : Slot) : ![u,v] = Fin.cons u (Fin.cons v (Fin.elim0 : Fin 0 → Slot)) := by
    funext k; fin_cases k <;> rfl
  have h₄ (u v : Slot) : ![u,v,c,j] = Fin.cons u (Fin.cons v ![c,j]) := by
    funext k; fin_cases k <;> rfl
  rw [form_slice,form,Matrix.of_apply,entries,h₂ a i,h₄ a i,leftDual_components,leftDual_components]
  simp only [← h₂,← h₄]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
  exact congrArg (_ * ·) (form_slice b F u v c j)

theorem cross_slices (b : Basis Slot ℝ V) (hs : ∀ x y, L x y = L y x)
    (F G : Tensor V 0 4) (a d c e : Slot) :
    entries b (cross L F G) a d c e =
      ∑ j, ∑ q, (Matrix.of fun p q => L (b p) (b q))⁻¹ j q *
        form b (couple L (slice F (b c) (b j)) (slice G (b e) (b q))) a d := by
  rw [cross_coordinates b hs]
  simp only [form_couple b hs,form_slice,Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2,j]
    rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  ring

theorem Q_slices (b : Basis Slot ℝ V) (hs : ∀ x y, L x y = L y x)
    (o : Orientation ℝ V Slot) (F : Tensor V 0 4) (a d c e : Slot) :
    entries b (Q L o F) a d c e =
      ∑ j, ∑ q, (Matrix.of fun p q => L (b p) (b q))⁻¹ j q *
        form b (tensor L o (slice F (b c) (b j)) (slice F (b e) (b q))) a d := by
  simp only [Q,mixed,entries_add,Pi.add_apply,cross_slices b hs,form_tensor,dual_slice,
    mul_add,Finset.sum_add_distrib]

end Curvature.Bel.Maxwell
