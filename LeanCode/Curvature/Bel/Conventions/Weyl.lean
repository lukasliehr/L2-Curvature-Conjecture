import Curvature.Bel.Conventions.Fibre

/-!
# Algebraic Weyl tensors

Definition 19.1 (`st:bel:conventions`), (C6). The Weyl predicate has
no choice of basis or orientation. To compare it to Section 122, we
change the cyclic sum by exchanging pairs and prove the converse
from an arbitrary Lorentz frame by tensor extensionality.
-/

open Module
noncomputable section

namespace Curvature.Bel
open Tensor Tensor.WeightedContractions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {F : Tensor V 0 4}

theorem cyclic_reorder {ι : Type*} {U : FourArray ι} (h : PairSymm U) (i j k l : ι) :
    U i j k l + U j k i l + U k i j l =
      U i j k l + U i k l j + U i l j k := by
  rw [h.exchange j k i l,h.reverse k i j l,add_right_comm]

variable [FiniteDimensional ℝ V]

/-- Metric trace over slots one and three. -/
def trace13 (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Tensor V 0 4) : Tensor V 0 2 :=
  tracePair L (permute (Equiv.swap (1 : Slot) 2) F)

theorem trace13_components (b : Basis Slot ℝ V) (hs : ∀ x y, L x y = L y x)
    (F : Tensor V 0 4) (j l : Slot) :
    components b 0 2 (trace13 L F) (Fin.elim0,![j,l]) =
      ∑ i, ∑ k, (Matrix.of fun p q => L (b p) (b q))⁻¹ i k * entries b F i j k l := by
  rw [trace13,tracePair_components L b hs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have h : (Fin.cons i (Fin.cons k ![j,l])) ∘ (Equiv.swap (1 : Slot) 2).symm =
      ![i,j,k,l] := by funext a; fin_cases a <;> rfl
  rw [permute_components,h]
  rfl

theorem trace13_frame (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (F : Tensor V 0 4) (j l : Slot) :
    components b 0 2 (trace13 L F) (Fin.elim0,![j,l]) =
      WeylArray.ricci (entries b F) j l := by
  rw [trace13_components b (symmetric hb)]
  simp [inverse_gram_eq hb,WeylArray.lorentz,Matrix.diagonal_apply,ite_mul,WeylArray.ricci]

structure IsWeyl (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Tensor V 0 4) : Prop
    extends PairSymm (value F) where
  cyclic : ∀ x y z w, value F x y z w + value F y z x w + value F z x y w = 0
  trace : trace13 L F = 0

theorem IsWeyl.entries (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0) :
    WeylArray.IsWeyl (entries b F) where
  first i j k l := by rw [entries_apply,entries_apply,h.first]
  second i j k l := by rw [entries_apply,entries_apply,h.second]
  exchange i j k l := by rw [entries_apply,entries_apply,h.exchange]
  cyclic i j k l := by
    simp only [entries_apply]
    rw [← cyclic_reorder h.toPairSymm, h.cyclic]
  trace j l := by rw [← trace13_frame hb,h.trace,map_zero]; rfl

def flipPairs : Equiv.Perm Slot :=
  (Equiv.swap 0 2).trans (Equiv.swap 1 3)

private def cycle : Equiv.Perm Slot :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

/-- Frame tests imply the identities on all vectors in all free slots. -/
theorem isWeyl_of_entries (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (h : WeylArray.IsWeyl (entries b F)) : IsWeyl L F := by
  have h₁ : F = -permute (Equiv.swap (0 : Slot) 1) F := by
    refine entries_ext b fun i j k l => ?_
    rw [entries_neg,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,entries_permute]
    exact h.first i j k l
  have h₂ : F = -permute (Equiv.swap (2 : Slot) 3) F := by
    refine entries_ext b fun i j k l => ?_
    rw [entries_neg,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,entries_permute]
    exact h.second i j k l
  have h₃ : F = permute flipPairs F := by
    refine entries_ext b fun i j k l => ?_
    rw [entries_permute]
    exact h.exchange i j k l
  have h₄ : F + permute cycle F + permute cycle.symm F = 0 := by
    refine entries_ext b fun i j k l => ?_
    simp only [entries_add,Pi.add_apply,entries_permute,entries_zero,Pi.zero_apply]
    exact (cyclic_reorder h.toPairSymm i j k l).trans (h.cyclic i j k l)
  have hv (A : Tensor V 0 4) (x y z w : V) :
      value (-A) x y z w = -value A x y z w := by simp [value]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · intro x y z w
    exact (congrArg (fun A => value A x y z w) h₁).trans
      ((hv _ x y z w).trans (congrArg Neg.neg (value_permute _ _ x y z w)))
  · intro x y z w
    exact (congrArg (fun A => value A x y z w) h₂).trans
      ((hv _ x y z w).trans (congrArg Neg.neg (value_permute _ _ x y z w)))
  · intro x y z w
    exact (congrArg (fun A => value A x y z w) h₃).trans
      (value_permute _ _ x y z w)
  · intro x y z w
    have hc := congrArg (fun A => value A x y z w) h₄
    have va (A B : Tensor V 0 4) :
        value (A+B) x y z w = value A x y z w + value B x y z w := by simp [value]
    have vz : value (0 : Tensor V 0 4) x y z w = 0 := by simp [value]
    simp only [va,vz,value_permute] at hc
    exact hc
  · apply (components b 0 2).injective
    funext ⟨I,J⟩
    rw [show I = Fin.elim0 from Subsingleton.elim _ _,
      show J = ![J 0,J 1] by funext i; fin_cases i <;> rfl,
      trace13_frame hb,h.trace,map_zero]
    rfl

theorem isWeyl_iff (hb : Observer.LorentzFrame L.toLinearMap b 0) :
    IsWeyl L F ↔ WeylArray.IsWeyl (entries b F) :=
  ⟨fun h => h.entries hb, isWeyl_of_entries hb⟩

end Curvature.Bel
