import Curvature.Wave.Commuted.Equation

/-!
# Support-independent bounds for the commutator

For `st:a3-linear-wave:support-independent`, every nonzero β leaves
at most m−1 derivatives on the time derivative and at most m on the
solution. The projection bounds are contractions in every order.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Commuted
open Sobolev Mixed
open Multipliers (Field coefficient mulH partialSlot partialSlot_bound partialSlot_weak)

variable {d q m : ℕ} {α β : MultiIndex d}

private theorem times_bound {A : Field d m q} {M c : ℝ} (hA : ‖A‖ ≤ M) (β : MultiIndex d)
    {u : L d q} (hu : ‖u‖ ≤ c) : ‖multiply (coefficient A β) u‖ ≤ M * c :=
  ((multiply (coefficient A β)).le_opNorm _).trans
    (mul_le_mul ((multiply_norm_le _).trans ((Multipliers.coefficient_norm A β).trans hA))
      hu (norm_nonneg _) ((norm_nonneg _).trans hA))

variable (P : Cutoff) {A₀ : Field d m q} {A : Fin d → Field d m q} {B : Field d m q}
    {M : ℝ} (U : H d q ↑(m+1:ℕ)) (V : H d q m)

theorem term_bound (h₀ : ‖A₀‖ ≤ M) (hA : ∀ j, ‖A j‖ ≤ M) (hB : ‖B‖ ≤ M)
    (ha : α ∈ indices d m) (hb : β ∈ (subindices α).erase 0) :
    ‖term P m A₀ A B U V α β‖ ≤
      M * (‖lower (Nat.cast_le.mpr (Nat.sub_le m 1)) V‖ +
        ((d:ℝ)+1) * ‖lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) U‖) := by
  let Z := P.H ↑(m+1:ℕ) U
  let Y := lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) U
  let W := lower (Nat.cast_le.mpr (Nat.sub_le m 1)) V
  have ht := (Multipliers.degree_sub_lt hb).trans_le (mem_indices.mp ha)
  have he : α-β ∈ indices d m := mem_indices.mpr ht.le
  have h₁ : ‖partialSlot m (α-β) V‖ ≤ ‖W‖ := by
    rw [← partialSlot_lower (Nat.sub_le m 1) (mem_indices.mpr (by omega))]
    exact partialSlot_bound _ _
  have h₂ (j : Fin d) : ‖partialSlot m (α-β) (spatialPartial m j Z)‖ ≤ ‖Y‖ := by
    rw [partialSlot_spatial he,show Z = P.H ↑(m+1:ℕ) U from rfl,partialH1_cutoff P he]
    exact (weakD_bound _ _).trans ((P.H_norm _).trans (partialH1_lower_bound ht U))
  have h₃ : ‖partialSlot m (α-β) (lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) Z)‖ ≤ ‖Y‖ := by
    rw [← value_partialH1 he,show Z = P.H ↑(m+1:ℕ) U from rfl,partialH1_cutoff P he,
      P.value_eq,value_partialH1 he]
    exact (P.L_norm _).trans (partialSlot_bound _ _)
  let Zj := fun j => multiply (coefficient (A j) β) (partialSlot m (α-β) (spatialPartial m j Z))
  have hj : ‖∑ j, Zj j‖ ≤ (d:ℝ) * (M * ‖Y‖) := by
    refine (norm_sum_le _ _).trans ?_
    have hf := Finset.sum_le_sum (s := Finset.univ) fun j _ => times_bound (hA j) β (h₂ j)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hf
  unfold term
  refine (norm_add_le _ _).trans ((add_le_add (times_bound h₀ β h₁)
    ((P.L_norm _).trans ((norm_add_le _ _).trans (add_le_add hj (times_bound hB β h₃))))).trans ?_)
  change M * ‖W‖ + ((d:ℝ) * (M * ‖Y‖) + M * ‖Y‖) ≤ M * (‖W‖ + ((d:ℝ)+1) * ‖Y‖)
  exact le_of_eq (by ring)

theorem remainder_bound (h₀ : ‖A₀‖ ≤ M) (hA : ∀ j, ‖A j‖ ≤ M) (hB : ‖B‖ ≤ M)
    (ha : α ∈ indices d m) :
    ‖remainder P m A₀ A B U V α‖ ≤
      2 ^ (∑ i, α i) * M * (‖lower (Nat.cast_le.mpr (Nat.sub_le m 1)) V‖ +
        ((d:ℝ)+1) * ‖lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) U‖) := by
  let c := M * (‖lower (Nat.cast_le.mpr (Nat.sub_le m 1)) V‖ +
      ((d:ℝ)+1) * ‖lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) U‖)
  have hc : 0 ≤ c := by
    have := (norm_nonneg _).trans h₀
    unfold c
    positivity
  rw [remainder,norm_neg,mul_assoc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun β => (binomial α β : ℝ) * c)
    (fun β hb => ?_)).trans ?_)
  · rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (term_bound P U V h₀ hA hB ha hb) (Nat.cast_nonneg _)
  · rw [← Finset.sum_mul,Multipliers.nonzero_binomial]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hc

end Curvature.Wave.Commuted
