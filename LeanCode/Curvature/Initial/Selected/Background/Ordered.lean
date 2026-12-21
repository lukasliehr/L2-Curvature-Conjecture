import Curvature.Initial.Selected.Background.Integer
import Curvature.Analysis.MixedProduct.Indices
import Mathlib.Data.List.Permutation

/-!
# Ordered arrays through second order in any dimension

For `st:initial-bounds:selected-phase:background` each word has
length at most two. The words of fixed multiplicity inject into
the permutations of the canonical list. This includes the empty
word and repeats only the genuinely mixed second partials.
-/

open Finset
noncomputable section

namespace Curvature.Initial.Selected.Background
open Sobolev (L2Class MultiIndex indices multiplicity)

abbrev Ordered (d : ℕ) := Σ j : Fin 3, Fin j.val → Fin d

variable {d : ℕ}

def labels (σ : Ordered d) := List.ofFn σ.2

theorem labels_injective : Function.Injective (labels (d := d)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have hh := congrArg List.length he
  simp only [labels,List.length_ofFn] at hh
  have hij := Fin.ext hh
  subst j
  exact congrArg (Sigma.mk i) (List.ofFn_injective he)

def index (σ : Ordered d) : ↥(indices d 2) :=
  ⟨multiplicity (labels σ),by
    have he := (Sobolev.coordinateDirections_perm (labels σ)).length_eq
    rw [List.length_map,Sobolev.coordinateDirections_length] at he
    rw [Sobolev.mem_indices,← he,labels,List.length_ofFn]
    exact Nat.le_of_lt_succ σ.1.isLt⟩

theorem count_le (α : ↥(indices d 2)) :
    (univ.filter fun σ : Ordered d => index σ = α).card ≤ 2 := by
  let l := Mixed.word α.val
  refine le_trans (b := l.permutations.toFinset.card)
    (Finset.card_le_card_of_injOn labels ?_ labels_injective.injOn)
    (l.permutations.toFinset_card_le.trans ?_)
  · intro σ hσ
    have hh := congrArg Subtype.val (Finset.mem_filter.mp hσ).2
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (List.perm_iff_count.mpr fun i => by
      change multiplicity (labels σ) i = multiplicity (Mixed.word α.val) i
      rw [Mixed.multiplicity_word]
      exact congrFun hh i))
  · have hl : l.length ≤ 2 := by
      simpa only [l,Mixed.word,List.length_flatMap,List.length_replicate,
        ← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] using
        Sobolev.mem_indices.mp α.property
    rw [List.length_permutations]
    exact (Nat.factorial_le hl).trans (by decide)

theorem ordered_two {E : Type*} [NormedAddCommGroup E] (g : MultiIndex d → L2Class d E) :
    (∑ σ : Ordered d, ‖g (index σ).val‖^2) ≤ 2 * W 2 g ^ 2 := by
  rw [W_sq,← Finset.sum_attach (indices d 2),← Finset.sum_fiberwise Finset.univ index]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have he : (∑ σ ∈ univ.filter (fun σ : Ordered d => index σ = α), ‖g (index σ).val‖^2) =
      (∑ _σ ∈ univ.filter (fun σ : Ordered d => index σ = α), ‖g α.val‖^2) :=
    Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
  rw [he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_le α) (sq_nonneg _)

end Curvature.Initial.Selected.Background
