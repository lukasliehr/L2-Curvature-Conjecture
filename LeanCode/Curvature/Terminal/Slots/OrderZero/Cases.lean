import Curvature.Terminal.Slots.OrderZero.Algebra

/-!
# All sixteen subsets of the four curvature slots

For `st:fd189-1:curvature-slots` the order of the free arguments is
the increasing order on the complement of the temporal positions.
Skewness eliminates any repeated normal within a pair.
-/

open Module Set
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions
open DivCurl.MaximalVacuum (slotEmbedding)

def read (R : Components) (J : Fin 4 → Slot) := R (J 0) (J 1) (J 2) (J 3)

def Solves (τ : Finset (Fin 4)) : Prop :=
  ∃ e : Expression (4 - τ.card) 2, ∀ {A : Inputs} {R : Components}, Equations A R →
    ∀ J : Fin (4 - τ.card) → Spatial, value A e J = read R (slotEmbedding τ J)

private theorem timeIndex (τ : Finset (Fin 4)) (J : Fin (4 - τ.card) → Spatial)
    {i : Fin 4} (hi : i ∈ τ) : slotEmbedding τ J i = 0 := by
  have he : i ∈ range (τ.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨k,rfl⟩ := he
  rw [show τ.orderEmbOfFin rfl k = slotOrder τ (.inl k) from rfl]
  simp [slotEmbedding]

private theorem solve (τ : Finset (Fin 4)) {n : ℕ} (h : n = 4 - τ.card)
    (f : Fin n → Fin 4) (hf : ∀ i, f i ∉ τ) (hm : StrictMono f)
    (w : (Fin n → Spatial) → Fin 4 → Slot)
    (ht : ∀ J i, i ∈ τ → w J i = 0) (hs : ∀ J i, w J (f i) = (J i).succ)
    (e : Expression n 2) (he : ∀ {A R}, Equations A R →
      ∀ J : Fin n → Spatial, value A e J = read R (w J)) : Solves τ := by
  subst n
  have he' : f = τᶜ.orderEmbOfFin (spatial_card τ) :=
    Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_compl.mpr (hf i)) hm
  refine ⟨e,fun H J => (he H J).trans (congrArg _ ?_)⟩
  funext k
  obtain ⟨i,rfl⟩ := (slotOrder τ).surjective k
  cases i with
  | inl i =>
    have hmem : slotOrder τ (.inl i) ∈ τ := τ.orderEmbOfFin_mem rfl i
    exact (ht J _ hmem).trans (timeIndex _ _ hmem).symm
  | inr i =>
    have hh : slotOrder τ (.inr i) = f i := (congrFun he' i).symm
    rw [show w J (slotOrder τ (.inr i)) = (J i).succ from hh.symm ▸ hs J i]
    simp [slotEmbedding]

private theorem patternEmpty : Solves ∅ := by
  refine solve _ (n := 4) (by decide) ![0,1,2,3] ?_ ?_
    (fun J => ![(J 0).succ,(J 1).succ,(J 2).succ,(J 3).succ]) ?_ ?_ (spatial) ?_
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro J i; fin_cases i <;> simp +decide
  · intro J i; fin_cases i <;> rfl
  · intro A R H J
    change value A _ J = R (J 0).succ (J 1).succ (J 2).succ (J 3).succ
    rw [spatial_value H J]

private theorem pattern0 : Solves {0} := by
  refine solve _ (n := 3) (by decide) ![1,2,3] ?_ ?_
    (fun J => ![0,(J 0).succ,(J 1).succ,(J 2).succ]) ?_ ?_ (singleFirst (-1)) ?_
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro J i; fin_cases i <;> simp +decide
  · intro J i; fin_cases i <;> rfl
  · intro A R H J
    change value A _ J = R 0 (J 0).succ (J 1).succ (J 2).succ
    rw [singleFirst_value H (-1) J,neg_one_mul,H.symmetry.first 0 (J 0).succ (J 1).succ (J 2).succ]

private theorem pattern1 : Solves {1} := by
  refine solve _ (n := 3) (by decide) ![0,2,3] ?_ ?_
    (fun J => ![(J 0).succ,0,(J 1).succ,(J 2).succ]) ?_ ?_ (singleFirst 1) ?_
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro J i; fin_cases i <;> simp +decide
  · intro J i; fin_cases i <;> rfl
  · intro A R H J
    change value A _ J = R (J 0).succ 0 (J 1).succ (J 2).succ
    rw [singleFirst_value H 1 J,one_mul]

private theorem pattern2 : Solves {2} := by
  refine solve _ (n := 3) (by decide) ![0,1,3] ?_ ?_
    (fun J => ![(J 0).succ,(J 1).succ,0,(J 2).succ]) ?_ ?_ (single (-1)) ?_
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro J i; fin_cases i <;> simp +decide
  · intro J i; fin_cases i <;> rfl
  · intro A R H J
    change value A _ J = R (J 0).succ (J 1).succ 0 (J 2).succ
    rw [single_value H (-1) J,neg_one_mul,H.symmetry.second (J 0).succ (J 1).succ 0 (J 2).succ]

private theorem pattern3 : Solves {3} := by
  refine solve _ (n := 3) (by decide) ![0,1,2] ?_ ?_
    (fun J => ![(J 0).succ,(J 1).succ,(J 2).succ,0]) ?_ ?_ (single 1) ?_
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro J i; fin_cases i <;> simp +decide
  · intro J i; fin_cases i <;> rfl
  · intro A R H J
    change value A _ J = R (J 0).succ (J 1).succ (J 2).succ 0
    rw [single_value H 1 J,one_mul]

private theorem pattern02 : Solves {0,2} := by
  refine solve _ (n := 2) (by decide) ![1,3] ?_ ?_
    (fun J => ![0,(J 0).succ,0,(J 1).succ]) ?_ ?_ (double 1) ?_
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro J i; fin_cases i <;> simp +decide
  · intro J i; fin_cases i <;> rfl
  · intro A R H J
    change value A _ J = R 0 (J 0).succ 0 (J 1).succ
    rw [double_value H 1 J,one_mul,H.symmetry.reverse]

private theorem pattern03 : Solves {0,3} := by
  refine solve _ (n := 2) (by decide) ![1,2] ?_ ?_
    (fun J => ![0,(J 0).succ,(J 1).succ,0]) ?_ ?_ (double (-1)) ?_
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro J i; fin_cases i <;> simp +decide
  · intro J i; fin_cases i <;> rfl
  · intro A R H J
    change value A _ J = R 0 (J 0).succ (J 1).succ 0
    rw [double_value H (-1) J,neg_one_mul,H.symmetry.first 0 (J 0).succ (J 1).succ 0]

private theorem pattern12 : Solves {1,2} := by
  refine solve _ (n := 2) (by decide) ![0,3] ?_ ?_
    (fun J => ![(J 0).succ,0,0,(J 1).succ]) ?_ ?_ (double (-1)) ?_
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro J i; fin_cases i <;> simp +decide
  · intro J i; fin_cases i <;> rfl
  · intro A R H J
    change value A _ J = R (J 0).succ 0 0 (J 1).succ
    rw [double_value H (-1) J,neg_one_mul,H.symmetry.second (J 0).succ 0 0 (J 1).succ]

private theorem pattern13 : Solves {1,3} := by
  refine solve _ (n := 2) (by decide) ![0,2] ?_ ?_
    (fun J => ![(J 0).succ,0,(J 1).succ,0]) ?_ ?_ (double 1) ?_
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro J i; fin_cases i <;> simp +decide
  · intro J i; fin_cases i <;> rfl
  · intro A R H J
    change value A _ J = R (J 0).succ 0 (J 1).succ 0
    rw [double_value H 1 J,one_mul]

theorem order_zero (τ : Finset (Fin 4)) : Solves τ := by
  by_cases h₁ : 0 ∈ τ ∧ 1 ∈ τ
  · refine ⟨[],fun H J => ?_⟩
    rw [read,timeIndex τ J h₁.1,timeIndex τ J h₁.2,H.symmetry.toPairSkew.first_diag]
    rfl
  by_cases h₂ : 2 ∈ τ ∧ 3 ∈ τ
  · refine ⟨[],fun H J => ?_⟩
    rw [read,timeIndex τ J h₂.1,timeIndex τ J h₂.2,H.symmetry.toPairSkew.second_diag]
    rfl
  have hl : (0 ∈ τ ∧ 1 ∉ τ) ∨ (0 ∉ τ ∧ 1 ∈ τ) ∨ (0 ∉ τ ∧ 1 ∉ τ) := by tauto
  have hr : (2 ∈ τ ∧ 3 ∉ τ) ∨ (2 ∉ τ ∧ 3 ∈ τ) ∨ (2 ∉ τ ∧ 3 ∉ τ) := by tauto
  clear h₁ h₂
  rcases hl with ⟨h₀,h₁⟩|⟨h₀,h₁⟩|⟨h₀,h₁⟩ <;>
    rcases hr with ⟨h₂,h₃⟩|⟨h₂,h₃⟩|⟨h₂,h₃⟩
  · have he : τ = {0,2} := by
      ext k
      fin_cases k <;> simp [h₀,h₁,h₂,h₃]
    rw [he]
    exact pattern02
  · have he : τ = {0,3} := by
      ext k
      fin_cases k <;> simp [h₀,h₁,h₂,h₃]
    rw [he]
    exact pattern03
  · have he : τ = {0} := by
      ext k
      fin_cases k <;> simp [h₀,h₁,h₂,h₃]
    rw [he]
    exact pattern0
  · have he : τ = {1,2} := by
      ext k
      fin_cases k <;> simp [h₀,h₁,h₂,h₃]
    rw [he]
    exact pattern12
  · have he : τ = {1,3} := by
      ext k
      fin_cases k <;> simp [h₀,h₁,h₂,h₃]
    rw [he]
    exact pattern13
  · have he : τ = {1} := by
      ext k
      fin_cases k <;> simp [h₀,h₁,h₂,h₃]
    rw [he]
    exact pattern1
  · have he : τ = {2} := by
      ext k
      fin_cases k <;> simp [h₀,h₁,h₂,h₃]
    rw [he]
    exact pattern2
  · have he : τ = {3} := by
      ext k
      fin_cases k <;> simp [h₀,h₁,h₂,h₃]
    rw [he]
    exact pattern3
  · have he : τ = ∅ := by
      ext k
      fin_cases k <;> simp [h₀,h₁,h₂,h₃]
    rw [he]
    exact patternEmpty

end Curvature.Terminal.Slots
