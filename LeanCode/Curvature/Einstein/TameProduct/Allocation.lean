import Curvature.Einstein.EuclideanNorms.Basic

/-!
# Allocating the Sobolev orders among finitely many factors

For `st:fd029-1:tame-product`, choose one L² factor or a pair in
L³ and L⁶. Every other factor uses the supremum norm. The sum of
additional derivatives above order two is at most r−2.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Einstein.Tame

open Weighted (X)

variable {ι : Type*}

private theorem remaining (S : Finset ι) (A : ι → X → ℝ) (M : ι → ℝ≥0∞)
    (hA : ∀ i ∈ S, Continuous (A i)) (hM : ∀ i ∈ S, eLpNorm (A i) ∞ volume ≤ M i)
    (f : X → ℝ) (hf : Continuous f) :
    eLpNorm (fun x => f x * ∏ i ∈ S, A i x) 2 volume ≤
      eLpNorm f 2 volume * ∏ i ∈ S, M i := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi,← mul_assoc]
    have h := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      (fun j hj => hM j (Finset.mem_insert_of_mem hj)) _
      (hf.mul (hA i (Finset.mem_insert_self _ _)))
    have hh : eLpNorm (fun x => f x * A i x) 2 volume ≤ eLpNorm f 2 volume * M i :=
      (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 (A i) hf.aestronglyMeasurable).trans
        (mul_le_mul_right (hM i (Finset.mem_insert_self _ _)) _)
    exact h.trans (mul_le_mul_left hh _)

private theorem pair (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g) :
    eLpNorm (fun x => f x * g x) 2 volume ≤ eLpNorm f 3 volume * eLpNorm g 6 volume := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  exact eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2) (f := g) (φ := f) hg.aestronglyMeasurable hf.aestronglyMeasurable

private theorem split_order [DecidableEq ι] {r : ℕ} (S : Finset ι) (b : ι → ℕ)
    (hs : S.Nonempty) (hr : 2 ≤ r) (hb : ∑ i ∈ S, b i ≤ r) :
    (∃ i ∈ S, b i - 2 + ∑ j ∈ S.erase i, b j ≤ r-2) ∨
    (∃ i ∈ S, ∃ j ∈ S.erase i, b i = 1 ∧ b j = 1 ∧
      ∑ k ∈ (S.erase i).erase j, b k ≤ r-2) := by
  by_cases hh : ∃ i ∈ S, 2 ≤ b i
  · obtain ⟨i,hi,hbi⟩ := hh
    rw [← S.add_sum_erase b hi] at hb
    exact .inl ⟨i,hi,by omega⟩
  push Not at hh
  by_cases h : ∃ i ∈ S, b i = 1
  · obtain ⟨i,hi,hbi⟩ := h
    by_cases h' : ∃ j ∈ S.erase i, b j = 1
    · obtain ⟨j,hj,hbj⟩ := h'
      rw [← S.add_sum_erase b hi,← (S.erase i).add_sum_erase b hj] at hb
      exact .inr ⟨i,hi,j,hj,hbi,hbj,by omega⟩
    · push Not at h'
      have hz : ∑ j ∈ S.erase i, b j = 0 := Finset.sum_eq_zero fun j hj => by
        have := hh j (Finset.mem_of_mem_erase hj)
        have := h' j hj
        omega
      exact .inl ⟨i,hi,by omega⟩
  · push Not at h
    obtain ⟨i,hi⟩ := hs
    have hz (j) (hj : j ∈ S) : b j = 0 := by
      have := hh j hj
      have := h j hj
      omega
    exact .inl ⟨i,hi,by
      rw [hz i hi,Finset.sum_eq_zero fun j hj => hz j (Finset.mem_of_mem_erase hj)]
      exact Nat.zero_le _⟩

theorem allocate {r : ℕ} (S : Finset ι) (b : ι → ℕ) (A : ι → X → ℝ)
    (M : ι → ℕ → ℝ≥0∞) (hs : S.Nonempty) (hr : 2 ≤ r) (hb : ∑ i ∈ S, b i ≤ r)
    (hc : ∀ i ∈ S, Continuous (A i))
    (h2 : ∀ i ∈ S, eLpNorm (A i) 2 volume ≤ M i (b i - 2))
    (h36 : ∀ i ∈ S, b i = 1 →
      eLpNorm (A i) 3 volume ≤ M i 0 ∧ eLpNorm (A i) 6 volume ≤ M i 0)
    (ht : ∀ i ∈ S, b i ≤ r-2 → eLpNorm (A i) ∞ volume ≤ M i (b i)) :
    ∃ c : ι → ℕ, (∑ i ∈ S, c i ≤ r-2) ∧
      eLpNorm (fun x => ∏ i ∈ S, A i x) 2 volume ≤ ∏ i ∈ S, M i (c i) := by
  classical
  rcases split_order S b hs hr hb with ⟨i,hi,hl⟩|⟨i,hi,j,hj,hbi,hbj,hl⟩
  · let c := fun j => if j = i then b i - 2 else b j
    have he (j) (hj : j ∈ S.erase i) : c j = b j := if_neg (Finset.mem_erase.mp hj).1
    refine ⟨c,?_,?_⟩
    · rw [← S.add_sum_erase c hi,Finset.sum_congr rfl he,show c i = b i - 2 from if_pos rfl]
      exact hl
    have hsup (j) (hj : j ∈ S.erase i) : eLpNorm (A j) ∞ volume ≤ M j (c j) := by
      rw [he j hj]
      exact ht j (Finset.mem_of_mem_erase hj)
        ((Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hj).trans
          ((Nat.le_add_left _ _).trans hl))
    have h := remaining (S.erase i) A (fun j => M j (c j))
      (fun _ hj => hc _ (Finset.mem_of_mem_erase hj)) hsup _ (hc i hi)
    have hA (x) := S.mul_prod_erase (fun j => A j x) hi
    simp_rw [← hA]
    rw [← S.mul_prod_erase (fun j => M j (c j)) hi,show c i = b i - 2 from if_pos rfl]
    exact h.trans (mul_le_mul_left (h2 i hi) _)
  · let D := (S.erase i).erase j
    let c := fun k => if k = i ∨ k = j then 0 else b k
    have he (k) (hk : k ∈ D) : c k = b k :=
      if_neg (not_or.mpr ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1,
        (Finset.mem_erase.mp hk).1⟩)
    have hi' : c i = 0 := if_pos (.inl rfl)
    have hj' : c j = 0 := if_pos (.inr rfl)
    have hs' : D ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    refine ⟨c,?_,?_⟩
    · rw [← S.add_sum_erase c hi,← (S.erase i).add_sum_erase c hj,hi',hj',zero_add,zero_add]
      exact (Finset.sum_congr rfl he).trans_le hl
    have hsup (k) (hk : k ∈ D) : eLpNorm (A k) ∞ volume ≤ M k (c k) := by
      rw [he k hk]
      exact ht k (hs' hk) ((Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hk).trans hl)
    have hjS := Finset.mem_of_mem_erase hj
    have h := remaining D A (fun k => M k (c k)) (fun _ hk => hc _ (hs' hk)) hsup _
      ((hc i hi).mul (hc j hjS))
    have hA (x) : ∏ k ∈ S, A k x = A i x * A j x * ∏ k ∈ D, A k x := by
      rw [← S.mul_prod_erase (fun k => A k x) hi,
        ← (S.erase i).mul_prod_erase (fun k => A k x) hj,← mul_assoc]
    simp_rw [hA]
    rw [← S.mul_prod_erase (fun k => M k (c k)) hi,
      ← (S.erase i).mul_prod_erase (fun k => M k (c k)) hj,hi',hj',← mul_assoc]
    exact h.trans (mul_le_mul_left ((pair _ _ (hc i hi) (hc j hjS)).trans
      (mul_le_mul' (h36 i hi hbi).1 (h36 j hjS hbj).2)) _)

end Curvature.Einstein.Tame
