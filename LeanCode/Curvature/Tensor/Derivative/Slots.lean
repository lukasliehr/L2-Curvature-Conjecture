import Curvature.Tensor.Derivative.Action

/-!
# The two signs of the connection action

Each term in the derivative of a tensor power has Kronecker deltas at
all but one position. Summing out those deltas leaves one free component
index. This proves the coordinate formula for every rank in Definition 10.22.
-/

open Finset Function
open scoped Matrix

noncomputable section

namespace Curvature.Tensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r s : ℕ}

private theorem slot_sum (I : Fin r → ι) (i : Fin r) (g : ι → ℝ)
    (f : (Fin r → ι) → ℝ) :
    (∑ K : Fin r → ι, (∏ j ∈ univ.erase i, (1 : Matrix ι ι ℝ) (I j) (K j)) *
        g (K i) * f K) = ∑ a, g a * f (update I i a) := by
  let e (a : ι) := update I i a
  have he : Injective e := by
    intro a b hab
    simpa [e] using congrFun hab i
  rw [← sum_subset (subset_univ (univ.image e)) (by
    intro K _ hk
    have hex : ∃ j, j ≠ i ∧ I j ≠ K j := by
      by_contra! h
      apply hk
      refine mem_image.mpr ⟨K i, mem_univ _, ?_⟩
      funext j
      by_cases hj : j = i
      · simp [e, hj]
      · simp [e, update_of_ne hj, h j hj]
    obtain ⟨j, hj, hne⟩ := hex
    have hz : (∏ k ∈ univ.erase i, (1 : Matrix ι ι ℝ) (I k) (K k)) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ j⟩) (by simp [hne])
    rw [hz, zero_mul, zero_mul]), sum_image he.injOn]
  refine sum_congr rfl fun a _ => ?_
  have h1 : (∏ j ∈ univ.erase i, (1 : Matrix ι ι ℝ) (I j) (e a j)) = 1 := by
    refine prod_eq_one fun j hj => ?_
    have hj' : j ≠ i := (mem_erase.mp hj).1
    change (1 : Matrix ι ι ℝ) (I j) (Function.update I i a j) = 1
    rw [Function.update_of_ne hj', Matrix.one_apply_eq]
  rw [h1, one_mul]
  simp [e]

theorem upper_action (Γ : Matrix ι ι ℝ) (W : Entries ι r s) (I : Fin r → ι) (J : Fin s → ι) :
    (infinitesimal r Γ * W) I J =
      ∑ i, ∑ k, Γ (I i) k * W (update I i k) J := by
  simp only [Matrix.mul_apply, infinitesimal, powerDifferential, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => slot_sum I i (fun k => Γ (I i) k) (fun K => W K J)

omit [Fintype ι] in
theorem infinitesimal_transpose (r : ℕ) (Γ : Matrix ι ι ℝ) :
    (infinitesimal r Γ)ᵀ = infinitesimal r Γᵀ := by
  ext I J
  simp only [infinitesimal, powerDifferential, Matrix.transpose_apply, Matrix.of_apply]
  refine sum_congr rfl fun i _ => congrArg (· * Γ (J i) (I i)) ?_
  refine prod_congr rfl fun j _ => ?_
  by_cases h : J j = I j
  · rw [h]
  · simp [h, Ne.symm h]

theorem lower_action (Γ : Matrix ι ι ℝ) (W : Entries ι r s) (I : Fin r → ι) (J : Fin s → ι) :
    (W * infinitesimal s Γ) I J =
      ∑ j, ∑ k, Γ k (J j) * W I (update J j k) := by
  change (W * infinitesimal s Γ)ᵀ J I = _
  rw [Matrix.transpose_mul, infinitesimal_transpose, upper_action]
  rfl

theorem covar_apply (Γ : Matrix ι ι ℝ) (W D : Entries ι r s) (I : Fin r → ι) (J : Fin s → ι) :
    covar Γ W D I J = D I J +
      (∑ i, ∑ k, Γ (I i) k * W (update I i k) J) -
      ∑ j, ∑ k, Γ k (J j) * W I (update J j k) := by
  rw [covar, Matrix.sub_apply, Matrix.add_apply, upper_action, lower_action]

end Curvature.Tensor
