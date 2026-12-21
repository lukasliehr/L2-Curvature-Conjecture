import Curvature.Analysis.MixedProduct.Open

/-!
# Coordinate products at finite differentiability

Lemma 14.3 (`st:fm014-1:calculus`) and Part 20,
`st:fm208-1:coordinate-products` (1). We use the ordered words
and multi-index Pascal identity of the smooth mixed product rule.
Differentiability is needed only for indices strictly below the top order.
-/

open Set

noncomputable section

namespace Curvature.CoordinateProducts
open Sobolev Mixed

variable {d m : ℕ} {U : Set (Domain d)} {x : Domain d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Domain d → E} {η : Domain d → ℝ} {α β : MultiIndex d}

theorem order_step (α : MultiIndex d) (i : Fin d) :
    (∑ j, (α + unitIndex i) j) = (∑ j, α j) + 1 := by
  simp [unitIndex, Finset.sum_add_distrib]

theorem order_le (h : β ≤ α) : (∑ j, β j) ≤ ∑ j, α j :=
  Finset.sum_le_sum fun j _ => h j

theorem regular (hU : IsOpen U) (hq : ContDiffOn ℝ m q U) {k : ℕ}
    (hα : k + (∑ j, α j) ≤ m) : ContDiffOn ℝ k (derivs axis α q) U := by
  rw [derivs_axis]
  exact directional_contDiffOn hU hq (by simpa using hα)

private theorem diff (hU : IsOpen U) (hq : ContDiffOn ℝ m q U)
    (hα : (∑ j, α j) + 1 ≤ m) (hx : x ∈ U) :
    DifferentiableAt ℝ (derivs axis α q) x :=
  ((regular hU hq (k := 1) (by rwa [add_comm])).contDiffAt (hU.mem_nhds hx)).differentiableAt
    (by simp)

theorem step (hU : IsOpen U) (hq : ContDiffOn ℝ m q U)
    (hα : (∑ j, α j) + 1 ≤ m) (i : Fin d) (hx : x ∈ U) :
    derivs axis (α + unitIndex i) q x = fderiv ℝ (derivs axis α q) x (axis i) := by
  have hp := (word_add_perm α i).map axis
  simp only [word, axis, List.map_flatMap, List.map_replicate, List.map_cons] at hp
  rw [derivs_axis, derivs_axis]
  exact directional_perm (vs := coordinateDirections (α + unitIndex i)) hU hq
    (by rwa [coordinateDirections_length, order_step]) hp hx

theorem derivs_sum {ι : Type*} {s : Finset ι} {f : ι → Domain d → E}
    (hU : IsOpen U) (hf : ∀ i ∈ s, ContDiffOn ℝ m (f i) U) (hα : (∑ j, α j) ≤ m) :
    EqOn (derivs axis α (fun y => ∑ i ∈ s, f i y))
      (fun y => ∑ i ∈ s, derivs axis α (f i) y) U := by
  induction α using index_induction with
  | base => simp [EqOn]
  | step α j ih =>
    rw [order_step] at hα
    intro x hx
    have hd (i) (hi : i ∈ s) := diff hU (hf i hi) hα hx
    dsimp only
    rw [step hU (ContDiffOn.sum hf) hα j hx,
      ((ih (Nat.le_of_succ_le hα)).eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq,
      fderiv_fun_sum hd, sum_apply]
    exact Finset.sum_congr rfl fun i hi => (step hU (hf i hi) hα j hx).symm

/-- The subindex counts exactly the derivatives falling on the first
argument. This includes the empty word and arbitrary finite orders. -/
theorem bilinear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Domain d → E} {g : Domain d → F}
    (B : E →L[ℝ] F →L[ℝ] G) (hU : IsOpen U) (hf : ContDiffOn ℝ m f U)
    (hg : ContDiffOn ℝ m g U) (hα : (∑ j, α j) ≤ m) :
    EqOn (derivs axis α (fun y => B (f y) (g y))) (fun x =>
      ∑ β ∈ subindices α, binomial α β • B (derivs axis β f x) (derivs axis (α-β) g x)) U := by
  induction α using index_induction with
  | base => simp [EqOn, show (0 : MultiIndex d) - 0 = 0 from funext fun _ => rfl]
  | step α i ih =>
    rw [order_step] at hα
    intro x hx
    have lower {γ : MultiIndex d} (h : γ ≤ α) : (∑ j, γ j) + 1 ≤ m :=
      (Nat.add_le_add_right (order_le h) 1).trans hα
    have rem (β : MultiIndex d) : α - β ≤ α := fun _ => Nat.sub_le _ _
    let T (β : MultiIndex d) (y : Domain d) :=
      binomial α β • B (derivs axis β f y) (derivs axis (α-β) g y)
    have ht (β : MultiIndex d) (hβ : β ∈ subindices α) :=
      (B.hasFDerivAt_of_bilinear (diff hU hf (lower (mem_subindices.mp hβ)) hx).hasFDerivAt
        (diff hU hg (lower (rem β)) hx).hasFDerivAt).const_smul (binomial α β)
    have hd (β : MultiIndex d) (hβ : β ∈ subindices α) : DifferentiableAt ℝ (T β) x :=
      (ht β hβ).differentiableAt
    dsimp only
    rw [step hU (q := fun y => B (f y) (g y)) ((B.contDiff.comp_contDiffOn hf).clm_apply hg)
        hα i hx, ((ih (Nat.le_of_succ_le hα)).eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq,
      fderiv_fun_sum hd, sum_apply,
      sum_binomial_step α i (fun β γ => B (derivs axis β f x) (derivs axis γ g x))]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [step hU hf (lower (mem_subindices.mp hβ)) i hx,
      step hU hg (lower (rem β)) i hx]
    exact DFunLike.congr_fun (ht β hβ).fderiv (axis i)

/-- The subindex counts exactly the derivatives falling on the vector factor. -/
theorem leibniz (hU : IsOpen U) (hη : ContDiffOn ℝ m η U) (hq : ContDiffOn ℝ m q U)
    (hα : (∑ j, α j) ≤ m) :
    EqOn (derivs axis α (fun y => η y • q y)) (fun x =>
      ∑ β ∈ subindices α, binomial α β • (derivs axis (α-β) η x • derivs axis β q x)) U := by
  exact bilinear (ContinuousLinearMap.lsmul ℝ ℝ).flip hU hq hη hα

end Curvature.CoordinateProducts
