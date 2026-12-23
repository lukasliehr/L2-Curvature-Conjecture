import Curvature.Optical.Alignment.NormalCap

/-!
# Frame algebra for the coefficients of the component gradients

The finite-dimensional part of Lemma `st:fd115-3:gradients`. The derivative of the common spatial
frame is the form `Σ g(u,E_j)(A_j)_{li}g(w,E_l)` of the connection array. By Bessel's inequality its
restriction to two orthonormal vectors has at most the length of the array. This bounds the screen
derivatives `g(∇_XE_i,Y) - N^iθ(X,Y)` of `ΠE_i` and `θ(X,ΠE_i) + g(∇_XE_i,N)` of `N^i` by
`|A| + |θ|`.
-/

open Module Set
open scoped Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space)
open Optical.AngularGeometry (frameLength frameLength_eq)

/-- The bilinear form `Σ_{j,l} g(u,E_j)(A_j)_{li}g(w,E_l)` of the connection array. -/
def spin (g : Space →L[ℝ] Space →L[ℝ] ℝ) (E : Fin 3 → Space) (A : Fin 3 × Fin 3 × Fin 3 → ℝ)
    (i : Fin 3) (u w : Space) : ℝ :=
  ∑ j : Fin 3, ∑ l : Fin 3, g u (E j) * A (j,l,i) * g w (E l)

section Lengths
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (e : Fin 2 → V)

theorem frameLength_single (F : V [×1]→L[ℝ] ℝ) :
    frameLength e F = √(∑ a, F ![e a] ^ 2) := by
  rw [frameLength_eq,← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
  refine congrArg (fun m => F m ^ 2) (funext fun i => ?_)
  fin_cases i
  rfl

theorem frameLength_pair (F : V [×2]→L[ℝ] ℝ) :
    frameLength e F = √(∑ a, ∑ b, F ![e a,e b] ^ 2) := by
  rw [frameLength_eq,← Fintype.sum_prod_type',← (finTwoArrowEquiv (Fin 2)).symm.sum_comp]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
  refine congrArg (fun m => F m ^ 2) (funext fun i => ?_)
  fin_cases i <;> rfl

end Lengths

section Frame
variable {g : Space →L[ℝ] Space →L[ℝ] ℝ} {E : Fin 3 → Space}
    (ho : ∀ i l, g (E i) (E l) = if i = l then 1 else 0) (hs : ∀ u v, g u v = g v u)
    (hp : ∀ u, 0 ≤ g u u) {e : Fin 2 → Space}
    (he : ∀ a b, g (e a) (e b) = if a = b then 1 else 0)
    (A : Fin 3 × Fin 3 × Fin 3 → ℝ) (i : Fin 3)

/-- The endomorphism with matrix `(A_j)_{li}`. -/
private def turnMap (g : Space →L[ℝ] Space →L[ℝ] ℝ) (E : Fin 3 → Space)
    (A : Fin 3 × Fin 3 × Fin 3 → ℝ) (i : Fin 3) : Space →L[ℝ] Space :=
  ∑ j : Fin 3, ∑ l : Fin 3, A (j,l,i) • (g.flip (E j)).smulRight (E l)

include hs in
private theorem turn_pair (u w : Space) : g (turnMap g E A i u) w = spin g E A i u w := by
  simp only [turnMap,spin,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply,map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hs (E l) w]
  ring

include hs in
private theorem exists_turn : ∃ T : Space →L[ℝ] Space, ∀ u w, g (T u) w = spin g E A i u w :=
  ⟨turnMap g E A i,turn_pair hs A i⟩

include ho in
theorem spin_frame (j l : Fin 3) : spin g E A i (E j) (E l) = A (j,l,i) := by
  simp [spin,ho]

include ho hs hp he in
/-- The restriction of the form to the screen is bounded by the array. -/
theorem spin_matrix_le : √(∑ a, ∑ b, spin g E A i (e a) (e b) ^ 2) ≤ √(∑ I, A I ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  obtain ⟨T,hT⟩ := exists_turn hs (E := E) A i
  have h := two_bessel ho hs hp he T
  simp only [hT,spin_frame ho] at h
  refine h.trans ?_
  rw [Fintype.sum_prod_type (f := fun I : Fin 3 × Fin 3 × Fin 3 => A I ^ 2),Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun l _ => Finset.single_le_sum (f := fun r => A (j,l,r) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

include ho hs hp he in
/-- The same bound for the form with a fixed vector of length at most one in the second slot. -/
theorem spin_vector_le {n : Space} (hn : g n n ≤ 1) :
    √(∑ a, spin g E A i (e a) n ^ 2) ≤ √(∑ I, A I ^ 2) := by
  obtain ⟨T,hT⟩ := exists_turn hs (E := E) A i
  obtain ⟨α,hα⟩ : ∃ α : Space →L[ℝ] ℝ, ∀ u, α u = spin g E A i u n :=
    ⟨(g.comp T).flip n,fun u => hT u n⟩
  have h₁ := covector_bessel ho hs hp he α
  simp only [hα] at h₁
  have h₃ (j : Fin 3) : spin g E A i (E j) n = ∑ l, A (j,l,i) * g n (E l) := by
    simp [spin,ho]
  simp only [h₃] at h₁
  refine (Real.sqrt_le_sqrt h₁).trans ((row_product A (fun l => g n (E l)) i).trans ?_)
  rw [parseval_frame ho]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hn)

/-- Minkowski's inequality for a two by two matrix. -/
theorem pair_add (x y : Fin 2 → Fin 2 → ℝ) : √(∑ a, ∑ b, (x a b + y a b) ^ 2) ≤
    √(∑ a, ∑ b, x a b ^ 2) + √(∑ a, ∑ b, y a b ^ 2) := by
  have h := row_add (fun I : Fin 2 × Fin 2 => x I.1 I.2) fun I => y I.1 I.2
  simpa only [Fintype.sum_prod_type] using h

variable {Θ : Fin 2 → Fin 2 → ℝ}

include ho hs hp he in
/-- The derivative of `ΠE_i` on the screen. -/
theorem flat_rows_le {x : ℝ} (hx : |x| ≤ 1) :
    √(∑ a, ∑ b, (spin g E A i (e a) (e b) - x * Θ a b) ^ 2) ≤
      √(∑ I, A I ^ 2) + √(∑ a, ∑ b, Θ a b ^ 2) := by
  have h := pair_add (fun a b => spin g E A i (e a) (e b)) fun a b => -(x * Θ a b)
  simp only [← sub_eq_add_neg] at h
  refine h.trans (add_le_add (spin_matrix_le ho hs hp he A i) (Real.sqrt_le_sqrt ?_))
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [neg_sq,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one x).mpr hx)

include ho hs hp he in
/-- The derivative of `N^i` on the screen. -/
theorem normal_rows_le {n : Space} (hn : g n n ≤ 1) {x : Fin 2 → ℝ} (hx : ∑ b, x b ^ 2 ≤ 1) :
    √(∑ a, (∑ b, x b * Θ a b + spin g E A i (e a) n) ^ 2) ≤
      √(∑ I, A I ^ 2) + √(∑ a, ∑ b, Θ a b ^ 2) := by
  refine (row_add (fun a => ∑ b, x b * Θ a b) fun a => spin g E A i (e a) n).trans ?_
  rw [add_comm]
  refine add_le_add (spin_vector_le ho hs hp he A i hn) (Real.sqrt_le_sqrt ?_)
  refine Finset.sum_le_sum fun a _ => (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hx

end Frame
end Curvature.Optical.Alignment
