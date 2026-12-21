import Curvature.Einstein.Frozen.Coefficients

/-!
# Reduction matrices on an arbitrary number of components

For `st:einstein-b:setting`, the columns of the state form an orthogonal
sum of identical scalar blocks. A single supported column realizes
every scalar eigenvalue and tests the reverse norm inequality.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Frozen
open Wave (Eucl Operator)
open Symmetric

variable {q : ℕ}

def embed (k : Fin q) (x : Eucl 5) : State q :=
  WithLp.toLp 2 fun i => if (finProdFinEquiv.symm i).2 = k then x (finProdFinEquiv.symm i).1 else 0

theorem column_embed (k l : Fin q) (x : Eucl 5) :
    column (embed k x) l = if l = k then x else 0 := by
  ext i
  rw [column_apply]
  change (if (finProdFinEquiv.symm (index i l)).2 = k then
    x (finProdFinEquiv.symm (index i l)).1 else 0) = _
  simp only [index,Equiv.symm_apply_apply]
  by_cases h : l = k <;> simp [h]

theorem norm_embed (k : Fin q) (x : Eucl 5) : ‖embed k x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq]
  rw [Finset.sum_eq_single k]
  · simp [column_embed]
  · intro j _ hj
    simp [column_embed,hj]
  · simp

theorem tensor_embed (k : Fin q) (M : Mat 5) (x : Eucl 5) :
    tensor q M (embed k x) = embed k (M.toEuclideanLin x) := by
  apply state_ext
  intro i l
  have H := column_tensor M (embed k x) l
  rw [column_embed] at H
  rw [← column_apply,← column_apply (embed k _) l, H,column_embed]
  split <;> simp

theorem tensor_norm_le (q : ℕ) (M : Mat 5) : ‖tensor q M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq,mul_pow,norm_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [column_tensor,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec (column x k)) 2

theorem tensor_norm (hq : 0 < q) (M : Mat 5) : ‖tensor q M‖ = ‖M‖ := by
  refine le_antisymm (tensor_norm_le q M) ?_
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have H := (tensor q M).le_opNorm (embed ⟨0,hq⟩ x)
  rw [tensor_embed,norm_embed,norm_embed] at H
  exact H

def timeSpectrum (z : Sym 4) := orderedSpectrum (scalarA₀_symm (symm z))

def leastTime (z : Sym 4) := (timeSpectrum z).value 0
def greatestTime (z : Sym 4) := (timeSpectrum z).value 4

theorem scalar_eigen (z : Sym 4) (i : Fin 5) :
    (scalarA₀ z.val).toEuclideanLin ((timeSpectrum z).basis i) =
      (timeSpectrum z).value i • (timeSpectrum z).basis i := by
  apply WithLp.ofLp_injective 2
  exact (timeSpectrum z).eigen i

theorem time_eigen (hq : 0 < q) (z : Sym 4) (i : Fin 5) :
    ∃ U : State q, ‖U‖ = 1 ∧ A₀ q z.val U = (timeSpectrum z).value i • U := by
  let k : Fin q := ⟨0,hq⟩
  let x := (timeSpectrum z).basis i
  refine ⟨embed k x,(norm_embed _ _).trans ((timeSpectrum z).basis.norm_eq_one i),?_⟩
  rw [A₀,tensor_embed,show x = _ from rfl,scalar_eigen]
  ext j
  simp only [embed,PiLp.smul_apply,WithLp.ofLp_toLp]
  split <;> simp [x]

theorem time_bounds (q : ℕ) (z : Sym 4) (U : State q) :
    leastTime z * ‖U‖^2 ≤ ⟪U,A₀ q z.val U⟫ ∧
      ⟪U,A₀ q z.val U⟫ ≤ greatestTime z * ‖U‖^2 := by
  rw [A₀,inner_tensor,norm_sq,Finset.mul_sum,Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun k _ =>
      (timeSpectrum z).lower 0 (x := column U k) (fun _ hl => (Fin.not_lt_zero _ hl).elim)
  · exact Finset.sum_le_sum fun k _ =>
      (timeSpectrum z).upper 4 (x := column U k) (by intro i hi; exact ((Fin.le_last (n := 4) i).not_gt hi).elim)

theorem extreme_eigenvalues (hq : 0 < q) (z : Sym 4) :
    let eig := {a : ℝ | ∃ U : State q, ‖U‖ = 1 ∧ A₀ q z.val U = a • U}
    IsLeast eig (leastTime z) ∧ IsGreatest eig (greatestTime z) := by
  intro eig
  have he (a) (ha : a ∈ eig) : leastTime z ≤ a ∧ a ≤ greatestTime z := by
    obtain ⟨U,hu,hU⟩ := ha
    have H := time_bounds q z U
    rwa [hU,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one,mul_one,
      mul_one] at H
  exact ⟨⟨time_eigen hq z 0,fun _ ha => (he _ ha).1⟩,
    ⟨time_eigen hq z 4,fun _ ha => (he _ ha).2⟩⟩

theorem leastTime_pos {z : Sym 4} (hz : z ∈ admissible) : 0 < leastTime z := by
  let x := (timeSpectrum z).basis 0
  have H := (scalarA₀_posDef hz).dotProduct_mulVec_pos
    (show x.ofLp ≠ 0 from fun h => (timeSpectrum z).basis.toBasis.ne_zero 0
      (WithLp.ofLp_injective 2 h))
  rw [star_trivial, (timeSpectrum z).eigen 0,dotProduct_smul,← inner_eq_dot,
    real_inner_self_eq_norm_sq,(timeSpectrum z).basis.norm_eq_one,one_pow,smul_eq_mul,mul_one] at H
  exact H

end Curvature.Einstein.Frozen
