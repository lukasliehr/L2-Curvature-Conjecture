import Curvature.Optical.Bootstrap.Joint.Coefficients.Rays
import Curvature.Optical.Bootstrap.Scalar.Acceleration.Norms

/-!
# Square-sum bounds on a real screen

Lemma `st:fd109-2:screen-norm`. Read all slots in any orthonormal
basis. Matrix multiplication contracts the two adjacent slots. The
trace-free projection acts on the full array, without a symmetry
hypothesis on the input.
-/

open Module
open scoped Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.ScreenNorm

open Sharp.Frame (ListSpace)
open Bootstrap.Joint.Mass (inner_one inner_two)

abbrev One := ListSpace 1
abbrev Two := ListSpace 2

def entries {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin 2) ℝ V) {r : ℕ}
    (T : Tensor V 0 r) : ListSpace r :=
  WithLp.toLp 2 fun w => Tensor.components b 0 r T (Fin.elim0,w)

theorem entries_norm {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin 2) ℝ V)
    (L : V ≃ₗ[ℝ] Dual ℝ V) (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    {r : ℕ} (T : Tensor V 0 r) : ‖entries b T‖ = Tensor.metricNorm L T := by
  rw [Tensor.metricNorm_ortho hb]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_unique]
  exact Finset.sum_congr rfl fun k _ => congrArg (fun i => (Tensor.components b 0 r T (i,k))^2)
    (Subsingleton.elim _ _)

def product (A D : Two) : Two :=
  Bootstrap.Resolvent.gradientWords 1 (Bootstrap.Scalar.multiply A D)

theorem product_apply (A D : Two) (i j : Fin 2) :
    product A D ![i,j] = ∑ k, A ![i,k] * D ![k,j] := by
  have he : ![i,j] = Fin.cons i ![j] := by funext l; fin_cases l <;> rfl
  rw [product,he,Bootstrap.Resolvent.gradientWords_apply]
  rfl

theorem product_bound (A D : Two) : ‖product A D‖ ≤ ‖A‖ * ‖D‖ := by
  rw [product,LinearIsometryEquiv.norm_map]
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right Bootstrap.Scalar.multiply_le (norm_nonneg A)) (norm_nonneg D)
  rw [one_mul] at he
  exact (Bootstrap.Scalar.multiply.le_opNorm₂ A D).trans he

theorem covector (A : Two) (u : One) : ‖Bootstrap.Defect.contract A u‖ ≤ ‖A‖ * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,inner_one,inner_two,inner_one,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Bootstrap.Defect.contract_apply,Matrix.cons_val_zero,← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem bounds (A D : Two) (u : One) :
    |∑ i : Fin 2, ∑ j : Fin 2, A ![i,j] * D ![i,j]| ≤ ‖A‖ * ‖D‖ ∧
    ‖product A D‖ ≤ ‖A‖ * ‖D‖ ∧ ‖Bootstrap.Defect.contract A u‖ ≤ ‖A‖ * ‖u‖ ∧
    |∑ i : Fin 2, A ![i,i]| ≤ √2 * ‖A‖ ∧ ‖Massive.stfProject ℝ A‖ ≤ ‖A‖ := by
  rw [← inner_two]
  exact ⟨abs_real_inner_le_norm _ _,product_bound A D,covector A u,
    Bootstrap.Joint.Coefficients.trace_bound A,Bootstrap.Resolvent.Columns.norm_stf A⟩

end Curvature.Optical.ScreenNorm
