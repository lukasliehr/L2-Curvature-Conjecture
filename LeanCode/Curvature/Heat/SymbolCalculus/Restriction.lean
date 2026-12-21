import Curvature.Heat.SymbolCalculus.Basic

/-!
# Norm of the real restriction

The fixed real subspace and its imaginary multiple are orthogonal
for the real inner product. Thus a complex-linear multiplier
preserving this real form has the same operator norm on it.
-/

open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ComplexOrder
noncomputable section

namespace Curvature.Heat

attribute [local instance] InnerProductSpace.complexToReal


namespace Conjugation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Conjugation H)

theorem map_complex (z : ℂ) (x : H) : C.J (z • x) = conj z • C.J x := by
  apply ext_inner_left ℂ
  intro v
  obtain ⟨y,rfl⟩ := C.involutive.surjective v
  rw [C.inner,inner_smul_right,inner_smul_right,C.inner,map_mul]

theorem re_im (x : H) :
    (C.project x : H) + Complex.I • (C.project (-Complex.I • x) : H) = x := by
  rw [project_apply,project_apply,realPart_apply,realPart_apply,map_complex,
    map_neg,Complex.conj_I,neg_neg,smul_comm Complex.I (1/2:ℝ),
    smul_add Complex.I,smul_smul,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,
    one_smul,neg_one_smul,← smul_add,add_add_add_comm,add_neg_cancel,add_zero,
    ← two_smul ℝ x,smul_smul]
  norm_num

theorem norm_re_im (x y : C.fixed) :
    ‖(x : H) + Complex.I • (y : H)‖ ^ 2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq_real,norm_smul,Complex.norm_I,one_mul]
  have he : ⟪(x : H),Complex.I • (y : H)⟫_ℝ = 0 := by
    change (⟪(x : H),Complex.I • (y : H)⟫_ℂ).re = 0
    rw [inner_smul_right,C.fixed_inner]
    simp
  rw [he,mul_zero,add_zero]
  rfl

end Conjugation

namespace ClosedForm.Conjugation
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {F : ClosedForm H V} (A : Conjugation F)

theorem norm_op_eq (g : Symbol) : ‖A.op g‖ = ‖F.op g‖ := by
  refine le_antisymm (A.norm_op_le_complex g) ((F.op g).opNorm_le_bound (norm_nonneg (A.op g)) ?_)
  intro x
  let u := A.ambient.project x
  let v := A.ambient.project (-Complex.I • x)
  have he : (u : H) + Complex.I • (v : H) = x := A.ambient.re_im x
  have hh : F.op g x = (A.op g u : H) + Complex.I • (A.op g v : H) := by
    rw [op_apply,op_apply,← map_smul,← map_add,he]
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg (A.op g)) (norm_nonneg _))
  rw [hh,mul_pow,← he,A.ambient.norm_re_im,A.ambient.norm_re_im,mul_add]
  have hb (w : A.ambient.fixed) : ‖A.op g w‖^2 ≤ ‖A.op g‖^2 * ‖w‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((A.op g).le_opNorm w) 2
  exact add_le_add (hb u) (hb v)

end ClosedForm.Conjugation
end Curvature.Heat
