import Curvature.Heat.WeakGradient.Measure
import Curvature.Heat.Plane.Covectors
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Coordinate components of a weak gradient

Lemma 22.11(5) (`st:heat-a:form-domain`). Undo the orthonormalization
of the covector slot. Contraction of a weak test with the column
`ρ⁻¹γⱼᵢ` reads exactly the `i`th component with Lebesgue measure.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace Curvature.Heat.Plane.Comparable

variable {c : ℝ} (P : Comparable c)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def row (z : X → Rows E) (i : Fin 2) (x : X) : E :=
  (P.orthogonal x E).symm (z x) i

theorem row_pair (x : X) (i : Fin 2) (v : E) (z : Rows E) :
    ⟪P.orthogonal x E (fun j => (((P.ρ x)⁻¹ * P.matrix x j i : ℝ) : ℂ) • v),z⟫_ℂ =
      (P.ρ x)⁻¹ • ⟪v,(P.orthogonal x E).symm z i⟫_ℂ := by
  obtain ⟨u,rfl⟩ := (P.orthogonal x E).surjective z
  rw [LinearEquiv.symm_apply_apply,P.orthogonal_pair,formPair]
  calc
    _ = ∑ k, (((P.matrix x)⁻¹ * P.matrix x) k i : ℂ) *
        (((P.ρ x)⁻¹ : ℝ) : ℂ) * ⟪v,u k⟫_ℂ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply,Complex.ofReal_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (P.det_pos x).ne')]
      fin_cases i <;> simp [Matrix.one_apply,Complex.real_smul]

variable [FiniteDimensional ℂ E]

theorem row_norm_le (z : X → Rows E) (i : Fin 2) (x : X) :
    ‖P.row z i x‖ ≤ √c * ‖z x‖ := by
  have hh := (P.form_comparison x ((P.orthogonal x E).symm (z x))).1
  rw [LinearEquiv.apply_symm_apply,inv_mul_le_iff₀ P.pos] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt P.pos.le]
  exact (Finset.single_le_sum (f := fun j => ‖(P.orthogonal x E).symm (z x) j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hh

theorem row_memLp {μ : Measure X} {z : X → Rows E} (hz : MemLp z 2 μ) (i : Fin 2) :
    MemLp (P.row z i) 2 μ := by
  refine (hz.norm.const_mul √c).mono' ?_ (.of_forall fun x => P.row_norm_le z i x)
  change AEStronglyMeasurable (fun x => ∑ j, (P.coframe x i j : ℂ) • z x j) μ
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    (Complex.continuous_ofReal.comp (P.coframe_smooth i j).continuous).aestronglyMeasurable.smul
      (hz.eval_piLp j).1

end Curvature.Heat.Plane.Comparable
