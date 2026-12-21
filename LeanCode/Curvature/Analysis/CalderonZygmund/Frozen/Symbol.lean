import Curvature.Analysis.CalderonZygmund.Frozen.Operator
import Curvature.Analysis.CalderonZygmund.Frozen.Fourier

/-!
# Symbol of the frozen Hessian

The two Fourier substitutions use symmetric inverse maps. Their
Jacobians cancel on L² classes. The matrix products then give the
original quadratic form in the denominator.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.Frozen
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

@[simp] theorem symbol_zero (A : Mat 3 ℝ) (i j : Fin 3) : symbol A i j 0 = 0 := by
  simp [symbol]

theorem fourier_combination (P : Mat 3 ℝ) (i j : Fin 3) (f : Fin 3 → Fin 3 → L2) :
    𝓕 (combination P i j f) = combination P i j (fun k l => 𝓕 (f k l)) := by
  let L := Lp.fourierTransformₗᵢ X ℂ
  change L (combination P i j f) = combination P i j (fun k l => L (f k l))
  rw [combination,map_sum,combination]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

namespace Data
variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)

theorem transformed (k l : Fin 3) (f : L2) :
    (𝓕 (pull h.coordinates.symm 2 (T k l (pull h.coordinates 2 f))) : L2) =ᵐ[volume]
      fun ξ => (m k l (h.coordinates ξ) : ℂ) * (𝓕 f : L2) ξ := by
  let U := h.coordinates
  have he := fourier_pull_ae U.symm h.inverse_pair (T k l (pull U 2 f))
  have hi := (quasi U).ae_eq_comp (fourier_T k l (pull U 2 f))
  have hj := (quasi U).ae_eq_comp (fourier_pull_ae U h.change_pair f)
  filter_upwards [he,hi,hj] with ξ h₀ h₁ h₂
  simp only [Function.comp_apply,ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.symm_apply_apply] at h₀ h₁ h₂
  rw [h₀,h₁,h₂]
  have hc : (jac U.symm : ℂ) * (jac U : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,jac_cancel,Complex.ofReal_one]
  change _ = (m k l (U ξ) : ℂ) * _
  linear_combination ((m k l (U ξ) : ℂ) * (𝓕 f : L2) ξ) * hc

theorem fourier (i j : Fin 3) (f : L2) :
    (𝓕 (h.components T i j f) : L2) =ᵐ[volume]
      fun ξ => (symbol A i j ξ : ℂ) * (𝓕 f : L2) ξ := by
  rw [components_apply,fourier_combination]
  refine (combination_ae _ _ _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr fun l =>
    h.transformed k l f] with ξ hξ
  simp only [sandwich,pack,PiLp.toLp_apply,hξ,Fintype.sum_prod_type]
  rw [← h.symbol_sum i j ξ,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.ofReal_mul (_ * _),mul_assoc]

end Data
end Curvature.Elliptic.CZ.Frozen
