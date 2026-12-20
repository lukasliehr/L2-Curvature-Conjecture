import Curvature.Angular.Mixed.Defs
import Curvature.Angular.Positive.Kernel
import Curvature.Angular.Rotations.MixedDerivative

/-!
# Splitting the mixed form

The pointwise calculation in Lemma 80.64 (`st:p1-sphere:positive`)
applies to arbitrary scalar coefficients. Tangency is used almost
everywhere to reconstruct the two field values in the double integral.
-/

open Filter MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

theorem mixedDerivative_sum (N : ℕ) (z w : Space) (a b : Fin 3 → ℝ) :
    ∑ i, ∑ j, a i * b j * mixedDerivative N i j z w =
      T N (xSpace z w) / 4 * (⟪w, ∑ i, a i • V i z⟫ * ⟪z, ∑ j, b j • V j w⟫) +
      ⟪∑ i, a i • V i z, ∑ j, b j • V j w⟫ * P N (xSpace z w) / 2 := by
  rw [sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mixedDerivative_eq]
  ring

variable {X : Sphere → Space}

theorem mixedForm_decomposition (N : ℕ) (hX : MemLp X 2 σ) (ht : Tangent (𝕜 := ℝ) X) :
    mixedForm N X = approxForm N X +
      (∫ p : Sphere × Sphere, ⟪X p.1, X p.2⟫ * P N (x p.1 p.2) ∂pairMeasure) / 2 := by
  rw [mixedForm_eq_integral N hX, approxForm, ← integral_div,
    ← integral_add (approx_integrable N hX) ((integral_P_inner_integrable N hX).div_const 2)]
  apply integral_congr_ae
  have he : X =ᵐ[σ] (fun z => ∑ i, angularCoeff X i z • V i z) :=
    angularCoeff_expansion ht
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp he,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp he] with p hz hw
  simp only [Function.comp_apply] at hz hw
  rw [mixedDerivative_sum N p.1 p.2 (fun i => angularCoeff X i p.1)
    (fun j => angularCoeff X j p.2), ← hz, ← hw]
  rfl

theorem approxForm_le_mixedForm (N : ℕ) (hX : MemLp X 2 σ) (ht : Tangent (𝕜 := ℝ) X) :
    approxForm N X ≤ mixedForm N X := by
  rw [mixedForm_decomposition N hX ht]
  exact le_add_of_nonneg_right (div_nonneg (integral_P_inner_nonneg N hX) (by norm_num))

end Curvature.Angular
