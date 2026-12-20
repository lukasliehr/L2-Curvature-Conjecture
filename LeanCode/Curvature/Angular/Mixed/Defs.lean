import Curvature.Angular.Mixed.Polynomial

/-!
# The polynomial mixed form

The defining double integral of Lemma 80.63 (`st:p1-sphere:density`) is
taken over the product of the unnormalised sphere measures.
-/

open MeasureTheory

noncomputable section

namespace Curvature.Angular

def mixedForm (N : ℕ) (X : Sphere → Space) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∫ p : Sphere × Sphere,
    angularCoeff X i p.1 * angularCoeff X j p.2 * mixedDerivative N i j p.1 p.2 ∂pairMeasure

theorem mixedDerivative_continuous (N : ℕ) (i j : Fin 3) :
    Continuous (fun p : Sphere × Sphere => mixedDerivative N i j p.1 p.2) :=
  (((isPairPoly_FSpace N).rot₂ j).rot₁ i).continuous

theorem mixed_integrable (N : ℕ) {X : Sphere → Space} (hX : MemLp X 2 σ) (i j : Fin 3) :
    Integrable (fun p : Sphere × Sphere =>
      angularCoeff X i p.1 * angularCoeff X j p.2 * mixedDerivative N i j p.1 p.2) pairMeasure :=
  integrable_mul_kernel (angularCoeff_memLp hX i) (angularCoeff_memLp hX j)
    (mixedDerivative_continuous N i j)

theorem mixedForm_eq_integral (N : ℕ) {X : Sphere → Space} (hX : MemLp X 2 σ) :
    mixedForm N X = ∫ p : Sphere × Sphere, ∑ i : Fin 3, ∑ j : Fin 3,
      angularCoeff X i p.1 * angularCoeff X j p.2 * mixedDerivative N i j p.1 p.2 ∂pairMeasure := by
  let f (i j : Fin 3) (p : Sphere × Sphere) :=
    angularCoeff X i p.1 * angularCoeff X j p.2 * mixedDerivative N i j p.1 p.2
  have hi (i : Fin 3) : Integrable (fun p => ∑ j, f i j p) pairMeasure :=
    integrable_finsetSum _ fun j _ => mixed_integrable N hX i j
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_congr rfl fun i _ =>
    (integral_finsetSum _ (f := f i) fun j _ => mixed_integrable N hX i j).symm

end Curvature.Angular
