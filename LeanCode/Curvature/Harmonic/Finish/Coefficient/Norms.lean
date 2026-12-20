import Curvature.Harmonic.Mixed.Norms
import Curvature.Harmonic.InteriorHessian

/-!
# Ordered square-sum sizes through order two

Use the H² norm of `st:harmonic-b:notation` for `st:fd019-3:coefficient`
and `st:fd019-3:finish-chart`. No a priori finiteness of any summand
is needed. The two mixed derivatives are separate entries.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish
open Extension.Ball.Density
open RicciCoordinates (Mat)

open LimitNotation

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def h2 (U : Set X) (f : X → E) : ℝ≥0∞ :=
  let μ := volume.restrict U
  (eLpNorm f 2 μ ^ 2 + eLpNorm (D₁ f) 2 μ ^ 2 + eLpNorm (D₂ f) 2 μ ^ 2) ^ (1/2:ℝ)

variable (U : Set X) (f : X → E)

theorem h2_sq : h2 U f ^ 2 = eLpNorm f 2 (volume.restrict U) ^ 2 +
    eLpNorm (D₁ f) 2 (volume.restrict U) ^ 2 + eLpNorm (D₂ f) 2 (volume.restrict U) ^ 2 := by
  rw [← ENNReal.rpow_two, h2, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    ENNReal.rpow_one]

private theorem le_of_sq {x y : ℝ≥0∞} (h : x^2 ≤ y^2) : x ≤ y := by
  rwa [← ENNReal.rpow_two, ← ENNReal.rpow_two, ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<2)] at h

theorem value_le_h2 : eLpNorm f 2 (volume.restrict U) ≤ h2 U f := by
  apply le_of_sq
  rw [h2_sq]
  exact le_add_right (le_add_right le_rfl)

theorem first_le_h2 : eLpNorm (D₁ f) 2 (volume.restrict U) ≤ h2 U f := by
  apply le_of_sq
  rw [h2_sq]
  exact le_add_right (le_add_left le_rfl)

theorem second_le_h2 : eLpNorm (D₂ f) 2 (volume.restrict U) ≤ h2 U f := by
  apply le_of_sq
  rw [h2_sq]
  exact le_add_left le_rfl

theorem h2_le_sum : h2 U f ≤ eLpNorm f 2 (volume.restrict U) +
    eLpNorm (D₁ f) 2 (volume.restrict U) + eLpNorm (D₂ f) 2 (volume.restrict U) := by
  have he (x y : ℝ≥0∞) : x^2 + y^2 ≤ (x+y)^2 := by
    rw [add_sq]
    exact add_le_add (le_add_right le_rfl) le_rfl
  apply le_of_sq
  rw [h2_sq]
  exact (add_le_add (he _ _) le_rfl).trans (he _ _)

theorem classical_first (x : X) : ‖classicalArray 1 f x‖ = ‖D₁ f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [classicalArray_sq, Sobolev.gradient_norm_sq,
    ← (Fin.consEquiv (fun _ : Fin 1 => Fin 3)).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem classical_second {x : X} (hf : ContDiffAt ℝ ∞ f x) :
    ‖classicalArray 2 f x‖ = ‖D₂ f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [classicalArray_sq, Sobolev.gradient_norm_sq,
    ← (Fin.consEquiv (fun _ : Fin 2 => Fin 3)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Sobolev.gradient_norm_sq, ← (Fin.consEquiv (fun _ : Fin 1 => Fin 3)).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun v => ‖v‖ ^ 2) (H_apply hf (Sobolev.axis i) (Sobolev.axis j))

variable {U f}

theorem h2_eq_hSize (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) : h2 U f = hSize U 2 f := by
  have h₀ : eLpNorm (classicalArray 0 f) 2 (volume.restrict U) =
      eLpNorm f 2 (volume.restrict U) := eLpNorm_congr_norm_ae (.of_forall (classicalArray_zero f))
  have h₁ : eLpNorm (classicalArray 1 f) 2 (volume.restrict U) =
      eLpNorm (D₁ f) 2 (volume.restrict U) := eLpNorm_congr_norm_ae (.of_forall (classical_first f))
  have h₂ : eLpNorm (classicalArray 2 f) 2 (volume.restrict U) =
      eLpNorm (D₂ f) 2 (volume.restrict U) := eLpNorm_congr_norm_ae
    ((ae_restrict_mem ho.measurableSet).mono fun _ hx =>
      classical_second f (hf.contDiffAt (ho.mem_nhds hx)))
  simp only [hSize,h2,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h₀,h₁,h₂]

end Generic

def beta (g : X → Mat 3) : ℝ≥0∞ :=
  h2 (ball 0 4) (g - 1) + eLpNorm (g - 1) ⊤ (volume.restrict (ball 0 4))

end Curvature.Harmonic.Finish
