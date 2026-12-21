import Curvature.Analysis.CalderonZygmund.CutoffStep.Fields

/-!
# Exact norms after localization and scalar embedding

The ordered Hessian uses both entries of each mixed pair. Each
pointwise norm equals the corresponding norm on the original
scalar field, with no change of constants.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.CutoffStep
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Frozen (Data trace curl Rows)

open Weighted (Region vol gradient LocalSobolev)
open Sobolev (classicalGradient LocalSquare)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Region} {u : X → E} {χ : X → ℝ} (L : E →L[ℝ] ℂ)

variable (hL : ∀ v, ‖L v‖ = ‖v‖)

include hL in
theorem leading_norm (O : Region) (χ : X → ℝ) (u : X → E) (x : X) :
    ‖leading L O χ u x‖ = ‖χ x • Weighted.hessian O u x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Elliptic.hessian_sq]
  simp only [leading,PiLp.toLp_apply,PiLp.smul_apply,norm_smul,hL]

include hL in
theorem lower_norm (O : Region) (χ : X → ℝ) (u : X → E) (x : X) :
    ‖lower L O χ u x‖ = ‖‖classicalGradient χ x‖ * ‖gradient O u x‖‖ := by
  rw [Real.norm_of_nonneg (by positivity)]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,mul_pow,
    Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [lower,PiLp.toLp_apply,norm_smul,hL,mul_pow,Finset.mul_sum]

theorem supported_norm {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {f : X → V} {g : X → W} (he : ∀ x, ‖f x‖ = ‖g x‖)
    (hz : ∀ x ∉ (O : Set X), g x = 0) (q : ℝ≥0∞) :
    eLpNorm f q volume = eLpNorm g q (vol O) := by
  rw [restricted_norm O.isOpen.measurableSet]
  apply eLpNorm_congr_norm_ae
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ (O : Set X)
  · rw [indicator_of_mem hx,he]
  · rw [indicator_of_notMem hx,he,hz x hx]

theorem off_gradient (ht : tsupport χ ⊆ O) {x : X} (hx : x ∉ (O : Set X)) :
    classicalGradient χ x = 0 := by
  refine PiLp.ext fun i => ?_
  exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ χ z (axis i))
    (fun h => hx (ht (tsupport_fderiv_apply_subset ℝ _ h)))

include hL in
theorem leading_size (u : X → E) (ht : tsupport χ ⊆ O) (q : ℝ≥0∞) :
    eLpNorm (leading L O χ u) q volume =
      eLpNorm (fun x => χ x • Weighted.hessian O u x) q (vol O) :=
  supported_norm (leading_norm L hL O χ u) (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (ht h)),zero_smul]) q

include hL in
theorem lower_size (u : X → E) (ht : tsupport χ ⊆ O) (q : ℝ≥0∞) :
    eLpNorm (lower L O χ u) q volume =
      eLpNorm (fun x => ‖classicalGradient χ x‖ * ‖gradient O u x‖) q (vol O) :=
  supported_norm (lower_norm L hL O χ u) (fun x hx => by
    rw [off_gradient ht hx,norm_zero,zero_mul]) q

end Curvature.Elliptic.CZ.CutoffStep
