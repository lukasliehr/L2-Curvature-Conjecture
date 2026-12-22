import Curvature.Measure.CoordinateDensity.Differential

/-!
# Coordinate density and differential estimates

Part 14, `st:fm145-1:coordinate-density`. A global chart `Φ : ℝᵈ → P` with
`C⁻¹ δ ≤ Φ* g ≤ C δ` controls the density, the inverse form on covectors, all scalar
`Lᵖ` norms and the lengths of real or complex differentials. The same constants hold
on both sides, in every dimension including zero.
-/

open Filter MeasureTheory Set Module Manifold Matrix
open scoped ENNReal ContDiff Manifold Matrix Real
noncomputable section

namespace Curvature.CoordinateDensity

open Sobolev (classicalGradient)

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {C : ℝ}
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (X d) H}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    {g : BilinearField I P} (hg : IsRiemannian I g) (Φ : Diffeomorph (𝓡 d) I (X d) P ∞)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ (X d))
    (hC : 1 ≤ C) (hb : Comparable (pullback g Φ) C)

include hC hb

/-- The norm of the Euclidean gradient of the pullback, for every exponent. -/
theorem gradient_eLpNorm_le {f : P → 𝕜} (hf : MDifferentiable I 𝓘(ℝ, 𝕜) f) (p : ℝ≥0∞) :
    eLpNorm (classicalGradient (f ∘ Φ)) p volume ≤
      ENNReal.ofReal (C ^ (1 / 2 + (d : ℝ) / (2 * p.toReal))) *
        eLpNorm (differentialLength g f) p (hg.volumeMeasure b) := by
  have hp := zero_lt_one.trans_le hC
  rw [Real.rpow_add hp, ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _), mul_assoc]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => ?_) p).trans
    (mul_le_mul_right (eLpNorm_comp_le hg Φ b hC hb (differentialLength g f) p) _)
  rw [Function.comp_apply, Real.norm_of_nonneg (differentialLength_nonneg g f _)]
  exact (differential_bounds hg Φ hC hb (hf (Φ y))).2

/-- The norm of the geometric differential, for every exponent. -/
theorem differential_eLpNorm_le {f : P → 𝕜} (hf : MDifferentiable I 𝓘(ℝ, 𝕜) f) (p : ℝ≥0∞) :
    eLpNorm (differentialLength g f) p (hg.volumeMeasure b) ≤
      ENNReal.ofReal (C ^ (1 / 2 + (d : ℝ) / (2 * p.toReal))) *
        eLpNorm (classicalGradient (f ∘ Φ)) p volume := by
  have hp := zero_lt_one.trans_le hC
  refine (eLpNorm_le hg Φ b hC hb (differentialLength g f) p).trans ?_
  rw [add_comm, Real.rpow_add hp, ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _), mul_assoc]
  refine mul_le_mul_right (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => ?_) p) _
  rw [Function.comp_apply, Real.norm_of_nonneg (differentialLength_nonneg g f _)]
  have h := (differential_bounds hg Φ hC hb (hf (Φ y))).1
  rwa [Real.rpow_neg hp.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hp _)] at h

/-- All comparisons with one constant. The scalar estimate holds for every extended
exponent and for infinite norms, and it does not use measurability of `f`. -/
theorem coordinate_density :
    (∀ y, C ^ (-(d : ℝ) / 2) ≤ density (pullback g Φ) y ∧
      density (pullback g Φ) y ≤ C ^ ((d : ℝ) / 2)) ∧
    (∀ y ξ : X d, C⁻¹ * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (matrix (pullback g Φ) y)⁻¹ *ᵥ ξ.ofLp ∧
      ξ.ofLp ⬝ᵥ (matrix (pullback g Φ) y)⁻¹ *ᵥ ξ.ofLp ≤ C * ‖ξ‖ ^ 2) ∧
    (∀ (f : P → 𝕜) (p : ℝ≥0∞),
      ENNReal.ofReal (C ^ (-(d : ℝ) / (2 * p.toReal))) * eLpNorm f p (hg.volumeMeasure b) ≤
        eLpNorm (f ∘ Φ) p volume ∧
      eLpNorm (f ∘ Φ) p volume ≤
        ENNReal.ofReal (C ^ ((d : ℝ) / (2 * p.toReal))) * eLpNorm f p (hg.volumeMeasure b)) ∧
    (∀ f : P → 𝕜, ContMDiff I 𝓘(ℝ, 𝕜) 1 f → ∀ y,
      C ^ (-(1 / 2 : ℝ)) * differentialLength g f (Φ y) ≤ ‖classicalGradient (f ∘ Φ) y‖ ∧
      ‖classicalGradient (f ∘ Φ) y‖ ≤ C ^ (1 / 2 : ℝ) * differentialLength g f (Φ y)) := by
  have hs := (pullback_riemannian hg Φ).symm
  have hp := zero_lt_one.trans_le hC
  refine ⟨fun y => (matrix_bounds hs hC hb y).1, fun y => (matrix_bounds hs hC hb y).2,
    fun f p => ⟨?_, eLpNorm_comp_le hg Φ b hC hb f p⟩, fun f hf y =>
      differential_bounds hg Φ hC hb ((hf (Φ y)).mdifferentiableAt one_ne_zero)⟩
  have hc := Real.rpow_pos_of_pos hp ((d : ℝ) / (2 * p.toReal))
  rw [neg_div, Real.rpow_neg hp.le, ENNReal.ofReal_inv_of_pos hc]
  exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mpr
    (eLpNorm_le hg Φ b hC hb f p)

end Curvature.CoordinateDensity
