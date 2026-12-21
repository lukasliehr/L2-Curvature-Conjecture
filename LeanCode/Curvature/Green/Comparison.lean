import Curvature.Green.Comparison.Norm
import Curvature.Green.Comparison.Length

/-!
# Scalar, cotangent and curve comparisons on measurable chart subsets

Part 3, `st:green:conventions` (5). The two scalar inequalities hold
also for p = ∞, and the length inequalities use the actual manifold
length of an admissible piecewise C¹ curve. In the cotangent norm
one more half-power accounts for the change of fibre metric.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real RealInnerProductSpace
noncomputable section

namespace Curvature.Green

open Atlas
open Harmonic (X metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X} {E : Set M} {Λ : ℝ}


namespace Comparison

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (h : Comparison g χ E Λ) (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hE : NullMeasurableSet E (volumeMeasure hg))

include h hg hχ


variable (q : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)

include hE

theorem covector_lp (p : ℝ≥0∞) :
    let C := ENNReal.ofReal (Λ ^ (1 / 2 + 3 / (2 * p.toReal)))
    eLpNorm (covectorLength g q) p ((volumeMeasure hg).restrict E) ≤
      C * eLpNorm (entries χ q) p (volume.restrict (χ '' E)) ∧
    eLpNorm (entries χ q) p (volume.restrict (χ '' E)) ≤
      C * eLpNorm (covectorLength g q) p ((volumeMeasure hg).restrict E) := by
  let f := covectorLength g q ∘ χ.symm
  let μ := (volume : Measure X).restrict (χ '' E)
  let c := ENNReal.ofReal (√Λ)
  let k := ENNReal.ofReal (Λ ^ (3 / (2 * p.toReal)))
  have hm := (Coarea.completed_image_iff b₀ hg hχ h.source).mp hE
  have H : ∀ᵐ y ∂μ, ‖f y‖ ≤ √Λ * ‖entries χ q y‖ ∧ ‖entries χ q y‖ ≤ √Λ * ‖f y‖ := by
    filter_upwards [ae_restrict_mem₀ hm] with y hy
    obtain ⟨hl,hu⟩ := h.covector hg hχ hy q
    have hn : 0 ≤ f y := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg hn]
    constructor
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt h.positive.le]
      exact hu
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt h.positive.le]
      exact (inv_mul_le_iff₀ h.positive).mp hl
  have h₁ : eLpNorm f p μ ≤ c * eLpNorm (entries χ q) p μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (H.mono fun _ hy => hy.1) p
  have h₂ : eLpNorm (entries χ q) p μ ≤ c * eLpNorm f p μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (H.mono fun _ hy => hy.2) p
  obtain ⟨hu,hl⟩ := h.scalar hg hχ hE (covectorLength g q) p
  dsimp only
  rw [Real.rpow_add h.positive,← Real.sqrt_eq_rpow,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  constructor
  · rw [mul_comm c k,mul_assoc]
    exact hu.trans (mul_le_mul_right h₁ k)
  · rw [mul_assoc]
    exact h₂.trans (mul_le_mul_right hl c)

theorem covector_l2 :
    let C := ENNReal.ofReal (Λ ^ (5 / 4 : ℝ))
    eLpNorm (covectorLength g q) 2 ((volumeMeasure hg).restrict E) ≤
      C * eLpNorm (entries χ q) 2 (volume.restrict (χ '' E)) ∧
    eLpNorm (entries χ q) 2 (volume.restrict (χ '' E)) ≤
      C * eLpNorm (covectorLength g q) 2 ((volumeMeasure hg).restrict E) := by
  have H := h.covector_lp hg hχ hE q 2
  rw [show (1 / 2 + 3 / (2 * (2 : ℝ≥0∞).toReal)) = 5 / 4 by norm_num] at H
  exact H

end Comparison

end Curvature.Green
