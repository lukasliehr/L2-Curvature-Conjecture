import Curvature.Green.Comparison.Basic

/-!
# Metric density, coordinate lengths and dense sequences

Part 18, `st:fm181-1:metric-density`. All matrix inequalities here
are at the one specified point of the chart. The final covector
version evaluates the actual inverse metric on the tangent fibre.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Matrix
noncomputable section

namespace Curvature

open Harmonic (X metricMatrix)
open Atlas (coefficients)

local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold I ∞ N]
    {g : BilinearField I N} {χ : OpenPartialHomeomorph N X} {y : X} {m M : ℝ}

theorem metric_density (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ N)
    (hy : y ∈ χ.target) (hm : 0 < m) (hmM : m ≤ M)
    (h : ∀ w : X, m ^ 2 * ‖w‖ ^ 2 ≤ coefficients χ g y w w ∧
      coefficients χ g y w w ≤ M ^ 2 * ‖w‖ ^ 2) :
    (m ^ 3 ≤ √(metricMatrix χ g y).det ∧ √(metricMatrix χ g y).det ≤ M ^ 3) ∧
    (∀ w : X, m * ‖w‖ ≤ √(coefficients χ g y w w) ∧
      √(coefficients χ g y w w) ≤ M * ‖w‖) ∧
    ∀ a : X, M⁻¹ * ‖a‖ ≤ √(a.ofLp ⬝ᵥ (metricMatrix χ g y)⁻¹ *ᵥ a.ofLp) ∧
      √(a.ofLp ⬝ᵥ (metricMatrix χ g y)⁻¹ *ᵥ a.ofLp) ≤ m⁻¹ * ‖a‖ := by
  have hp := (Harmonic.coordinate_metric hg hχ).pos y hy
  have hM := hm.trans_le hmM
  obtain ⟨_,⟨hl,hu⟩,hi⟩ := positive_matrix_bounds
    (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian) (sq_pos_of_pos hm)
    (pow_le_pow_left₀ hm.le hmM 2) (fun w => by rw [Harmonic.metric_quadratic]; exact h w)
  constructor
  · rw [pow_right_comm] at hl hu
    exact ⟨(Real.sqrt_sq (by positivity : 0 ≤ m ^ 3)).symm.trans_le (Real.sqrt_le_sqrt hl),
      (Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq (by positivity))⟩
  constructor
  · intro w
    have H := h w
    rw [← mul_pow,← mul_pow] at H
    exact ⟨(Real.sqrt_sq (by positivity : 0 ≤ m * ‖w‖)).symm.trans_le (Real.sqrt_le_sqrt H.1),
      (Real.sqrt_le_sqrt H.2).trans_eq (Real.sqrt_sq (by positivity))⟩
  · intro a
    have H := hi a
    rw [← inv_pow,← inv_pow,← mul_pow,← mul_pow] at H
    exact ⟨(Real.sqrt_sq (by positivity : 0 ≤ M⁻¹ * ‖a‖)).symm.trans_le (Real.sqrt_le_sqrt H.1),
      (Real.sqrt_le_sqrt H.2).trans_eq (Real.sqrt_sq (by positivity))⟩

theorem chart_density_bounds (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ N)
    (hy : y ∈ χ.target) (hm : 0 < m) (hmM : m ≤ M)
    (h : ∀ w : X, m ^ 2 * ‖w‖ ^ 2 ≤ coefficients χ g y w w ∧
      coefficients χ g y w w ≤ M ^ 2 * ‖w‖ ^ 2) :
    m ^ 3 ≤ (MetricCoordinates.fromAtlas hχ).density b₀ g y ∧
      (MetricCoordinates.fromAtlas hχ).density b₀ g y ≤ M ^ 3 := by
  rw [Harmonic.density_eq_sqrt_det hg hχ hy]
  exact (metric_density hg hχ hy hm hmM h).1

theorem chart_covector_bounds (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ N)
    (hy : y ∈ χ.target) (hm : 0 < m) (hmM : m ≤ M)
    (h : ∀ w : X, m ^ 2 * ‖w‖ ^ 2 ≤ coefficients χ g y w w ∧
      coefficients χ g y w w ≤ M ^ 2 * ‖w‖ ^ 2)
    (q : ∀ p : N, TangentSpace I p →L[ℝ] ℝ) :
    M⁻¹ * ‖Green.entries χ q y‖ ≤ Green.covectorLength g q (χ.symm y) ∧
      Green.covectorLength g q (χ.symm y) ≤ m⁻¹ * ‖Green.entries χ q y‖ := by
  rw [Green.covectorLength,Green.Comparison.covector_identity hg hχ hy]
  exact (metric_density hg hχ hy hm hmM h).2.2 _

theorem dense_sequence (S : Type*) [TopologicalSpace S] [SecondCountableTopology S] [Nonempty S] :
    ∃ z : ℕ → S, DenseRange z := TopologicalSpace.exists_dense_seq S

end Curvature
