import Curvature.Harmonic.ChartBounds.Ordered
import Curvature.Harmonic.Buffer
import Mathlib.Analysis.Complex.Exponential

/-!
# Size and range of the metric in a harmonic chart

For `st:harmonic-a:interior-first`, the Frobenius estimate is on
the entire target. Only for the domain inclusion do we require the
compactness of the closed length ball.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic

open Atlas Sobolev Extension.Ball.Density
open RicciCoordinates (Mat)
open Sobolev.Ball (region)
open FixedChart (MetricField measure)

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {ε r : ℝ}
    {hg : IsRiemannian I g} (h : IsHarmonicChart hg p r ε χ)

include h

theorem IsHarmonicChart.exp_le :
    Real.exp ε ≤ 1/(1-ε) ∧ √3 * (Real.exp ε - 1) ≤ 2*ε := by
  obtain ⟨he,hε⟩ := h.tolerance
  have hh : Real.exp ε ≤ 1/(1-ε) :=
    Real.exp_bound_div_one_sub_of_interval he.le (by linarith)
  have ht : √3 ≤ 9/5 := Real.sqrt_le_iff.mpr (by norm_num)
  refine ⟨hh,(mul_le_mul ht (sub_le_sub hh (le_refl 1))
    (sub_nonneg.mpr (Real.one_le_exp he.le)) (by norm_num)).trans ?_⟩
  have h₀ : 0 < 1-ε := by linarith
  field_simp
  nlinarith

theorem IsHarmonicChart.distance_identity {y : X} (hy : y ∈ χ.target) :
    ‖metricMatrix χ g y - 1‖ ≤ √3 * (Real.exp ε - 1) := by
  let Q := Real.exp ε
  have hQ : 1 ≤ Q := Real.one_le_exp h.tolerance.1.le
  have hp := Real.exp_pos ε
  obtain ⟨e,l,he,_,_,hb⟩ := LimitBackground.symmetric_spectrum ((coordinate_metric hg h.atlas).symm hy)
  have hl := hb Q⁻¹ Q (fun v => by rw [metric_quadratic]; exact h.exp_comparison _ hy v)
  have hlow : 2-Q ≤ Q⁻¹ := by
    rw [← one_div,le_div_iff₀ (show 0 < Q from hp)]
    nlinarith [sq_nonneg (Q-1)]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hQ))
  rw [matrix_basis_sum _ e,mul_pow,Real.sq_sqrt (by norm_num)]
  calc
    _ ≤ ∑ _ : Fin 3, (Q-1)^2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have hv : euclideanOperator (metricMatrix χ g y - 1) (e i) = (l i - 1) • e i := by
        rw [euclideanOperator_apply,Matrix.sub_mulVec,Matrix.one_mulVec,he,sub_smul,one_smul]
        rfl
      rw [hv,norm_smul,e.orthonormal.1 i,mul_one,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hl i).1],by linarith [(hl i).2]⟩
    _ = _ := by simp [Q]

theorem IsHarmonicChart.nine_tenths [T2Space M] (hk : IsCompact (closedBall hg p r)) :
    ball 0 (9*r/10) ⊆ χ.target := by
  have hi := lower_inclusion hg h.atlas (Real.exp_pos ε) h.positive h.source h.centered
    (fun y hy v => (h.comparison _ hy v).2) hk
  refine (ball_subset_ball ?_).trans hi
  have hh : √(Real.exp ε) ≤ 10/9 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,h.exp_le.1.trans ?_⟩
    rw [div_le_iff₀ (by linarith [h.tolerance.2])]
    linarith [h.tolerance.2]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (Real.exp_pos ε))]
  nlinarith [h.positive]

end Curvature.Harmonic
