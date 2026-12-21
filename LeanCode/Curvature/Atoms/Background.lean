import Curvature.Atoms.Background.Analysis
import Curvature.Atoms.Background.Interval
import Curvature.Calculus.MetricSpectrum
import Curvature.Measure.Coarea.Polar
import Curvature.Einstein.IntegralNorms

/-!
# Background for the orientation change and radial atoms

Remark 109.1 (`st:homrestart:oriented-atoms:background`).

* (O2) uses `Fourier.tonelli`, `Wave.product_integrals`,
  `Wave.finite_measure_decomposition`, `Wave.increasing_integral`,
  `Fourier.simple_limits` and `Fourier.bochner_rules`.
  `Wave.dominated_integral_seq` and `DominatedLimits.norm_limit`
  give the dominated convergence assertions.
* (O3) uses `Coarea.Polar.round_volume`, `Coarea.Polar.round_mass`
  and the slice estimate below. (O4) uses `Atoms.substitution`
  and `Atoms.preimage_null`.
* (O5) uses `Parabolic.lp_complete`, `Einstein.norm_formulas`,
  `Fourier.convergence_representatives` and the product and completion
  lemmas in `Atoms.Background.Analysis`.
* (D2) uses `Fourier.strongly_measurable_of_separable`,
  `Parabolic.measurable_continuous_path`, `DominatedLimits.integral_limit`
  and the measurable limit lemmas. (D9) uses the same completeness
  result on the restricted measure, `continuous_paths`, `integral_small`
  and `holder_of_ae_le_mul` with numerical factor one.
-/

open Filter MeasureTheory Set Matrix TopologicalSpace
open scoped ENNReal Real
noncomputable section

namespace Curvature.Atoms.Background

/-- Only the upper metric bound is assumed. The spatial block is
three-dimensional and the exponent of the density is exactly 3/2. -/
theorem slice_density {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g.PosDef)
    {Λ : ℝ} (h : ∀ v : Angular.Space, v.ofLp ⬝ᵥ g *ᵥ v.ofLp ≤ Λ * ‖v‖ ^ 2) :
    √g.det ≤ Λ ^ (3 / 2 : ℝ) := by
  have he (v : Angular.Space) : 0 * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ g *ᵥ v.ofLp := by
    simpa only [zero_mul,star_trivial] using hg.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  have hv := (MetricSpectrum.quadratic_iff hg.isHermitian.mulVec_eigenvectorBasis 0 Λ).mp
    (fun v => ⟨he v,h v⟩)
  have hl := (hg.eigenvalues_pos 0).trans_le (hv 0).2
  have hd : g.det ≤ Λ ^ 3 := by
    rw [hg.isHermitian.det_eq_prod_eigenvalues]
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => (hv i).1) (fun i _ => (hv i).2)
  have hp : Λ ^ (3 / 2 : ℝ) = Real.sqrt (Λ ^ 3) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hl.le]
    norm_num
  rw [hp]
  exact Real.sqrt_le_sqrt hd

/-- The round measure used for the product of angles with the line. -/
theorem angle_line :
    Angular.σ univ = ENNReal.ofReal (4 * π) ∧
    SigmaFinite (Angular.σ.prod (volume : Measure ℝ)) ∧
    BorelSpace (Angular.Sphere × ℝ) ∧
    CompleteSpace (Lp ℂ 2 (Angular.σ.prod (volume : Measure ℝ))) ∧
    SeparableSpace (Lp ℂ 2 (Angular.σ.prod (volume : Measure ℝ))) ∧
    SeparableSpace (Lp ℝ 2 (Angular.σ.prod (volume : Measure ℝ))) :=
  ⟨Angular.sphere_mass_ennreal,inferInstance,inferInstance,inferInstance,
    (separable_lp _ ℂ (by simp : (2 : ℝ≥0∞) < ∞)).2,
    (separable_lp _ ℝ (by simp : (2 : ℝ≥0∞) < ∞)).2⟩

end Curvature.Atoms.Background
