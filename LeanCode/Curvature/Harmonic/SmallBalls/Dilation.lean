import Curvature.Harmonic.InteriorFirst.Dilation
import Curvature.Harmonic.RadiusProperties
import Curvature.Harmonic.Exterior.Low.Arrays
import Curvature.Extension.Ball.Density.SmoothBounds

/-!
# Rescaling the chart arrays at one fixed physical radius

For `st:nonlinear:all-centers:small-balls`, first use the buffered
bounds at the physical scale. Dilation then acts on the metric entries
by composition alone and on the second form by one extra scalar factor.
The L⁶ and L² estimates for derivatives both acquire a square root.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.SmallBalls

open LimitNotation
open RicciCoordinates (Mat)
open Extension.Ball.Density (D₁ D₂ D₁_germ D₂_germ)
open InteriorFirst (norm_scaled second_dilation)
open FixedChart (measure)

abbrev Field := X → Mat 3
variable {r L : ℝ} {G K G' K' : Field}

theorem first_scaled (hr : 0 < r)
    (he : EqOn G' (fun y : X => G (r • y)) (ball 0 L)) :
    eLpNorm (D₁ G') 6 (measure 0 L) =
      ENNReal.ofReal (√r) * eLpNorm (D₁ G) 6 (measure 0 (r*L)) := by
  have hh : D₁ G' =ᵐ[measure 0 L] (r^1) • (fun y : X => D₁ G (r • y)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [D₁_germ (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)), D₁, fderiv_comp_smul, pow_one]
    rfl
  rw [eLpNorm_congr_ae hh, norm_scaled hr 6 (by norm_num) (by norm_num),
    show ((1:ℕ):ℝ) - 3/(6:ℝ≥0∞).toReal = 1/2 by norm_num, Real.sqrt_eq_rpow]

theorem second_scaled (hr : 0 < r)
    (he : EqOn G' (fun y : X => G (r • y)) (ball 0 L)) :
    eLpNorm (D₂ G') 2 (measure 0 L) =
      ENNReal.ofReal (√r) * eLpNorm (D₂ G) 2 (measure 0 (r*L)) := by
  have hh : D₂ G' =ᵐ[measure 0 L] (r^2) • (fun y : X => D₂ G (r • y)) := by
    rw [← second_dilation]
    exact (ae_restrict_mem measurableSet_ball).mono fun _ hy =>
      D₂_germ (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy))
  rw [eLpNorm_congr_ae hh, norm_scaled hr 2 (by norm_num) (by norm_num),
    show ((2:ℕ):ℝ) - 3/(2:ℝ≥0∞).toReal = 1/2 by norm_num, Real.sqrt_eq_rpow]

theorem tensor_scaled (hr : 0 < r)
    (he : EqOn K' (fun y : X => r • K (r • y)) (ball 0 L)) :
    eLpNorm K' 4 (measure 0 L) =
      ENNReal.ofReal (r ^ (1/4:ℝ)) * eLpNorm K 4 (measure 0 (r*L)) ∧
    eLpNorm (D₁ K') 2 (measure 0 L) =
      ENNReal.ofReal (√r) * eLpNorm (D₁ K) 2 (measure 0 (r*L)) := by
  have hv : K' =ᵐ[measure 0 L] (r^1) • (fun y : X => K (r • y)) := by
    rw [pow_one]
    exact (ae_restrict_mem measurableSet_ball).mono fun _ hy => he hy
  have hd : D₁ K' =ᵐ[measure 0 L] (r^2) • (fun y : X => D₁ K (r • y)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [D₁_germ (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy))]
    change D₁ (r • (fun y : X => K (r • y))) y = _
    rw [D₁, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, sq, mul_smul]
    rfl
  rw [eLpNorm_congr_ae hv, eLpNorm_congr_ae hd,
    norm_scaled hr 4 (by norm_num) (by norm_num), norm_scaled hr 2 (by norm_num) (by norm_num),
    show ((1:ℕ):ℝ) - 3/(4:ℝ≥0∞).toReal = 1/4 by norm_num,
    show ((2:ℕ):ℝ) - 3/(2:ℝ≥0∞).toReal = 1/2 by norm_num, Real.sqrt_eq_rpow]
  exact ⟨rfl, rfl⟩

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {χ : OpenPartialHomeomorph M X}

omit [IsManifold I ∞ M] in
theorem metric_smul (χ : OpenPartialHomeomorph M X) (k : BilinearField I M) (b : ℝ) (x : X) :
    metricMatrix χ (b • k) x = b • metricMatrix χ k x := by ext; rfl

theorem second_form (hr : 0 < r) (hχ : χ ∈ maximalAtlas I ∞ M)
    (k : BilinearField I M) {y : X} (hy : y ∈ (rescaledChart χ hr).target) :
    metricMatrix (rescaledChart χ hr) (r⁻¹ • k) y = r • metricMatrix χ k (r • y) := by
  have he : r⁻¹ • k = r • ((r^2)⁻¹ • k) := by
    rw [smul_smul, show r * (r^2)⁻¹ = r⁻¹ by field_simp]
  rw [he, metric_smul, rescaled_metricMatrix hr hχ k hy]

end Curvature.Harmonic.SmallBalls
