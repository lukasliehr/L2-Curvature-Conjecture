import Curvature.Geometry.ConnectionScaling
import Curvature.Measure.ChartDensity

/-!
# Rescaling Borel volume

`st:fd008-1:volume`. Each preferred chart supplies the same factor
in the Lebesgue integral of its density. The argument allows arbitrary
dimension and either sign of the determinant. In dimension three it
gives exactly the inverse cube of the length scale.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.SpatialScaling

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {g : BilinearField I M} {r : ℝ} {d : ℕ}

theorem density_scale (b : OrthonormalBasis (Fin d) ℝ E) (g : BilinearField I M)
    (hr : 0 < r) (X : MetricCoordinates I M) (y : E) :
    X.density b ((r ^ 2)⁻¹ • g) y = (r ^ d)⁻¹ * X.density b g y := by
  have he : Chart.gram (X.form ((r ^ 2)⁻¹ • g) y) b.toBasis =
      (r ^ 2)⁻¹ • Chart.gram (X.form g y) b.toBasis := by
    ext i j
    rw [Matrix.smul_apply, Chart.gram_apply, Chart.gram_apply]
    rfl
  unfold MetricCoordinates.density metricDensity
  rw [he, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (r ^ 2)⁻¹ ^ d), Real.sqrt_mul (by positivity), inv_pow, pow_right_comm r 2 d,
    Real.sqrt_inv, Real.sqrt_sq (by positivity)]

variable [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem volume_scale_dim (b : OrthonormalBasis (Fin d) ℝ E)
    (hg : SmoothMetric I g) (hr : 0 < r) :
    (hg.scale (by positivity : 0 < (r ^ 2)⁻¹)).volumeMeasure b =
      ENNReal.ofReal ((r ^ d)⁻¹) • hg.volumeMeasure b := by
  apply measure_ext_of_open_cover (fun a => (hg.preferredChart b a).target_open)
    (hg.preferred_cover b)
  intro a A hA hs
  rw [SmoothMetric.volumeMeasure_chart _ _ (MetricCoordinates.preferred I a) hA hs,
    Measure.smul_apply, smul_eq_mul, hg.volumeMeasure_chart b (MetricCoordinates.preferred I a) hA hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [density_scale b g hr, ENNReal.ofReal_mul (by positivity)]

theorem volume_scale (b : OrthonormalBasis (Fin 3) ℝ E)
    (hg : SmoothMetric I g) (hr : 0 < r) :
    (hg.scale (by positivity : 0 < (r ^ 2)⁻¹)).volumeMeasure b =
      ENNReal.ofReal ((r ^ 3)⁻¹) • hg.volumeMeasure b :=
  volume_scale_dim b hg hr

end Curvature.SpatialScaling
