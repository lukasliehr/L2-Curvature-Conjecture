import Curvature.Geometry.SpatialScaling
import Curvature.Harmonic.LimitNotation
import Curvature.Harmonic.Component

/-!
# Rescaling the intrinsic sizes in the harmonic radius theorem

For `sc:harmonic:radius-properties`, use the same scaled metric in
the length infimum, the two lower tensor slots and the Borel measure.
The Ricci norm identity allows infinite integrals.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Harmonic
open LimitNotation

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {s : ℝ} (hs : 0 < s)

theorem closedBall_scale (p : M) (ρ : ℝ) :
    closedBall (rescaled_metric hg hs) p ρ = closedBall hg p (s*ρ) := by
  ext q
  simp only [closedBall,mem_setOf_eq,SpatialScaling.edist_scale hg hs,
    ENNReal.ofReal_mul hs.le,mul_nonneg_iff_of_pos_left hs]
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top,
    ← mul_assoc,← ENNReal.ofReal_mul hs.le,mul_inv_cancel₀ hs.ne',ENNReal.ofReal_one,one_mul]

theorem ricci_scale (p : M) : ricci (rescaled_metric hg hs) p = ricci hg p := by
  have he : (rescaled_metric hg hs).ricciJet 0 = hg.ricciJet 0 :=
    (hg.connection_scaling (by positivity : 0 < (s ^ 2)⁻¹)).2.2.2.2
  rw [ricci,ricci,he]

theorem ricci_norm_scale (p : M) :
    (rescaled_metric hg hs).tensorNorm (ricci (rescaled_metric hg hs) p) =
      s^2 * hg.tensorNorm (ricci hg p) := by
  rw [ricci_scale hg hs]
  simpa only [one_smul,one_mul] using rescaled_tensorNorm hg hs (ricci hg p) zero_le_one

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem volumeMeasure_scale :
    volumeMeasure (rescaled_metric hg hs) = ENNReal.ofReal ((s^3)⁻¹) • volumeMeasure hg :=
  SpatialScaling.volume_scale _ hg.toSmoothMetric hs

theorem ricciSize_scale (V : Set M) :
    ricciSize (rescaled_metric hg hs) V = ENNReal.ofReal (√s) * ricciSize hg V := by
  rw [← tensorSize_ricci,← tensorSize_ricci hg,
    tensorSize_finite_exponent (rescaled_metric hg hs) (ricci (rescaled_metric hg hs)) (p := 2) (by norm_num) (by simp),
    tensorSize_finite_exponent hg (ricci hg) (p := 2) (by norm_num) (by simp),volumeMeasure_scale hg hs]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ricci_norm_scale hg hs,
    ENNReal.ofReal_mul (sq_nonneg _), mul_pow, ← ENNReal.ofReal_pow (sq_nonneg _),
    ← pow_mul]
  simpa only [Nat.cast_zero,zero_add,Real.sqrt_eq_rpow] using
    SpatialScaling.square_integral_order (volumeMeasure hg) V
      (fun x => ENNReal.ofReal (hg.tensorNorm (ricci hg x))^2) hs 0

theorem ball_volume_scale (p : M) (ρ : ℝ) :
    volumeMeasure (rescaled_metric hg hs) ((rescaled_metric hg hs).spatialBall p ρ) =
      ENNReal.ofReal ((s^3)⁻¹) * volumeMeasure hg (hg.spatialBall p (s*ρ)) := by
  rw [SpatialScaling.spatialBall_scale hg hs,volumeMeasure_scale hg hs,Measure.smul_apply,smul_eq_mul]

theorem normalized_volume_scale (p : M) {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal ((ρ^3)⁻¹) *
        volumeMeasure (rescaled_metric hg hs) ((rescaled_metric hg hs).spatialBall p ρ) =
      ENNReal.ofReal (((s*ρ)^3)⁻¹) * volumeMeasure hg (hg.spatialBall p (s*ρ)) := by
  rw [ball_volume_scale hg hs,← mul_assoc, ← ENNReal.ofReal_mul (by positivity),mul_pow,mul_inv_rev]

theorem lower_volume_scale (q : M) {ρ v : ℝ}
    (hv : ENNReal.ofReal (v * (s*ρ)^3) ≤ volumeMeasure hg (hg.spatialBall q (s*ρ))) :
    ENNReal.ofReal (v * ρ^3) ≤
      volumeMeasure (rescaled_metric hg hs) ((rescaled_metric hg hs).spatialBall q ρ) := by
  rw [ball_volume_scale hg hs]
  refine le_trans ?_ (mul_le_mul_right hv _)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (s^3)⁻¹)]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))

theorem ricciSize_mono {U V : Set M} (h : U ⊆ V) : ricciSize hg U ≤ ricciSize hg V :=
  eLpNorm_mono_measure _ (Measure.restrict_mono_set _ h)

end Curvature.Harmonic
