import Curvature.Weighted.Elliptic.Critical.Weak.Local
import Curvature.Weighted.Elliptic.Critical.Compact.Geometry

/-!
# Sharp chart comparisons for the compact recovery estimate

For Step 2 of `sc:weighted-elliptic:scalar-critical`, the three
factors are respectively the volume comparison in L², the
cotangent comparison in L² and the volume comparison in L⁶.
The estimates apply on entire chart targets, including the ends.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic

open Hilbert.ManifoldEnergy (covector)
open Harmonic (metricMatrix volumeMeasure)
open Sobolev (classicalGradient axis)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {R Λ : ℝ} {C : ℝ≥0∞}


namespace AtlasData

variable [MeasurableSpace M] [BorelSpace M]
    (A : AtlasData hg) {V f : M → ℝ} {b : A.Energy}

theorem chart_source_bound (f : M → ℝ) (i : A.Index) :
    eLpNorm (f ∘ (A.chart i).symm) 2 (volume.restrict (A.chart i).target) ≤
      ENNReal.ofReal (A.Λ ^ (3/4:ℝ)) * eLpNorm (fun p => A.w p * f p) 2 A.μ := by
  let c := A.chart i
  have he := ((A.comparison i).scalar hg (A.atlas i)
    c.open_source.measurableSet.nullMeasurableSet f 2).2
  rw [(A.chart i).image_source_eq_target,
    show (3:ℝ) / (2 * (2:ℝ≥0∞).toReal) = 3/4 by norm_num] at he
  refine he.trans (mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (eLpNorm_mono fun p => ?_)) _)
  rw [norm_mul,Real.norm_of_nonneg (A.w_pos p).le]
  exact le_mul_of_one_le_left (norm_nonneg _) (A.w_one p)

theorem chart_value_bound (b : A.Energy) (i : A.Index) :
    eLpNorm (b.value ∘ (A.chart i).symm) 6 (volume.restrict (A.chart i).target) ≤
      ENNReal.ofReal (A.Λ ^ (1/4:ℝ)) * ‖b.value‖ₑ := by
  let c := A.chart i
  have he := ((A.comparison i).scalar hg (A.atlas i)
    c.open_source.measurableSet.nullMeasurableSet b.value 6).2
  rw [(A.chart i).image_source_eq_target,
    show (3:ℝ) / (2 * (6:ℝ≥0∞).toReal) = 1/4 by norm_num] at he
  rw [Lp.enorm_def]
  exact he.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

theorem chart_gradient_bound (b : A.Energy) (i : A.Index) :
    eLpNorm (gradient (target (A.chart i)) (b.value ∘ (A.chart i).symm)) 2
      (volume.restrict (A.chart i).target) ≤ ENNReal.ofReal (A.Λ ^ (5/4:ℝ)) * ‖b‖ₑ := by
  let c := A.chart i
  have he := ((A.comparison i).covector_l2 hg (A.atlas i)
    c.open_source.measurableSet.nullMeasurableSet (covector b)).2
  rw [(A.chart i).image_source_eq_target] at he
  rw [eLpNorm_congr_ae (A.energy_gradient b (A.atlas i)),← ofReal_norm,
    Green.Energy.norm_eq,ENNReal.ofReal_toReal (Green.Energy.differential_mem b).2.ne]
  exact he.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

theorem chart_value_two (b : A.Energy) (i : A.Index) {K : Set X}
    (hK : K ⊆ (A.chart i).target) :
    eLpNorm (b.value ∘ (A.chart i).symm) 2 (volume.restrict K) ≤
      volume K ^ (1/3:ℝ) * (ENNReal.ofReal (A.Λ ^ (1/4:ℝ)) * ‖b.value‖ₑ) := by
  have hm := Measure.restrict_mono_set (volume : Measure X) hK
  have hf := chart_measurable hg (A.atlas i) (Lp.memLp b.value).1
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2:ℝ≥0∞) ≤ 6)
    (hf.mono_measure hm)
  rw [Measure.restrict_apply_univ,show 1/(2:ℝ≥0∞).toReal-1/(6:ℝ≥0∞).toReal = 1/3 by norm_num,
    mul_comm] at he
  exact he.trans (mul_le_mul_right ((eLpNorm_mono_measure _ hm).trans (A.chart_value_bound b i)) _)

end AtlasData
end Curvature.Weighted.Elliptic
