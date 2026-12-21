import Curvature.Green.LogLapse.Chart.Domain
import Curvature.Analysis.RadialCutoff

/-!
# Numerical constants and volume of the larger chart domain

For `st:global-maximal:lapse-W2`, the constants depend on the single
physical radius. The volume bound follows from the chart measure
comparison on the actual open domain.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X IsHarmonicChart volumeMeasure)
open Harmonic.LimitNotation (ε₁)
open RadialCutoff (c₀)

def volumeCost (ρ : ℝ) : ℝ := chartScale ^ (3/2:ℝ) * (volume (ball (0:X) (2*ρ))).toReal
def sobolevCost : ℝ := chartScale ^ (3/2:ℝ) * Sobolev.S₃
def firstCost (d : ℝ) : ℝ := Real.sqrt 2 * (c₀ * d⁻¹)
def secondCost (d : ℝ) : ℝ := 18 * (c₀ * d⁻¹ ^ 2)
def chartCost (ρ : ℝ) : ℝ :=
  max 1 (max (volumeCost ρ) (max sobolevCost (max (firstCost (ρ/2)) (secondCost (ρ/2)))))

theorem one_le_chartCost (ρ : ℝ) : 1 ≤ chartCost ρ := le_max_left _ _

theorem volumeCost_le (ρ : ℝ) : volumeCost ρ ≤ chartCost ρ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem sobolevCost_le (ρ : ℝ) : sobolevCost ≤ chartCost ρ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem cutoffCost_le {ρ d : ℝ} (hρ : 0 < ρ) (hd : ρ/2 ≤ d) :
    firstCost d ≤ chartCost ρ ∧ secondCost d ≤ chartCost ρ := by
  have hh : max (firstCost (ρ/2)) (secondCost (ρ/2)) ≤ chartCost ρ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hi := one_div_le_one_div_of_le (half_pos hρ) hd
  rw [one_div,one_div] at hi
  have hp := zero_lt_one.trans_le RadialCutoff.c₀_ge
  have hd' := (half_pos hρ).trans_le hd
  constructor
  · apply le_trans _ ((le_max_left _ _).trans hh)
    unfold firstCost
    gcongr
  · apply le_trans _ ((le_max_right _ _).trans hh)
    unfold secondCost
    gcongr

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {χ : OpenPartialHomeomorph M X} {g : BilinearField I M} {hg : IsRiemannian I g}
    {p : M} {ρ : ℝ}

theorem volume_le (_hρ : 0 < ρ) (hχ : IsHarmonicChart hg p (4*ρ) ε₁ χ)
    (hK : IsCompact (Harmonic.closedBall hg p (4*ρ))) :
    volumeMeasure hg (domain χ (2*ρ)) ≤ ENNReal.ofReal (chartCost ρ) := by
  let U := domain χ (2*ρ)
  have hs := domain_source χ (2*ρ)
  have he := ((chart_comparison hχ).mono hs).measure_bounds hg hχ.atlas
    U.isOpen.measurableSet.nullMeasurableSet
  have hb := he.1 univ
  rw [Measure.restrict_apply_univ,Measure.smul_apply,Measure.restrict_apply_univ,
    smul_eq_mul] at hb
  have hi := domain_image χ (ball_target hχ hK)
  have hv := Coarea.completed_chart_volume (EuclideanSpace.basisFun (Fin 3) ℝ) hg hχ.atlas hs
  rw [hg.spatialVolume_apply,Measure.completion_apply] at hv
  refine ((hv.le.trans hb).trans_eq ?_).trans (ENNReal.ofReal_le_ofReal (volumeCost_le ρ))
  have hp := zero_lt_one.trans_le one_le_chartScale
  rw [hi,volumeCost,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

end Curvature.Green.LogLapse
