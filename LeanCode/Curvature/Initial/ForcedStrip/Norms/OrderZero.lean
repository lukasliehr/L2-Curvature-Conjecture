import Curvature.Initial.ForcedStrip.Norms.Fourier
import Curvature.Initial.ForcedStrip.Norms.Metric

/-!
# Comparing area with the horizontal order-zero norm

Item (S4) of `st:initial-angular:setting`. All Lebesgue norms in
the comparison may be infinite. The essential supremum on a leaf
equals the pointwise one for continuous pullbacks.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Norms
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane slope)
open Continuity (times)
variable {CL ε s : ℝ} {g k : Field} {F : Phase} {w : Sphere}
set_option maxHeartbeats 450000

theorem measure_positive (h : S1 CL ε g k) (F : Phase) (w : Sphere) (hs : s ∈ times 2) :
    Measure.IsOpenPosMeasure (F.chartArea g w s) := by
  obtain ⟨hc,hp⟩ := density_smooth h F w hs
  have ha : (volume : Measure Plane) ≪ F.chartArea g w s :=
    withDensity_absolutelyContinuous' hc.continuous.measurable.ennreal_ofReal.aemeasurable
      (.of_forall fun y => (ENNReal.ofReal_pos.mpr (hp y)).ne')
  exact ha.isOpenPosMeasure

theorem leaf_sup (h : S1 CL ε g k) (hs : s ∈ times 2)
    {f : Ambient → ℝ} (hf : Continuous (F.pullScalar w f s)) :
    leafLp F g w s ⊤ f = ⨆ x ∈ F.P w s, ‖f x‖ₑ := by
  haveI := measure_positive h F w hs
  rw [leafLp,eLpNorm_exponent_top,eLpNormEssSup]
  have he : (⨆ y, ‖F.pullScalar w f s y‖ₑ) =
      essSup (fun y => ‖F.pullScalar w f s y‖ₑ) (F.chartArea g w s) :=
    iSup_eq_essSup fun x a hx => (isOpen_lt continuous_const hf.enorm).measure_ne_zero _
      ⟨x,hx⟩
  rw [← he,F.level w hs,EntireGraph.P]
  rw [iSup_range]
  rfl

theorem leaf_map (hs : s ∈ times 2) {f : Ambient → ℝ} (hf : AEStronglyMeasurable f (F.area g w s))
    (q : ℝ≥0∞) : leafLp F g w s q f = eLpNorm f q (F.area g w s) :=
  (eLpNorm_map_measure hf (F.chart w hs).1.continuous.measurable.aemeasurable).symm

theorem zero_eq {f : Ambient → ℝ} (hf : Continuous (F.pullScalar w f s)) :
    leafH F w s 0 f = eLpNorm (F.pullScalar w f s) 2 volume := by
  have hu : Continuous (fun y => (F.pullScalar w f s y : ℂ)) := Complex.continuous_ofReal.comp hf
  rw [leafH,size_zero hu.aestronglyMeasurable]
  exact eLpNorm_congr_norm_ae (.of_forall fun _ => Complex.norm_real _)

theorem scale_sq (μ : Measure Plane) (a : ℝ≥0∞) (f : Plane → ℝ) :
    eLpNorm f 2 (a • μ)^2 = a * eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num),smul_eq_mul,mul_pow,← ENNReal.rpow_two,
    ← ENNReal.rpow_mul]
  norm_num

theorem scalar_comparison (h : S1 CL ε g k) (hs : s ∈ times 2)
    (hb : ∀ y, ‖slope (F.f w) (s,y)‖ ≤ CL*ε)
    {f : Ambient → ℝ} (hf : Continuous (F.pullScalar w f s)) :
    ENNReal.ofReal ((c CL ε)⁻¹) * leafH F w s 0 f ^ 2 ≤ leafLp F g w s 2 f ^ 2 ∧
    leafLp F g w s 2 f ^ 2 ≤ ENNReal.ofReal (c CL ε) * leafH F w s 0 f ^ 2 := by
  obtain ⟨hl,hu⟩ := area_bounds h hs hb
  rw [zero_eq hf,← scale_sq,← scale_sq]
  exact ⟨pow_le_pow_left₀ zero_le (eLpNorm_mono_measure _ hl) _,
    pow_le_pow_left₀ zero_le (eLpNorm_mono_measure _ hu) _⟩

end Curvature.Initial.ForcedStrip.Norms
