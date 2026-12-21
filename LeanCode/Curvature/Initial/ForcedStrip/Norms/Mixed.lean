import Curvature.Initial.ForcedStrip.Norms.OrderZero
import Curvature.Initial.ForcedStrip.Norms.Comparison

/-!
# Scalar and tensor comparisons under the time norm

For (S4) of `st:initial-angular:setting` use the pointwise
metric bounds before taking the time norm. Membership in the
mixed spaces includes measurability for Lebesgue measure.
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

def factor (CL ε : ℝ) := ENNReal.ofReal (c CL ε) ^ (1/2:ℝ≥0∞).toReal

theorem scalar (h : S1 CL ε g k) (hs : s ∈ times 2)
    (hb : ∀ y, ‖slope (F.f w) (s,y)‖ ≤ CL*ε)
    {f : Ambient → ℝ} (hf : Continuous (F.pullScalar w f s)) :
    leafH F w s 0 f ≤ factor CL ε * leafLp F g w s 2 f ∧
    leafLp F g w s 2 f ≤ factor CL ε * leafH F w s 0 f := by
  obtain ⟨hl,hu⟩ := area_bounds h hs hb
  have hc := c_pos CL ε
  have he : (volume : Measure Plane) ≤ ENNReal.ofReal (c CL ε) • F.chartArea g w s := by
    refine le_trans ?_ (smul_le_smul_left (ENNReal.ofReal (c CL ε)) hl)
    rw [smul_smul,← ENNReal.ofReal_mul hc.le,mul_inv_cancel₀ hc.ne',ENNReal.ofReal_one,one_smul]
  rw [zero_eq hf]
  exact ⟨eLpNorm_le_of_measure_le_smul he,eLpNorm_le_of_measure_le_smul hu⟩

theorem time_le {f g : ℝ → ℝ≥0∞} (p B : ℝ≥0∞) (hf : AEMeasurable f timeMeasure)
    (hg : AEMeasurable g timeMeasure) (h : ∀ s ∈ times 2, f s ≤ B*g s) :
    timeLp p f ≤ B*timeLp p g := by
  rw [timeLp,timeLp,if_pos hf,if_pos hg]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hg.aestronglyMeasurable ?_
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s hs
  simpa only [enorm_eq_self] using h s hs

theorem mixed_scalar (h : S1 CL ε g k)
    (hb : ∀ s ∈ times 2, ∀ y, ‖slope (F.f w) (s,y)‖ ≤ CL*ε)
    {f : Ambient → ℝ} (hf : ∀ s ∈ times 2, Continuous (F.pullScalar w f s))
    (hm : AEMeasurable (fun s => leafH F w s 0 f) timeMeasure)
    (hn : AEMeasurable (fun s => leafLp F g w s 2 f) timeMeasure) (p : ℝ≥0∞) :
    mixedH F w p 0 f ≤ factor CL ε * mixedLp F g w p 2 f ∧
    mixedLp F g w p 2 f ≤ factor CL ε * mixedH F w p 0 f :=
  ⟨time_le p _ hm hn (fun t ht => (scalar h ht (hb t ht) (hf t ht)).1),
    time_le p _ hn hm (fun t ht => (scalar h ht (hb t ht) (hf t ht)).2)⟩

end Curvature.Initial.ForcedStrip.Norms
