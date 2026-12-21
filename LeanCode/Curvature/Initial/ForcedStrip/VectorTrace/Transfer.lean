import Curvature.Initial.ForcedStrip.VectorTrace.Basic
import Curvature.Initial.ForcedStrip.Volume

/-!
# Transferring second norms to the product graph and back

Proposition 49.20 (`st:initial-angular:vector-trace-prop`).
Uniform two-sided comparison uses the bulk Jacobian aρ. No
integrability assumption on an output of the elliptic estimate
is required for these extended inequalities.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label)
open Continuity (times box dV)
open Volume (source jac)
open Norms (stripLp)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

abbrev productMeasure : Measure Label := volume.restrict (box 2)

private theorem compare {μ ν : Measure Label} (h : μ ≤ (16 : ℝ≥0∞) • ν) (f : Label → ℝ) :
    eLpNorm f 2 μ ≤ 4 * eLpNorm f 2 ν := by
  refine (eLpNorm_le_of_measure_le_smul h).trans_eq ?_
  have he : (16 : ℝ≥0∞) ^ (1 / (2:ℝ≥0∞)).toReal = 4 := by
    rw [show (16:ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
      ENNReal.ofReal_rpow_of_pos (by norm_num),
      show (1/(2:ℝ≥0∞)).toReal = (1/2:ℝ) by norm_num,← Real.sqrt_eq_rpow,show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num
  rw [he,smul_eq_mul]

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)

include H hsmall

theorem jac_bounds (w : Sphere) (z : Label) (hz : z ∈ box 2) :
    (1:ℝ)/16 ≤ jac F g w z ∧ jac F g w z ≤ 16 := by
  have hc : Norms.c CL ε ≤ 4 := by
    unfold Norms.c EntireGraph.M
    have ha := mul_nonneg (zero_le_one.trans H.ambient.constant) H.ambient.positive.le
    nlinarith
  obtain ⟨hl,hu⟩ := H.density w hz.1 z.2
  have hρ : (1:ℝ)/4 ≤ F.rho g w z.1 z.2 :=
    (one_div_le_one_div_of_le (Norms.c_pos _ _) hc).trans (by rwa [one_div])
  have ha := abs_le.mp (Volume.lapse_bound H w _ (F.mem w hz))
  rw [jac]
  constructor
  · exact le_trans (by norm_num : (1:ℝ)/16 ≤ (1/2)*(1/4))
      (mul_le_mul (by linarith) hρ (by norm_num) (Volume.lapse_pos H w z hz).le)
  · exact (mul_le_mul (show F.a g w (F.X w z) ≤ 2 by linarith)
      (hu.trans hc) (Volume.rho_pos H w z hz).le (by norm_num)).trans (by norm_num)

theorem product_comparison (w : Sphere) :
    productMeasure ≤ (16:ℝ≥0∞) • source F g w ∧
    source F g w ≤ (16:ℝ≥0∞) • productMeasure := by
  have hh : (ENNReal.ofReal ((1:ℝ)/16)) • productMeasure ≤ source F g w := by
    rw [← withDensity_const]
    apply withDensity_mono
    exact (ae_restrict_mem (GraphMeasures.measurable_box 2)).mono
      fun z hz => ENNReal.ofReal_le_ofReal (jac_bounds H hsmall w z hz).1
  constructor
  · refine le_trans ?_ (smul_le_smul_left (16:ℝ≥0∞) hh)
    rw [smul_smul,show (16:ℝ≥0∞) * ENNReal.ofReal ((1:ℝ)/16) = 1 by
      rw [show (16:ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]; norm_num,one_smul]
  · rw [← withDensity_const]
    apply withDensity_mono
    refine (ae_restrict_mem (GraphMeasures.measurable_box 2)).mono fun z hz => ?_
    simpa using ENNReal.ofReal_le_ofReal (jac_bounds H hsmall w z hz).2

theorem product_norms {f : Ambient → ℝ} (hf : ContinuousOn f (F.S w)) :
    eLpNorm (f ∘ F.X w) 2 productMeasure ≤ 4 * stripLp F g w 2 f ∧
    stripLp F g w 2 f ≤ 4 * eLpNorm (f ∘ F.X w) 2 productMeasure := by
  have hm : AEMeasurable (F.X w) (source F g w) :=
    ((F.smooth_X w).continuousOn.aemeasurable (μ := volume)
      (GraphMeasures.measurable_box 2)).mono' (withDensity_absolutelyContinuous _ _)
  have hc : AEStronglyMeasurable f ((source F g w).map (F.X w)) := by
    rw [Volume.volume_map H w]
    exact hf.aestronglyMeasurable (Volume.closed w F).measurableSet
  rw [stripLp,← Volume.volume_map H w,eLpNorm_map_measure hc hm]
  obtain ⟨hl,hu⟩ := product_comparison H hsmall w
  exact ⟨compare hl _,compare hu _⟩

end Curvature.Initial.ForcedStrip.VectorTrace
