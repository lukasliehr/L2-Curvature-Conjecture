import Curvature.Initial.ForcedStrip.Second

/-!
# The second angular lapse along a fixed vertical line

For `st:initial-bounds:selected-phase:angular`, use the continuous
representative of the second lapse on every leaf. Open patches have
positive area, so the scalar Sobolev embedding controls each point.
Integrate in the label variable on the full interval of length four.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedIntegral
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times)
open ForcedStrip
open ForcedStrip.Norms (leafH mixedH leafLp timeLp timeMeasure)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

def constant (CL : ℝ) := max 1 (2 * CL * Second.constant CL)

theorem constant_one (CL : ℝ) : 1 ≤ constant CL := le_max_left _ _

variable {τ : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    (H : Datum τ CL ε g k F) (hs : ε ≤ Second.threshold CL) (d : Direction w) (y : Plane)
local notation "a₂" => F.secondLapse w g d
local notation "X" => F.X w

include H

theorem continuous :
    ContinuousOn (fun s => a₂ (X (s,y))) (times 2) := by
  have hc := (H.inverse.regular_secondLapse H.ambient d).smooth.continuousOn
  exact (ForcedStrip.Measurable.continuous_pull hc).comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,trivial⟩)

theorem integrable_raw :
    IntegrableOn (fun s => a₂ (X (s,y))) (times 2) volume :=
  (continuous H d y).integrableOn_Icc

theorem integrable :
    IntegrableOn (fun s => |a₂ (X (s,y))|) (times 2) volume :=
  (continuous H d y).abs.integrableOn_Icc

theorem pointwise {s : ℝ} (ht : s ∈ times 2) :
    ‖a₂ (X (s,y))‖ₑ ≤ ENNReal.ofReal CL * leafH F w s (3/2) a₂ := by
  by_cases hf : leafH F w s (3/2) a₂ < ⊤
  · have hc : Continuous (F.pullScalar w a₂ s) :=
      (H.inverse.regular_secondLapse H.ambient d).smooth.continuousOn.comp_continuous
        (F.chart w ht).1.continuous (fun _ => F.mem w ⟨ht,trivial⟩)
    have hu := H.calculus.leaf.norms.scalar w s ht (fun x => (a₂ x : ℂ))
      (Complex.continuous_ofReal.comp hc).aestronglyMeasurable hf
    have hm : X (s,y) ∈ F.P w s := ⟨F.mem w ⟨ht,trivial⟩,F.u_X w ⟨ht,trivial⟩⟩
    refine le_trans (b := leafLp F g w s ⊤ a₂) ?_ (le_trans ?_ hu)
    · rw [Norms.leaf_sup H.ambient ht hc]
      exact le_iSup₂_of_le _ hm le_rfl
    exact (eLpNorm_congr_norm_ae (.of_forall fun _ => (Complex.norm_real _).symm)).le
  have hp := zero_lt_one.trans_le H.ambient.constant
  rw [not_lt.mp hf |>.antisymm' le_top,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
  exact le_top

include hs

theorem two :
    eLpNorm (fun s => a₂ (X (s,y))) 2 timeMeasure ≤
      ENNReal.ofReal CL * (ENNReal.ofReal (Second.constant CL) * ENNReal.ofReal ε) := by
  have hb : mixedH F w 2 (3/2) a₂ ≤
      ENNReal.ofReal (Second.constant CL) * ENNReal.ofReal ε :=
    le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (Second.estimate H hs d).1)))
  have hm := ForcedStrip.Measurable.scalar_ae (H.inverse.regular_secondLapse H.ambient d)
    (3/2)
  rw [mixedH,timeLp,if_pos hm] at hb
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hm.aestronglyMeasurable ?_).trans
    (mul_le_mul_right hb _)
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s ht
  rw [enorm_eq_self]
  exact pointwise H d y ht

theorem bound :
    (∫ s in times 2, |a₂ (X (s,y))|) ≤ constant CL * ε := by
  have hu : Integrable (fun s => a₂ (X (s,y))) timeMeasure := integrable_raw H d y
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    hu.aestronglyMeasurable
  have he : timeMeasure univ = (2:ℝ≥0∞) ^ (2:ℝ) := by
    rw [timeMeasure,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.rpow_two]
    norm_num
  rw [he,ENNReal.toReal_one,ENNReal.toReal_ofNat,show (1/1-1/2:ℝ) = 2⁻¹ by norm_num,
    ENNReal.rpow_rpow_inv two_ne_zero] at hh
  have h := ENNReal.toReal_mono (by finiteness)
    (hh.trans (mul_le_mul_left (two H hs d y) (2:ℝ≥0∞)))
  have hp := H.ambient.positive.le
  rw [eLpNorm_one_eq_lintegral_enorm,← integral_norm_eq_lintegral_enorm hu.aestronglyMeasurable,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (zero_le_one.trans H.ambient.constant),
    ENNReal.toReal_ofReal (Second.constant_pos CL).le,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofNat] at h
  exact h.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp))

end Curvature.Initial.SelectedIntegral
