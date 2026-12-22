import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Basic
import Curvature.Initial.ForcedStrip.Forcing.Weak

/-!
# Outer reciprocal lapse factors

For `st:initial-angular:second-A`, the negative order of each
operator term stays unchanged when the reciprocal lapse acts.
Only smooth pullbacks and the given compact-test action are used.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH)
open FirstNormal.Bulk (Estimate)
open Forcing (MixedEstimate scalar_measurable mixed_combine)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Half
open LapseMultipliers (reciprocal)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {p A B : ℝ≥0∞} {u v : Ambient → ℝ}

variable (hsmall : CL*ε ≤ 1/2) {s : ℝ} {j : ℕ}

include H hsmall

theorem lapse_leaf (hj : j ∈ Icc 1 3) (hu : ContDiffOn ℝ ∞ u (F.S w))
    (hs : s ∈ times 2) (ht : leafH F w s (-1/2) u < ⊤) :
    leafH F w s (-1/2) (fun x => reciprocal F g w j x * u x) ≤
      ENNReal.ofReal (LapseMultipliers.constant CL) * leafH F w s (-1/2) u := by
  obtain ⟨P⟩ := LapseMultipliers.action H w hsmall hs hj (by norm_num : |(-1:ℝ)/2| ≤ 1/2)
  obtain ⟨z,hz⟩ := Norms.finite_iff.mp ht.ne
  have hh := Complex.ofRealCLM.contDiff.comp (hu.comp_contDiff
    (F.chart w hs).1 (fun _ => F.mem w ⟨hs,trivial⟩))
  have he := (P.smooth hh hz).size_eq
  refine le_trans (le_of_eq ?_) ((P.estimate z).trans_eq
    (congrArg (ENNReal.ofReal (LapseMultipliers.constant CL) * ·) hz.size_eq.symm))
  exact Eq.trans (congrArg (Norms.size (-1/2)) (funext fun _ => Complex.ofReal_mul ..)) he

theorem lapse (hj : j ∈ Icc 1 3) (hu : Half F w u A) (hs : ContDiffOn ℝ ∞ u (F.S w)) :
    Half F w (fun x => reciprocal F g w j x * u x)
      (ENNReal.ofReal (LapseMultipliers.constant CL) * A) := by
  have hc : ContinuousOn (fun x => reciprocal F g w j x * u x) (F.S w) :=
    (LapseMultipliers.regular H w j).smooth.continuousOn.mul hu.continuous
  refine ⟨hc,?_⟩
  have hL : 0 < LapseMultipliers.constant CL := by
    have := zero_lt_one.trans_le H.ambient.constant
    unfold LapseMultipliers.constant
    positivity
  by_cases ht : A = ⊤
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hL).ne']
    exact le_top
  have hf := hu.bound.trans_lt (lt_top_iff_ne_top.mpr ht)
  refine (Forcing.time_ae_le (scalar_measurable hc _) hf ?_).trans (mul_le_mul_right hu.bound _)
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    Forcing.finite_time_ae hf] with s hst hft
  exact lapse_leaf H hsmall hj hs hst hft

theorem inverse (hu : Half F w u A) (hs : ContDiffOn ℝ ∞ u (F.S w)) :
    Half F w (fun x => (F.a g w x)⁻¹ * u x)
      (ENNReal.ofReal (LapseMultipliers.constant CL) * A) := by
  simpa only [reciprocal,pow_one] using lapse H hsmall (by decide : (1:ℕ) ∈ Icc 1 3) hu hs

end Half
end Curvature.Initial.ForcedStrip.SecondLapse
