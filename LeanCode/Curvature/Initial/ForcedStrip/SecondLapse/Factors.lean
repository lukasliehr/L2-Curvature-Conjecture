import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Mean
import Curvature.Initial.ForcedStrip.First

/-!
# Factors for the second variation of the lapse equation

Lemma 49.25 (`st:initial-angular:second-A`), part 1. The main entries
are the separate estimates in `Factors.Low`, `Factors.Angular` and
`Factors.Mean`. The two sums here use the mixed norms in the stated
orders, with essential suprema in time and the fixed first angular
constant. The real size M is chosen independently of those constants.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse.Factors
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Phase (coordinate)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp magnitude mixedComponents)
open Low (vectorSize)
open Forcing (MixedEstimate)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

section
variable (F : Phase) (g : Field) (w : Sphere) (d : Direction w)
local notation "v" => F.v w g d
local notation "r" => F.r w g d
local notation "W" => F.W w g d

def firstSize :=
  stripSup F w v + stripLp F g w 4 (F.vectorDLength g w W) +
    mixedLp F g w ⊤ 4 (magnitude g (F.T₁ w g d)) + mixedLp F g w 2 2 (F.laplaceP g w v) +
    mixedLp F g w 2 4 (vectorSize g (F.dP g w v)) + mixedLp F g w 2 4 r +
    mixedLp F g w 2 2 (vectorSize g (F.dP g w v)) +
    mixedComponents F w 2 (-1/2) (coordinate (F.dP g w r)) +
    mixedLp F g w ⊤ 4 (F.H₁ w g d)

def secondSize :=
  mixedLp F g w ⊤ 4 (F.secondLapse w g d) +
    mixedLp F g w 2 4 (vectorSize g (F.vectorN g w (F.Z w g d))) +
    mixedLp F g w ⊤ 4 (F.H₂ w g d)

end

def firstCost (CL C₁ : ℝ) :=
  (2 + 14 * CL + CL^2 + 2 * FirstNormal.gradientCost CL) * C₁

def secondCost (CL C₁ : ℝ) := 3 * CL + 2*C₁^2 + 2

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {d : Direction w} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (hfirst : First.Output F g w d ε C₁) (hM : Size F g w d M)

include H

theorem mixed_top {u : Ambient → ℝ} {q A : ℝ≥0∞}
    (hu : ContinuousOn u (F.S w)) (hs : timeSup (fun s => leafLp F g w s q u) ≤ A) :
    mixedLp F g w ⊤ q u ≤ A := by
  rw [mixedLp,timeLp,if_pos (MixedEstimate.measurable H hu q),eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ Continuity.times 2 from
    ae_restrict_mem measurableSet_Icc] with s h
  simpa only [enorm_eq_self] using (show leafLp F g w s q u ≤ A from
    (le_iSup₂_of_le s h le_rfl).trans hs)

include hfirst

theorem normal_sum :
    F.M₁ w g d + mixedLp F g w ⊤ 2 (F.vectorDLength g w (F.W w g d)) ≤ 2 * ENNReal.ofReal C₁ := by
  rw [two_mul]
  exact add_le_add hfirst.normal (mixed_top H (W_four H hfirst).continuous (W_two H hfirst))

include hsmall

theorem first_bounds :
    firstSize F g w d ≤ ENNReal.ofReal (firstCost CL C₁) * ENNReal.ofReal ε := by
  have ht := mixed_top H (VectorTrace.magnitude_continuous H (H.inverse.regular_T₁ H.ambient d))
    (T₁_four H hfirst)
  have hh := mixed_top H (Forcing.First.H₁_regular H d).smooth.continuousOn
    (mean_first_four H hfirst)
  have he := add_le_add (add_le_add (add_le_add hfirst.v_sup hfirst.derivative_four) ht)
    (laplace_v H hsmall hfirst).bound
  have hf := add_le_add (add_le_add he (dv_four H hfirst).bound) (r_four H hfirst).bound
  have hc := zero_lt_one.trans_le H.ambient.constant
  have hg := zero_lt_one.trans_le (FirstNormal.gradientCost_one H.ambient.constant)
  refine (add_le_add (add_le_add (add_le_add hf (dv_two H hsmall hfirst).bound)
    (dr_negative H hfirst)) hh).trans_eq ?_
  unfold firstCost
  simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_add,
    ENNReal.ofReal_ofNat,ENNReal.ofReal_pow]
  ring

include hM in
theorem second_bounds (hC : 0 ≤ C₁) :
    secondSize F g w d ≤ ENNReal.ofReal (secondCost CL C₁) * ENNReal.ofReal M := by
  have hb := mixed_top H (H.inverse.regular_secondLapse H.ambient d).smooth.continuousOn
    (second_four H hM)
  have hh := mixed_top H (H₂_regular H d).smooth.continuousOn
    (mean_second_four H hsmall hfirst hM)
  have hc := zero_lt_one.trans_le H.ambient.constant
  refine (add_le_add (add_le_add hb (Z_normal_four H hM).bound) hh).trans_eq ?_
  unfold secondCost
  simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_add,
    ENNReal.ofReal_ofNat,ENNReal.ofReal_pow]
  ring

omit hsmall hfirst in
include hM in
theorem selected (hε : ε ≤ First.threshold CL) :
    F.M₁ w g d + mixedLp F g w ⊤ 2 (F.vectorDLength g w (F.W w g d)) ≤
      2 * ENNReal.ofReal (First.constant CL) ∧
    firstSize F g w d ≤ ENNReal.ofReal (firstCost CL (First.constant CL)) * ENNReal.ofReal ε ∧
    secondSize F g w d ≤ ENNReal.ofReal (secondCost CL (First.constant CL)) * ENNReal.ofReal M := by
  have hf := First.estimate H hε d
  have hs := First.small H.ambient.constant hε
  exact ⟨normal_sum H hf,first_bounds H hs hf,
    second_bounds H hs hf hM (First.constant_pos H.ambient.constant).le⟩

end Curvature.Initial.ForcedStrip.SecondLapse.Factors
