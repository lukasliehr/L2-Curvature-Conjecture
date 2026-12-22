import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Low

/-!
# First-order factors in the second lapse equation

Lemma 49.25 (`st:initial-angular:second-A`), part 1. Use the same
estimate for the lapse and the ordinary traces from the first
angular theorem. The mixed fourth bound on the projected gradient
uses (P3)(vi) and (P3)(i) in the horizontal order of v.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse.Factors
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (timeSup leafH mixedH leafLp mixedLp stripSup stripLp magnitude)
open Low (vectorSize)
open Forcing (MixedEstimate)
open FirstNormal.Bulk (Estimate)

set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε C₁ : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {d : Direction w} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (hfirst : First.Output F g w d ε C₁)

local notation "v" => F.v w g d
local notation "W" => F.W w g d
local notation "D" => (ENNReal.ofReal C₁ * ENNReal.ofReal ε)
local notation "L" => ENNReal.ofReal CL

include H hfirst

theorem W_two : timeSup (fun s => leafLp F g w s 2 (F.vectorDLength g w W)) ≤
    ENNReal.ofReal C₁ :=
  hfirst.derivative_sup.trans (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit))

theorem W_four : Estimate F g w 4 (F.vectorDLength g w W) D :=
  ⟨LapseMultipliers.full_continuous H (H.inverse.regular_W H.ambient d),hfirst.derivative_four⟩

theorem v_four : timeSup (fun s => leafLp F g w s 4 v) ≤ L * D := by
  refine iSup₂_le fun s hs =>
    (scalar_four H (H.inverse.regular_v H.ambient d) hs).trans (mul_le_mul_right ?_ _)
  exact (FirstNormal.slice_mono F w v s (by norm_num : (1:ℝ)/2 ≤ 1)).trans
    ((le_iSup₂_of_le s hs le_rfl).trans hfirst.trace_v)

theorem mean_first_four : timeSup (fun s => leafLp F g w s 4 (F.H₁ w g d)) ≤ 3 * (L * D) :=
  triple_sup (T₁_four H hfirst) (fun _ hx => Forcing.First.mean_first_le H d hx)

theorem dv_four : MixedEstimate F g w 4 (vectorSize g (F.dP g w v)) (L^2 * D) := by
  have hv := H.inverse.regular_v H.ambient d
  exact ⟨FirstNormal.gradient_continuous H hv,
    (VectorTrace.Mixed.mixed_gradient H hv).trans (mul_le_mul_right hfirst.v_two _)⟩

include hsmall

theorem dv_two :
    MixedEstimate F g w 2 (vectorSize g (F.dP g w v))
      (2 * (ENNReal.ofReal (FirstNormal.gradientCost CL) * D)) :=
  MixedEstimate.of_strip H hsmall ⟨FirstNormal.gradient_continuous H
    (H.inverse.regular_v H.ambient d),
      (FirstNormal.gradient_two H hsmall d).trans (mul_le_mul_right hfirst.lapse _)⟩

theorem laplace_v : MixedEstimate F g w 2 (F.laplaceP g w v) (2 * (2 * (2*L*D))) :=
  (MixedEstimate.of_strip H hsmall (Forcing.First.laplace_v_two H hsmall d)).enlarge
    (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hfirst.v_two _) _) _)

theorem T₁_strip_four :
    Estimate F g w 4 (magnitude g (F.T₁ w g d)) (8 * (L * D)) := by
  have hc := VectorTrace.magnitude_continuous H (H.inverse.regular_T₁ H.ambient d)
  refine ⟨hc,?_⟩
  simpa using FirstNormal.bulk_of_uniform H hsmall (by decide : 0 < (4:ℕ)) hc
    (A := L * D) (fun s hs => by
      simpa using (show leafLp F g w s 4 (magnitude g (F.T₁ w g d)) ≤ L*D from
        (le_iSup₂_of_le s hs le_rfl).trans (T₁_four H hfirst)))

end Curvature.Initial.ForcedStrip.SecondLapse.Factors
