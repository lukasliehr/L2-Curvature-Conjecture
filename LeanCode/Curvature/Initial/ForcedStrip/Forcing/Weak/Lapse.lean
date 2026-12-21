import Curvature.Initial.ForcedStrip.Forcing.Weak.Normal
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Basic

/-!
# Lapse weights on the positive half-order factor

Lemma 49.16 (`st:initial-angular:r-forcing`). Move the reciprocal
powers onto the factor of order one half *before* estimating the
pairing. This avoids applying a multiplier at order minus three halves.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (leafH componentsH mixedH timeMeasure)
open Phase (coordinate)
open RicciCoordinates (form)
open FirstNormal.Half (sizeV multV power_smul p_trace regular_smul vector_inner first_finite)
open LapseMultipliers (p reciprocal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {F : Phase} {w : Sphere} {τ : Types} {CL ε : ℝ} {g k : Field}
    {f : Ambient → ℝ} {V : Ambient → Ambient} {A : ℝ≥0∞}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
    {j : ℕ}

local notation "C" => ENNReal.ofReal CL
local notation "e" => ENNReal.ofReal ε
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "L" => ENNReal.ofReal (LapseMultipliers.constant CL)
local notation "p₀" => p F g w
local notation "Q" => F.nScalar g w (F.q g w)
local notation "W" => F.W w g d

include H hsmall

theorem power_scalar {s : ℝ} (hs : s ∈ times 2) (hj : j ∈ Icc 1 3)
    (hf : Regular (F.S w) f) (ht : leafH F w s (1/2) f < ⊤) :
    leafH F w s (1/2) (reciprocal F g w j * f) ≤ L * leafH F w s (1/2) f := by
  obtain ⟨A⟩ := LapseMultipliers.action H w hsmall hs hj (by norm_num : |(1:ℝ)/2| ≤ 1/2)
  obtain ⟨u,hu⟩ := Norms.finite_iff.mp ht.ne
  have hh := (hf.post Complex.ofRealCLM.contDiff).smooth.comp_contDiff
    (F.chart w hs).1 (fun _ => F.mem w ⟨hs,trivial⟩)
  have he := (A.smooth hh hu).size_eq
  refine le_trans (le_of_eq ?_) ((A.estimate u).trans_eq (congrArg (L * ·) hu.size_eq.symm))
  exact Eq.trans (congrArg (Norms.size (1/2)) (funext fun _ => Complex.ofReal_mul ..)) he

theorem power_Nq (hj : j ∈ Icc 1 3) (hf : Regular (F.S w) f) (hA : A < ⊤)
    (hu : ∀ s ∈ times 2, leafH F w s (1/2) f ≤ A) :
    mixedH F w 2 (-3/2) (reciprocal F g w j * f * Q) ≤
      C * (L * A) * ENNReal.ofReal (CL * ε) := by
  have hr := VectorTrace.regular_prod (LapseMultipliers.regular H w j) hf
  refine product_Nq H (hr.post (φ := fun z => z.1 * z.2)
    (contDiff_fst.mul contDiff_snd)) (by finiteness) ?_
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s hs
  exact (power_scalar H hsmall hs hj hf ((hu s hs).trans_lt hA)).trans
    (mul_le_mul_right (hu s hs) _)

theorem power_dPr (d : Direction w) (hj : j ∈ Icc 1 3) (hV : Regular (F.S w) V)
    (hA : A < ⊤) (hu : ∀ s ∈ times 2, sizeV F w s V ≤ A) :
    mixedH F w 2 (-3/2) (fun x =>
      form (g x) ((reciprocal F g w j x) • V x) (F.dP g w (F.r w g d) x)) ≤
      C * (L * A) * (C * F.A₁ w g d) := by
  refine product_dPr H d (regular_smul (LapseMultipliers.regular H w j) hV) (by finiteness) ?_
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s hs
  exact (power_smul H hsmall hs hj hV).trans (mul_le_mul_right (hu s hs) _)

theorem commutator_weak :
    mixedH F w 2 (-3/2) (fun x => ((F.a g w x)⁻¹)^2 *
      form (g x) (p₀ x) (F.dP g w (F.r w g d) x)) ≤
      C * (L * (29*C^2*e)) * (C * F.A₁ w g d) := by
  have hp : Regular (F.S w) p₀ := (H.inverse.joint_dP_a H.ambient).restrict w
  have hu := power_dPr H hsmall d (by decide : 2 ∈ Icc (1:ℕ) 3) hp
    (show 29*C^2*e < ⊤ by finiteness) (fun _ hs => p_trace H hsmall hs w)
  simpa only [reciprocal,map_smul,smul_apply,smul_eq_mul] using hu

theorem h_half (s : ℝ) (hs : s ∈ times 2) :
    leafH F w s (1/2) (h F g w d) ≤
      C * (ENNReal.ofReal (FirstNormal.multiplierCost CL) * B) * (29*C^2*e) := by
  have hm := FirstNormal.multiplier_le H hsmall d
  have hb := first_finite H d
  have hp := p_trace H hsmall hs w
  exact (vector_inner H hs (H.inverse.regular_W H.ambient d)
    (hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)) ((H.inverse.joint_dP_a H.ambient).restrict w)
    (hp.trans_lt (by finiteness))).trans (mul_le_mul' (mul_le_mul_right hm _) hp)

end Curvature.Initial.ForcedStrip.Forcing
