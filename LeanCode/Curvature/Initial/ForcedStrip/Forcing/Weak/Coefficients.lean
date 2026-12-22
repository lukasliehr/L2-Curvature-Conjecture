import Curvature.Initial.ForcedStrip.Forcing.Weak.Traces

/-!
# The four weak products in the differentiated angular sources

Lemma 49.16 (`st:initial-angular:r-forcing`). Estimate each product
at order minus three halves with one constant. In the first three
estimates smallness comes from Nq. In the last it comes from the
trace of the second form k.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (leafH mixedH timeMeasure)
open RicciCoordinates (form)
open FirstNormal.Half (sizeV first_finite)
open LapseMultipliers (reciprocal)
open VectorTrace (sharp regular_dP)
open Low (kArray)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {w : Sphere} {τ : Types} {CL ε : ℝ} {g k : Field}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
local notation "a" => F.a g w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Q" => F.nScalar g w (F.q g w)
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "A" => Weak.coefficientCost CL
local notation "δ" => ENNReal.ofReal ε
local notation "target" => (weakCost CL * δ * B)

include H

theorem regular_Q (w : Sphere) : Regular (F.S w) (F.nScalar g w (F.q g w)) :=
  H.inverse.regular_nScalar H.ambient ((H.inverse.joint_q H.ambient).restrict w)

include hsmall

private theorem weighted_Q {j : ℕ} (hj : j ∈ Icc 1 3) {f : Ambient → ℝ}
    (hf : Regular (F.S w) f)
    (hu : ∀ᵐ s ∂timeMeasure, leafH F w s (1/2) f ≤ A * B) :
    Negative F w (fun x => ((a x)⁻¹^j * f x) * Q x) target := by
  have hh : Regular (F.S w) (reciprocal F g w j * f) :=
    (VectorTrace.regular_prod (LapseMultipliers.regular H w j) hf).post
      (φ := fun z => z.1 * z.2) (by fun_prop)
  have he := ENNReal.mul_lt_top (Weak.coefficientCost_finite CL) (first_finite H d)
  have hm : ∀ᵐ s ∂timeMeasure, leafH F w s (1/2) (reciprocal F g w j * f) ≤
      ENNReal.ofReal (LapseMultipliers.constant CL) * (A * B) := by
    filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
      hu] with s hs h
    exact (power_scalar H hsmall hs hj hf (h.trans_lt he)).trans (mul_le_mul_right h _)
  refine ⟨hh.smooth.continuousOn.mul (regular_Q H w).smooth.continuousOn,
    (product_Nq H hh (ENNReal.mul_lt_top ENNReal.ofReal_lt_top he) hm).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant),weakCost]
  ring

theorem trace_Q :
    Negative F w (fun x => ((a x)⁻¹ * F.H₁ w g d x) * Q x) target := by
  simpa only [pow_one] using weighted_Q H hsmall d (by decide : (1:ℕ) ∈ Icc 1 3)
    (First.H₁_regular H d) (Weak.trace_half H hsmall d)

theorem h_Q :
    Negative F w (fun x => ((a x)⁻¹^2 * h F g w d x) * Q x) target := by
  have hw := H.inverse.regular_W H.ambient d
  have hp := (H.inverse.joint_dP_a H.ambient).restrict w
  have hh : Regular (F.S w) (h F g w d) := (((H.ambient.joint_form F).restrict w).apply hw).apply hp
  exact weighted_Q H hsmall d (by decide : (2:ℕ) ∈ Icc 1 3) hh
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs => Weak.height_half H hsmall d hs)

theorem k_Q :
    Negative F w (fun x => ((a x)⁻¹ * form (k x) (N x) (W x)) * Q x) target := by
  have hu : ∀ᵐ s ∂timeMeasure, leafH F w s (1/2) (kNW F g k w d) ≤ A * B :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hs =>
      (Weak.paired_half H hsmall d hs).trans (mul_le_mul_left (Weak.paired_le CL) _)
  simpa only [pow_one,kNW] using weighted_Q H hsmall d (by decide : (1:ℕ) ∈ Icc 1 3)
    (Weak.kNW_regular H d) hu

theorem k_dPr :
    Negative F w (fun x => form (g x) ((a x)⁻¹ • sharp (g x) (kArray k x) (N x))
      (F.dP g w (F.r w g d) x)) target := by
  have hr := Weak.raised_regular H w
  have ht := regular_dP H (H.inverse.regular_r H.ambient d)
  have ha := FirstNormal.Half.regular_smul (LapseMultipliers.regular H w 1) hr
  have hh := ((((H.ambient.joint_form F).restrict w).apply ha).apply ht).smooth.continuousOn
  have hu : ∀ s ∈ times 2, sizeV F w s (raisedK F g k w) ≤ A * δ :=
    fun s hs => (Weak.raised_half H hsmall w hs).trans
      (mul_le_mul_left (le_self_add.trans le_self_add) _)
  have he := power_dPr H hsmall d (by decide : (1:ℕ) ∈ Icc 1 3) hr
    (ENNReal.mul_lt_top (Weak.coefficientCost_finite CL) ENNReal.ofReal_lt_top) hu
  have heq : reciprocal F g w 1 = fun x => (a x)⁻¹ := by funext x; simp [reciprocal]
  rw [heq] at he hh
  refine ⟨hh,he.trans ?_⟩
  have hb : F.A₁ w g d ≤ B := le_add_self.trans le_self_add
  exact (mul_le_mul_right (mul_le_mul_right hb _) _).trans_eq (by unfold weakCost; ring)

end Curvature.Initial.ForcedStrip.Forcing
