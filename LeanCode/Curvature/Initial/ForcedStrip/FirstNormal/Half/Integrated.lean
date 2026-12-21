import Curvature.Initial.ForcedStrip.FirstNormal.Half.Leaf
import Curvature.Initial.ForcedStrip.FirstNormal.Half.Q

/-!
# Time integration of the normal half-order estimate

Lemma 49.22 (`st:initial-angular:W-bounds`). Only the leaf sizes of
q need an almost-everywhere finiteness argument. The resulting constant
is fixed by the calculus constant and the multiplier bound on W.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal.Half
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field Mat)
open Continuity (frame length times)
open Low (vectorSize)
open Norms (leafH leafLp stripLp componentsH components magnitude mixedH mixedComponents
  mixedLp timeLp timeMeasure timeSup multiplier stripSup)
open Sobolev (sum_coord_axis axis)
open LapseMultipliers (scalar scalarSlot vector vectorIndex p reciprocal)
open Phase (coordinate)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

private theorem finite_ae {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f timeMeasure)
    (h : timeLp 2 f < ⊤) : ∀ᵐ s ∂timeMeasure, f s < ⊤ := by
  rw [timeLp,if_pos hf] at h
  have he := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp h
  simp only [enorm_eq_self] at he
  filter_upwards [ae_lt_top' (hf.pow_const (2:ℝ≥0∞).toReal) he.ne] with s hs
  by_contra! h'
  exact hs.ne (ENNReal.rpow_eq_top_iff.mpr (.inr ⟨top_unique h',by norm_num⟩))

private theorem time_three {u f h : ℝ → ℝ≥0∞} {A B C : ℝ≥0∞}
    (hu : AEMeasurable u timeMeasure) (hf : AEMeasurable f timeMeasure)
    (hh : AEMeasurable h timeMeasure) (he : ∀ᵐ s ∂timeMeasure, u s ≤ A*f s + B*h s + C) :
    timeLp 2 u ≤ A * timeLp 2 f + B * timeLp 2 h + C * 2 := by
  have hm : AEMeasurable (fun s => A*f s + B*h s) timeMeasure :=
    ((aemeasurable_const (b := A)).mul hf).add ((aemeasurable_const (b := B)).mul hh)
  have h₁ := time_fixed hu hm (A := 1) (B := C) (he.mono fun s hs => by rwa [one_mul])
  rw [one_mul] at h₁
  exact h₁.trans (add_le_add_left (time_sum hm hf hh (.of_forall fun _ => le_rfl)) _)

def totalCost (C R K : ℝ≥0∞) := R*C + (R*C*K*(4*C^2) + 2 * traceCost C R K)

private theorem total_arithmetic (C R K B D e : ℝ≥0∞) :
    R*(C*D) + R*C*K*B*(4*C^2*e) + traceCost C R K * (e*B)*2 ≤
      totalCost C R K * (D + e * B) := by
  have h₁ : R*C ≤ totalCost C R K := le_self_add
  have h₂ : R*C*K*(4*C^2) + 2 * traceCost C R K ≤ totalCost C R K := le_add_self
  rw [mul_add (totalCost _ _ _)]
  exact le_trans (le_of_eq (by ring))
    (add_le_add (mul_le_mul_left h₁ D) (mul_le_mul_left h₂ (e*B)))

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {s : ℝ} {x : Ambient} {V Z : Ambient → Ambient} {f : Ambient → ℝ}
    (H : Datum T CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
    (hs : s ∈ times 2)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "p₀" => p F g w
local notation "q" => F.q g w
local notation "Θ" => F.thetaArray g w
local notation "B₀" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "C₀" => ENNReal.ofReal CL
local notation "δ" => ENNReal.ofReal ε
local notation "R₀" => ENNReal.ofReal (LapseMultipliers.constant CL)
local notation "U" => F.vectorN g w W
local notation "P" => F.dP g w v

include H hsmall

theorem integrated {K : ℝ≥0∞} (hK : K < ⊤) (hm : multV F g w W ≤ K * B₀) :
    mixedComponents F w 2 (1/2) (coordinate U) ≤
      totalCost C₀ R₀ K * (mixedH F w 2 2 v + δ*B₀) := by
  have hu : ContinuousOn U (F.S w) :=
    (VectorTrace.smooth_vectorDCLM H (H.inverse.regular_W H.ambient d)).continuousOn.clm_apply
      ((H.inverse.joint_N H.ambient).restrict w).smooth.continuousOn
  have hp := VectorTrace.regular_dP H (H.inverse.regular_v H.ambient d)
  have hq := Measurable.scalar_ae ((H.inverse.joint_q H.ambient).restrict w) (1/2)
  have he := q_half H w hsmall
  have hq' := finite_ae hq (he.trans_lt (by finiteness))
  have hd := gradient_mixed_half H (H.inverse.regular_v H.ambient d)
  refine le_trans (time_three (measurable_sizeV hu) (measurable_sizeV hp.smooth.continuousOn) hq
    (A := R₀) (B := R₀*C₀*K*B₀) (C := traceCost C₀ R₀ K * (δ*B₀)) ?_) ?_
  · filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
      hq'] with s hst ht
    exact leaf_estimate H hsmall d hst hK hm ht
  exact (add_le_add_left (add_le_add (mul_le_mul_right hd R₀)
    (mul_le_mul_right he (R₀*C₀*K*B₀))) _).trans (total_arithmetic ..)

end Curvature.Initial.ForcedStrip.FirstNormal.Half
