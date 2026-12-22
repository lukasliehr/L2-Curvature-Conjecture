import Curvature.Initial.SelectedCartesian.Budget

/-!
# Full-space H² of the increasing normal

The Cartesian derivative bounds and compact-support estimate
refer to the same representative before taking gradients.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCartesian
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {S : Setup c} {p : Parameters S} {C Cm : ℝ} {D : CutoffInput p}
    {u : Inversion.Seed}
local notation "ε" => D.d.η.toReal

theorem normal (hm : AuxiliaryMetric.Result D Cm) (he : ε ≤ 1) (hC : 1 ≤ C)
    (r : Bounds.Regular D.g u) (w : Sphere)
    (hflat : ∀ x, 3/2 ≤ ‖x‖ → r.N w x = w.val)
    (hpt : ∀ x, ‖r.N w x - w.val‖ ≤ C * ε)
    (h₂ : eLpNorm (firstLength r.cartesian (r.N w)) 2 (dV D.g) ≤ ENNReal.ofReal (C * ε))
    (h₄ : eLpNorm (firstLength r.cartesian (r.N w)) 4 (dV D.g) ≤ ENNReal.ofReal (C * ε))
    (hD : eLpNorm (secondLength r.cartesian (r.N w)) 2 (dV D.g) ≤ ENNReal.ofReal (C * ε)) :
    Result (r.N w) w (cost Cm C) ε := by
  have hh := supported_bound (f := error (r.N w) w) hpt
    (fun x hx => sub_eq_zero.mpr (hflat x hx))
  have h₁ := gradient r w hm hC (.inl rfl) h₂
  have h₃ := gradient_two r w hm he hC h₄ hD
  have hp := zero_le_one.trans hm.one
  have hc := zero_le_one.trans hC
  have hs : 0 ≤ ε := ENNReal.toReal_nonneg
  have ha : 0 ≤ firstCost Cm C := by unfold firstCost base; positivity
  have hb : 0 ≤ secondCost Cm C := by unfold secondCost base; positivity
  obtain ⟨_,hf,hd,hfd⟩ := budgets hm.one hC
  have hle {A : ℝ} (h : A ≤ cost Cm C) : ENNReal.ofReal (A * ε) ≤ ENNReal.ofReal (cost Cm C * ε) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hs)
  have heq : classicalGradient (error (r.N w) w) = classicalGradient (r.N w) :=
    WaveAtlas.Spatial.gradient_const _ _
  have hu := normal_smooth r w
  refine ⟨?_,(gradient r w hm hC (.inr rfl) h₄).trans (hle hf),h₁.trans (hle hf),
    h₃.trans (hle hd),?_⟩
  · have hh₂ : eLpNorm (classicalGradient (error (r.N w) w)) 2 volume ≤
        ENNReal.ofReal (firstCost Cm C * ε) := by rwa [heq]
    have hh₃ : eLpNorm (classicalGradient (classicalGradient (error (r.N w) w))) 2 volume ≤
        ENNReal.ofReal (secondCost Cm C * ε) := by rwa [heq]
    refine (h2 (hu.sub contDiff_const) hh hh₂ hh₃).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),cost]
    congr 1
    ring
  refine (h1 ((Cap.gradient_smooth hu).of_le (by simp)) h₁ h₃).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
  exact hle hfd

end Curvature.Initial.SelectedCartesian
