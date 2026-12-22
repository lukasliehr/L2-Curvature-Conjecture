import Curvature.Initial.SelectedLapse.Core
import Curvature.Initial.SelectedLog
import Curvature.Initial.ShellLapse

/-!
# Full-space lapse estimates by restriction to the core and its complement
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedLapse
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Label Plane)
open Inversion (Seed)
open ForcedStrip (Low Datum Types Phase)
open ForcedStrip.Norms (stripLp)
open ForcedStrip.VectorTrace.Elliptic (frame_sq)
open ShellPointwise (gradLength)
open SelectedLog (mixed)
open Continuity (frame length dV box)
open SelectedCartesian (core)
open CoreAgreement (Match)
open Local (rotate)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g k : Field} {u : Seed} {F : Phase} {w : Sphere}
    {τ : Types} {CL ε C d : ℝ} {S : WithTop ℝ}

def cost (CL Cm C : ℝ) := 16 * CL + ShellLapse.cost Cm C

theorem cost_one (h : 1 ≤ CL) (Cm C : ℝ) : 1 ≤ cost CL Cm C :=
  (ShellLapse.cost_one Cm C).trans (le_add_of_nonneg_left (by positivity))

structure Result (r : Bounds.Regular g u) (w : Sphere) (C ε : ℝ) : Prop where
  two : eLpNorm (gradLength r (r.a w)) 2 (dV g) ≤ ENNReal.ofReal (C * ε)
  four : eLpNorm (gradLength r (r.a w)) 4 (dV g) ≤ ENNReal.ofReal (C * ε)
  hessian : eLpNorm (mixed r w (r.a w)) 2 (dV g) ≤ ENNReal.ofReal (C * ε)

variable {c : Choices} {A : Setup c} {p : Parameters A} {D : CutoffInput p}
    {r : Bounds.Regular D.g u} {C₀ Cm : ℝ} (H : Datum τ CL D.d.η.toReal D.g D.k F)
    (m : Match D.g F r) (hs : CL * D.d.η.toReal ≤ 1/2) (w : Sphere)
local notation "η" => D.d.η.toReal
local notation "a" => r.a w

variable (ho : ShellOuter.Control r D.k C D.d.η.toReal) (hm : AuxiliaryMetric.Result D Cm)
include H m hs ho hm

theorem gradient {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) :
    eLpNorm (gradLength r a) q (dV D.g) ≤ ENNReal.ofReal (cost CL Cm C * η) := by
  have hc := zero_le_one.trans H.ambient.constant
  exact SelectedNormal.split (SelectedLog.grad_continuous r w)
    (by rcases hq with rfl|rfl <;> norm_num) (by positivity)
    (zero_le_one.trans (ShellLapse.cost_one Cm C))
    (inner_gradient H m hs w hq) (ShellLapse.gradient r w ho hm hq)

theorem result
    {v : Continuity.Incoming (rotate (F.Q w) D.g) (rotate (F.Q w) D.k) S}
    (ht : TrialPrefix C₀ η D.g D.k (F.Q w) v 2 d) (he : EqOn (F.f w) v.solution.f (box 2)) :
    Result r w (cost CL Cm C) η := by
  refine ⟨gradient H m hs w ho hm (Or.inl rfl),gradient H m hs w ho hm (Or.inr rfl),?_⟩
  have hc := zero_le_one.trans H.ambient.constant
  have hh := (inner_hessian H m w ht he).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc (by norm_num : (1:ℝ) ≤ 16))
      H.ambient.positive.le))
  exact SelectedNormal.split (SelectedLog.mixed_continuous r w) (by norm_num)
    (by positivity) (zero_le_one.trans (ShellLapse.cost_one Cm C)) hh
    (ShellLapse.mixed r w ho hm)

end Curvature.Initial.SelectedLapse
