import Curvature.Initial.SelectedLapse.Hessian
import Curvature.Initial.SelectedNormal.Core
import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Low

/-!
# The bulk gradient and mixed derivative on the open core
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

open ForcedStrip.FirstNormal (bulk_of_uniform grad_a_sup)
open ForcedStrip.FirstTheta.Bounds (gradient_four gradient_derivative)
open SelectedNormal (core_norm)
variable {c : Choices} {A : Setup c} {p : Parameters A} {D : CutoffInput p}
    {r : Bounds.Regular D.g u} {C₀ Cm : ℝ} (H : Datum τ CL D.d.η.toReal D.g D.k F)
    (m : Match D.g F r) (hs : CL * D.d.η.toReal ≤ 1/2) (w : Sphere)
local notation "η" => D.d.η.toReal
local notation "a" => r.a w

include H m hs in
theorem inner_gradient {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) :
    eLpNorm (gradLength r a) q ((dV D.g).restrict core) ≤ ENNReal.ofReal (16*CL*η) := by
  refine (core_norm m (grad_eq r w m) q w).trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),ENNReal.ofReal_ofNat]
  rcases hq with rfl|rfl
  · have hb := bulk_of_uniform H hs (by decide : 0 < (2:ℕ))
      (ForcedStrip.LapseMultipliers.size_continuous H
        ((H.inverse.joint_grad_a H.ambient).restrict w).smooth.continuousOn)
      («A» := ENNReal.ofReal (CL * η)) (fun s ht => by
        simpa using (le_iSup₂_of_le s ht le_rfl).trans (grad_a_sup H w))
    push_cast at hb
    exact hb.trans (mul_le_mul_left (by norm_num : (8:ℝ≥0∞) ≤ 16) _)
  exact (gradient_four H hs w).bound

include H m in
theorem inner_hessian
    {v : Continuity.Incoming (rotate (F.Q w) D.g) (rotate (F.Q w) D.k) S}
    (ht : TrialPrefix C₀ η D.g D.k (F.Q w) v 2 d) (he : EqOn (F.f w) v.solution.f (box 2)) :
    eLpNorm (mixed r w a) 2 ((dV D.g).restrict core) ≤ ENNReal.ofReal (CL*η) :=
  (core_norm m (mixed_eq r w m ht he) 2 w).trans (gradient_derivative H w).bound

end Curvature.Initial.SelectedLapse
