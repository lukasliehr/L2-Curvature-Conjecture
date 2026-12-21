import Curvature.Initial.ForcedStrip.FirstNormal.Gradient.Second
import Curvature.Initial.ForcedStrip.VectorTrace.Mixed.Norm

/-!
# Low factors in the first normal derivative

Lemma 49.22 (`st:initial-angular:W-bounds`), first derivative terms.
Control both components of the lapse gradient by the full gradient
before using the all-time area bound. The fourth norms use the
volume identity with its actual lapse.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripLp magnitude)
open Low (vectorSize)
open VectorTrace (magnitude_continuous)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) {s : ℝ}

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

include H

theorem grad_a_sup (w : Sphere) :
    timeSup (fun s => leafLp F g w s 2 (vectorSize g (F.gradScalar g w (F.a g w)))) ≤
      ENNReal.ofReal (CL*ε) :=
  (timeSup_le_mixed H (LapseMultipliers.size_continuous H
    ((H.inverse.joint_grad_a H.ambient).restrict w).smooth.continuousOn)).trans
      (LapseMultipliers.low H w).1

theorem p_leaf_two (w : Sphere) (hs : s ∈ times 2) :
    leafLp F g w s 2 (vectorSize g (F.dP g w (F.a g w))) ≤ ENNReal.ofReal (CL*ε) := by
  refine le_trans ?_ ((le_iSup₂_of_le s hs le_rfl).trans (grad_a_sup H w))
  refine eLpNorm_mono fun y => ?_
  have hn (x v : Ambient) : ‖Continuity.length (g x) v‖ = Continuity.length (g x) v :=
    Real.norm_of_nonneg (Real.sqrt_nonneg _)
  simp only [Phase.pullScalar,vectorSize,hn]
  exact LapseMultipliers.projection_le H (F.mem w (z := (s,y)) ⟨hs,trivial⟩) _

theorem q_leaf_two (w : Sphere) (hs : s ∈ times 2) :
    leafLp F g w s 2 (F.q g w) ≤ ENNReal.ofReal (CL*ε) := by
  refine le_trans ?_ ((le_iSup₂_of_le s hs le_rfl).trans (grad_a_sup H w))
  refine eLpNorm_mono fun y => ?_
  let x := F.X w (s,y)
  let v := F.gradScalar g w (F.a g w) x
  have hh := LapseMultipliers.projection_sq H (F.mem w (z := (s,y)) ⟨hs,trivial⟩) v
  change ‖form (g x) (F.N g w x) v‖ ≤ ‖Continuity.length (g x) v‖
  rw [RicciCoordinates.form_symm (H.ambient.data.metric_symm x)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq hh

include hsmall

theorem p_strip_four (w : Sphere) :
    stripLp F g w 4 (vectorSize g (F.dP g w (F.a g w))) ≤ 8 * ENNReal.ofReal (CL*ε) := by
  have hl := H.low.lapse w
  unfold Low.lapseSize Low.spatialLapse at hl
  have hp : mixedLp F g w ⊤ 4 (vectorSize g (F.dP g w (F.a g w))) ≤
      ENNReal.ofReal (CL*ε) :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans hl)))))
  simpa using LapseMultipliers.bulk H hsmall (by decide : 0 < (4:ℕ))
    (gradient_continuous H ((H.inverse.joint_a H.ambient).restrict w))
    (by simpa using hp : mixedLp F g w ⊤ (↑(4:ℕ)) (vectorSize g (F.dP g w (F.a g w))) ≤
      ENNReal.ofReal (CL*ε))

theorem q_strip_four (w : Sphere) :
    stripLp F g w 4 (F.q g w) ≤ 8 * ENNReal.ofReal (CL*ε) := by
  have hq := (LapseMultipliers.low H w).2.2.2.2.1
  simpa using LapseMultipliers.bulk H hsmall (by decide : 0 < (4:ℕ))
    ((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn
    (by simpa using hq : mixedLp F g w ⊤ (↑(4:ℕ)) (F.q g w) ≤ ENNReal.ofReal (CL*ε))

theorem theta_strip_four (w : Sphere) :
    stripLp F g w 4 (magnitude g (F.thetaArray g w)) ≤ 8 * ENNReal.ofReal (CL*ε) := by
  have hθ : mixedLp F g w ⊤ 4 (magnitude g (F.thetaArray g w)) ≤ ENNReal.ofReal (CL*ε) :=
    le_add_self.trans (le_self_add.trans (H.low.theta w))
  simpa using LapseMultipliers.bulk H hsmall (by decide : 0 < (4:ℕ))
    (magnitude_continuous H ((H.inverse.joint_thetaArray H.ambient).restrict w))
    (by simpa using hθ : mixedLp F g w ⊤ (↑(4:ℕ)) (magnitude g (F.thetaArray g w)) ≤
      ENNReal.ofReal (CL*ε))

theorem bulk_of_uniform {f : Ambient → ℝ} {n : ℕ} {A : ℝ≥0∞}
    (hn : 0 < n) (hf : ContinuousOn f (F.S w))
    (ha : ∀ s ∈ times 2, leafLp F g w s n f ≤ A) : stripLp F g w n f ≤ 8*A := by
  refine LapseMultipliers.bulk H hsmall hn hf ?_
  have hm := VectorTrace.Mixed.leaf_measurable H hf
    (show (↑n:ℝ≥0∞) ≠ 0 by positivity) (by finiteness)
  rw [mixedLp,timeLp,if_pos hm,eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s hs
  simpa using ha s hs

end Curvature.Initial.ForcedStrip.FirstNormal
