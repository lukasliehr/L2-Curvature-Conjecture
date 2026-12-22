import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Fourth
import Curvature.Initial.ForcedStrip.Forcing.ProductEstimate.Sup
import Curvature.Initial.ForcedStrip.Forcing.Estimates

/-!
# Background fields for the second variation

Lemma 49.25 (`st:initial-angular:second-A`), part 1. The time
suprema below include both caps. The mixed bounds use area in
space and Lebesgue measure in time. No derivative of the angular
normal variation enters the background factors.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse.Factors
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Norms (timeMeasure timeLp timeSup leafH mixedH leafLp mixedLp stripSup stripLp mixedComponents
  multiplier magnitude components componentsH)
open Low (vectorSize kArray)
open Forcing (MixedEstimate)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε C₁ : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)

local notation "E" => ENNReal.ofReal (CL * ε)

theorem triple_sup {u f : Ambient → ℝ} {A q : ℝ≥0∞}
    (hu : timeSup (fun s => leafLp F g w s q u) ≤ A)
    (hf : ∀ x ∈ F.S w, |f x| ≤ 3 * u x) :
    timeSup (fun s => leafLp F g w s q f) ≤ 3 * A := by
  refine iSup₂_le fun s hs => ?_
  have hl : leafLp F g w s q u ≤ A := (le_iSup₂_of_le s hs le_rfl).trans hu
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 3)
    (g := F.pullScalar w u s) (.of_forall fun y => ?_) _) ?_
  · have hx : F.X w (s,y) ∈ F.S w := F.mem w ⟨hs,trivial⟩
    exact (hf _ hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  · rw [ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hl _

include H

theorem p_two (w : Sphere) :
    timeSup (fun s => leafLp F g w s 2 (vectorSize g (F.dP g w (F.a g w)))) ≤ E :=
  iSup₂_le fun _ hs => FirstNormal.p_leaf_two H w hs

theorem q_two (w : Sphere) : timeSup (fun s => leafLp F g w s 2 (F.q g w)) ≤ E :=
  iSup₂_le fun _ hs => FirstNormal.q_leaf_two H w hs

theorem theta_two (w : Sphere) :
    timeSup (fun s => leafLp F g w s 2 (magnitude g (F.thetaArray g w))) ≤ E := by
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  exact FirstNormal.theta_sup H w

theorem mean_two (w : Sphere) : timeSup (fun s => leafLp F g w s 2 (F.H g w)) ≤ 3 * E :=
  triple_sup (theta_two H w) (fun _ _ => Forcing.First.mean_le H w _)

theorem p_four (w : Sphere) :
    timeSup (fun s => leafLp F g w s 4 (vectorSize g (F.dP g w (F.a g w)))) ≤ E :=
  fourth_of_mixed H (FirstNormal.Bulk.p_continuous H w) (FirstNormal.Bulk.p_top H w)

theorem q_four (w : Sphere) : timeSup (fun s => leafLp F g w s 4 (F.q g w)) ≤ E :=
  fourth_of_mixed H ((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn
    (LapseMultipliers.low H w).2.2.2.2.1

theorem theta_four (w : Sphere) :
    timeSup (fun s => leafLp F g w s 4 (magnitude g (F.thetaArray g w))) ≤ E :=
  fourth_of_mixed H (FirstNormal.Bulk.theta_continuous H w) (FirstNormal.Bulk.theta_top H w)

theorem mean_four (w : Sphere) : timeSup (fun s => leafLp F g w s 4 (F.H g w)) ≤ 3 * E :=
  triple_sup (theta_four H w) (fun _ _ => Forcing.First.mean_le H w _)

theorem k_four (w : Sphere) :
    timeSup (fun s => leafLp F g w s 4 (magnitude g (kArray k))) ≤ E :=
  iSup₂_le fun s hs => le_add_self.trans ((le_iSup₂_of_le s hs le_rfl).trans
    (le_add_self.trans (H.low.second w)))

theorem Nq_half (w : Sphere) :
    mixedH F w 2 (-1/2) (F.nScalar g w (F.q g w)) ≤ E :=
  le_add_self.trans (H.low.lapse w)

include hsmall

theorem k_two (w : Sphere) :
    timeSup (fun s => leafLp F g w s 2 (magnitude g (kArray k))) ≤ 72 * E :=
  Forcing.k_sup H hsmall w

theorem dq_two (w : Sphere) :
    MixedEstimate F g w 2 (vectorSize g (F.dP g w (F.q g w))) (2 * E) :=
  MixedEstimate.of_strip H hsmall ⟨LapseMultipliers.dPq_continuous H,
    (LapseMultipliers.low H w).2.2.2.1⟩

theorem hessian_a (w : Sphere) :
    MixedEstimate F g w 2 (F.hessianLength g w (F.a g w)) (2 * (29 * E)) :=
  MixedEstimate.of_strip H hsmall (FirstTheta.hessian_a H hsmall w)

theorem laplace_a (w : Sphere) :
    MixedEstimate F g w 2 (F.laplaceP g w (F.a g w)) (2 * (2 * (29 * E))) :=
  MixedEstimate.of_strip H hsmall (Forcing.First.E_two H hsmall w)

end Curvature.Initial.ForcedStrip.SecondLapse.Factors
