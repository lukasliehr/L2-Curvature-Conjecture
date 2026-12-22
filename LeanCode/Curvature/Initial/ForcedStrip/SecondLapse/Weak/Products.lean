import Curvature.Initial.ForcedStrip.Forcing.Estimates
import Curvature.Initial.ForcedStrip.Forcing.Calculus

/-!
# Multiplication by a factor uniformly in the leaf fourth norm

Lemma 49.25 (`st:initial-angular:second-A`). The time norm is
always second order. The other factor may have spatial norm two
or four, giving spatial norms four thirds and two respectively.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH)
open FirstNormal.Bulk (Estimate)
open VectorTrace.Bulk (pull_measurable)

set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace MixedEstimate

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {p A B : ℝ≥0∞} {u v : Ambient → ℝ}

include H

theorem holder {q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hu : ContinuousOn u (F.S w)) (hs : timeSup (fun s => leafLp F g w s p u) ≤ A)
    (hv : MixedEstimate F g w q v B) :
    MixedEstimate F g w r (fun x => u x * v x) (A * B) := by
  have hc : ContinuousOn (fun x => u x * v x) (F.S w) := hu.mul hv.continuous
  refine ⟨hc,le_trans (Norms.time_le 2 A (measurable H hc r) (measurable H hv.continuous q) ?_)
    (mul_le_mul_right hv.bound _)⟩
  intro s ht
  have hb : leafLp F g w s p u ≤ A := (le_iSup₂_of_le s ht le_rfl).trans hs
  exact (eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r)
    (pull_measurable hv.continuous ht) (pull_measurable hu ht)).trans (mul_le_mul_left hb _)

theorem four_two (hu : ContinuousOn u (F.S w))
    (hs : timeSup (fun s => leafLp F g w s 4 u) ≤ A)
    (hv : MixedEstimate F g w 2 v B) :
    MixedEstimate F g w (4/3) (fun x => u x * v x) (A * B) := by
  haveI : ENNReal.HolderTriple 4 2 (4/3) :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  exact holder H hu hs hv

theorem four_four (hu : ContinuousOn u (F.S w))
    (hs : timeSup (fun s => leafLp F g w s 4 u) ≤ A)
    (hv : MixedEstimate F g w 4 v B) :
    MixedEstimate F g w 2 (fun x => u x * v x) (A * B) := by
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  exact holder H hu hs hv

end MixedEstimate
end Curvature.Initial.ForcedStrip.Forcing
