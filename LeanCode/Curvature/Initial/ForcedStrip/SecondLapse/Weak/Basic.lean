import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Products

/-!
# Mixed negative half order for the second variation

For `st:initial-angular:second-A`, additions and multiplications by
real constants preserve the actual horizontal representatives.
The spatial norm is taken before the time integral.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH)
open FirstNormal.Bulk (Estimate)
open Forcing (MixedEstimate scalar_measurable mixed_combine)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

structure Half (F : Phase) (w : Sphere) (u : Ambient → ℝ) (A : ℝ≥0∞) : Prop where
  continuous : ContinuousOn u (F.S w)
  bound : mixedH F w 2 (-1/2) u ≤ A

namespace Half

variable {F : Phase} {w : Sphere} {u v : Ambient → ℝ} {A B : ℝ≥0∞}

theorem enlarge (hu : Half F w u A) (h : A ≤ B) : Half F w u B :=
  ⟨hu.continuous,hu.bound.trans h⟩

theorem add (hu : Half F w u A) (hv : Half F w v B) :
    Half F w (fun x => u x + v x) (A+B) :=
  ⟨hu.continuous.add hv.continuous,
    (mixed_combine hu.continuous hv.continuous (hu.continuous.add hv.continuous)
      (fun _ _ => Forcing.leaf_add ..)).trans (add_le_add hu.bound hv.bound)⟩

theorem sub (hu : Half F w u A) (hv : Half F w v B) :
    Half F w (fun x => u x - v x) (A+B) :=
  ⟨hu.continuous.sub hv.continuous,
    (mixed_combine hu.continuous hv.continuous (hu.continuous.sub hv.continuous)
      (fun _ _ => Forcing.leaf_sub ..)).trans (add_le_add hu.bound hv.bound)⟩

theorem scale (hu : Half F w u A) (c : ℝ) :
    Half F w (fun x => c * u x) (‖c‖ₑ * A) := by
  have hc : ContinuousOn (fun x => c * u x) (F.S w) := continuousOn_const.mul hu.continuous
  exact ⟨hc,(Norms.time_le 2 _ (scalar_measurable hc (-1/2))
    (scalar_measurable hu.continuous (-1/2)) (fun _ _ => Forcing.leaf_scale ..)).trans
      (mul_le_mul_right hu.bound _)⟩

theorem neg (hu : Half F w u A) : Half F w (fun x => -u x) A := by
  simpa only [neg_one_mul,enorm_neg,enorm_one,one_mul] using hu.scale (-1)

theorem congr (hu : Half F w u A) (he : EqOn u v (F.S w)) : Half F w v A := by
  have hc := hu.continuous.congr he.symm
  refine ⟨hc,le_trans ?_ hu.bound⟩
  rw [← one_mul (mixedH F w 2 (-1/2) u)]
  refine Norms.time_le _ _ (scalar_measurable hc _) (scalar_measurable hu.continuous _)
    fun s hs => ?_
  rw [one_mul]
  exact le_of_eq (congrArg (Norms.size (-1/2)) (funext fun y =>
    congrArg Complex.ofReal (he (F.mem w (z := (s,y)) ⟨hs,trivial⟩)).symm))

end Half
end Curvature.Initial.ForcedStrip.SecondLapse
