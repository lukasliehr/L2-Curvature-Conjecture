import Curvature.Initial.ForcedStrip.Forcing.Estimates.Basic

/-!
# Products in the mixed first spatial norm

For `st:initial-angular:r-forcing`, multiply a factor with a
uniform second norm on the leaves by a factor with mixed second
norm. A further bounded factor costs just its strip supremum.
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

theorem product (hu : ContinuousOn u (F.S w))
    (hs : timeSup (fun s => leafLp F g w s 2 u) ≤ A)
    (hv : MixedEstimate F g w 2 v B) :
    MixedEstimate F g w 1 (fun x => u x * v x) (A * B) := by
  have hc : ContinuousOn (fun x => u x * v x) (F.S w) := hu.mul hv.continuous
  refine ⟨hc,le_trans (Norms.time_le 2 A (measurable H hc 1) (measurable H hv.continuous 2) ?_)
    (mul_le_mul_right hv.bound _)⟩
  intro s ht
  have hb : leafLp F g w s 2 u ≤ A := (le_iSup₂_of_le s ht le_rfl).trans hs
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (pull_measurable hv.continuous ht) (pull_measurable hu ht)).trans (mul_le_mul_left hb _)

theorem product_right (hu : MixedEstimate F g w 2 u A)
    (hv : ContinuousOn v (F.S w)) (hs : timeSup (fun s => leafLp F g w s 2 v) ≤ B) :
    MixedEstimate F g w 1 (fun x => u x * v x) (A * B) := by
  simpa only [mul_comm] using product H hv hs hu

theorem product_strip (hsmall : CL*ε ≤ 1/2) (hu : ContinuousOn u (F.S w))
    (hs : timeSup (fun s => leafLp F g w s 2 u) ≤ A) (hv : Estimate F g w 2 v B) :
    MixedEstimate F g w 1 (fun x => u x * v x) (A * (2 * B)) :=
  product H hu hs (of_strip H hsmall hv)

theorem mono_enorm (hu : MixedEstimate F g w p u A) (hv : ContinuousOn v (F.S w))
    (he : ∀ x ∈ F.S w, ‖v x‖ₑ ≤ B * ‖u x‖ₑ) : MixedEstimate F g w p v (B * A) := by
  refine ⟨hv,le_trans (Norms.time_le 2 B (measurable H hv p) (measurable H hu.continuous p) ?_)
    (mul_le_mul_right hu.bound _)⟩
  intro s hs
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (pull_measurable hu.continuous hs)
    (.of_forall fun y => he _ (F.mem w (z := (s,y)) ⟨hs,trivial⟩))

theorem scale (hu : MixedEstimate F g w p u A) (n : ℕ) :
    MixedEstimate F g w p (fun x => (n:ℝ) * u x) ((n:ℝ≥0∞) * A) := by
  refine mono_enorm H hu (continuousOn_const.mul hu.continuous) ?_
  intro x _
  rw [enorm_mul,← ofReal_norm,Real.norm_of_nonneg (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem left_bound (hu : MixedEstimate F g w p u A) (hv : ContinuousOn v (F.S w))
    (hs : stripSup F w v ≤ B) :
    MixedEstimate F g w p (fun x => v x * u x) (B * A) := by
  refine mono_enorm H hu (hv.mul hu.continuous) ?_
  intro x hx
  rw [enorm_mul]
  exact mul_le_mul_left ((le_iSup₂_of_le x hx le_rfl).trans hs) _

theorem right_bound (hu : MixedEstimate F g w p u A) (hv : ContinuousOn v (F.S w))
    (hs : stripSup F w v ≤ B) :
    MixedEstimate F g w p (fun x => u x * v x) (A * B) := by
  simpa only [mul_comm] using left_bound H hu hv hs

theorem left (hu : MixedEstimate F g w p u A) (hv : ContinuousOn v (F.S w)) :
    MixedEstimate F g w p (fun x => v x * u x) (stripSup F w v * A) :=
  left_bound H hu hv le_rfl

theorem right (hu : MixedEstimate F g w p u A) (hv : ContinuousOn v (F.S w)) :
    MixedEstimate F g w p (fun x => u x * v x) (A * stripSup F w v) :=
  right_bound H hu hv le_rfl

end MixedEstimate
end Curvature.Initial.ForcedStrip.Forcing
