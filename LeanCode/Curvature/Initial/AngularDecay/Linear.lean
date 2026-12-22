import Curvature.Initial.AngularDecay.Operations

/-!
# Multiplication by a graph label

The unbounded terms in a rotating chart are linear functions
of the graph labels. One extra power of decay pays for the label.
When differentiated, the label contributes only a constant.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Parabolic.Continuation.Weight (one_le norm_le bracket)
variable {L : Space → Label →L[ℝ] V}

private theorem label_le (z : Label) (hz : z ∈ interior) :
    ‖z‖ ≤ 2 * bracket z.2 := by
  rw [Prod.norm_def]
  have hs : |z.1| ≤ 2 := (abs_lt.mpr hz.1).le
  rw [Real.norm_eq_abs]
  exact max_le (hs.trans (le_mul_of_one_le_right (by norm_num) (one_le _)))
    ((norm_le _).trans (le_mul_of_one_le_left (one_le _ |>.trans' zero_le_one) one_le_two))

private theorem eval_base (h : Base L (fun _ => 0)) :
    Base (fun p => L p p.2) (fun _ => 0) := by
  refine ⟨h.smooth.mono (fun _ hz => hz.clm_apply contDiffAt_snd),contDiffAt_const,fun m => ?_⟩
  obtain ⟨C,hC,R,hR⟩ := h.small (m+1)
  refine ⟨C*2,by positivity,R,fun z hz hr => ?_⟩
  have he := hR z hz hr
  simp only [sub_zero] at he ⊢
  refine ((L (atZero z)).le_opNorm _).trans
    ((mul_le_mul he (label_le z hz) (norm_nonneg _) (mul_nonneg hC (power_pos _ _).le)).trans_eq ?_)
  have hp := Parabolic.Continuation.Weight.pos z.2
  rw [power,power,Nat.cast_succ,neg_add,Real.rpow_add hp,Real.rpow_neg_one]
  field_simp

private theorem eval_level {n : ℕ} (h : Level L (fun _ => 0) n) :
    Level (fun p => L p p.2) (fun _ => 0) n := by
  induction n generalizing L with
  | zero => exact eval_base h
  | succ n ih =>
    refine ⟨eval_base h.base,fun v => ?_⟩
    have hl := h.2 v
    rw [show refDiff v (fun _ => (0 : Label →L[ℝ] V)) = fun _ => 0 by
      funext t; simp [refDiff]] at hl
    have hv := h.lower.map (φ := fun A => A v.2)
      (contDiffAt_id.clm_apply contDiffAt_const)
    have hh := ((ih hl).pair hv).map (φ := fun z => z.1 + z.2)
      (contDiffAt_fst.add contDiffAt_snd)
    refine hh.congr (h.base.smooth.mono fun z hz => ?_) (.of_forall fun t => ?_)
    · filter_upwards [hz.eventually (by simp)] with p hp
      refine (DFunLike.congr_fun (((hp.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        hasFDerivAt_snd).fderiv) v).trans (add_comm _ _)
    simp [refDiff]

theorem Fast.label (h : Fast L (fun _ => 0)) : Fast (fun p => L p p.2) (fun _ => 0) :=
  fun _ => eval_level (h _)

end Curvature.Initial.AngularDecay
