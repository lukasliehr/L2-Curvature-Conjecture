import Curvature.Exterior.Trajectory.Variation

/-!
# Displacement from the identity

In `st:fd094-1:trajectory`, once the trajectory jets are bounded, the
full velocity composite has jets proportional to b. Integrating each
evaluated jet from zero gives the factor t without dividing by the
size or the elapsed time.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Trajectory

open Harmonic (X)
open Optical.JetProducts (jet jet_le term composition)
open Graph.JetBound (finite)

variable {s b t A : ℝ} {Z W : Field} {j m : ℕ} {y : X}

def jetCost (A : ℝ) (m : ℕ) := Optical.JetProducts.C m * (bound A m)^m * A

theorem jetCost_nonneg (m : ℕ) (hA : 0 ≤ A) : 0 ≤ jetCost A m :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (Optical.JetProducts.one_le _))
    (pow_nonneg (zero_le_one.trans (one_le_bound ..)) _)) hA

namespace Flow

variable (h : Flow s W Z) (hA : 0 ≤ A) (hb : b ∈ Icc (0:ℝ) 2)
    (hW : ∀ t ∈ Icc 0 s, ∀ z ∈ outer, jet m (slice W t) z ≤ A*b)
include h hA hb hW

theorem velocity_jet (hy : y ∈ inner) (ht : t ∈ Icc 0 s) :
    jet m (slice (velocity W Z) t) y ≤ jetCost A m * b := by
  have hf : ContDiffAt ℝ ∞ (slice W t) (slice Z t y) :=
    (Momentum.smooth_parameter h.field ht).contDiffAt (isOpen_ball.mem_nhds (h.maps t ht hy))
  have hg := (h.path_smooth ht).contDiffAt (isOpen_ball.mem_nhds hy)
  exact (composition hf hg (one_le_bound A m) (h.path_jet hA hb hW hy ht)
    (hW t ht _ (h.maps t ht hy))).trans_eq (mul_assoc _ A b).symm

theorem increment (hy : y ∈ inner) (ht : t ∈ Icc 0 s)
    (hj : j ≤ m) {u : Fin j → X} (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖variation Z y u t - variation Z y u 0‖ ≤ jetCost A m * b * t := by
  have hv := h.velocity_continuous hy u
  have hd := fun v hv => h.velocity_derivative (t := v) hv hy u
  have hh : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
  have hc : IntervalIntegrable (fun _ => jetCost A m * b) volume 0 t :=
    intervalIntegrable_const
  refine (integral (h.path_continuous hy u) hv hd ht).trans
    ((intervalIntegral.integral_mono_on ht.1
      ((hv.norm.mono hh).intervalIntegrable_of_Icc ht.1) hc ?_).trans_eq ?_)
  · intro v h₁
    exact ((iteratedFDeriv ℝ j (slice (velocity W Z) v) y).unit_le_opNorm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hu)).trans
        ((term hj).trans (h.velocity_jet hA hb hW hy (hh h₁)))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]

theorem displacement (hy : y ∈ inner) (ht : t ∈ Icc 0 s) :
    jet m (slice Z t - id) y ≤ jetCost A m * b * t := by
  have hs := (h.path_smooth ht).contDiffAt (isOpen_ball.mem_nhds hy)
  refine jet_le fun j hj => ?_
  rw [iteratedFDeriv_sub_apply (hs.of_le (finite j)) contDiffAt_id,← h.initial_jet hy j]
  exact Momentum.opNorm_le (mul_nonneg (mul_nonneg (jetCost_nonneg m hA) hb.1) ht.1)
    fun _ hu => h.increment hA hb hW hy ht hj hu

end Flow
end Curvature.Exterior.Trajectory
