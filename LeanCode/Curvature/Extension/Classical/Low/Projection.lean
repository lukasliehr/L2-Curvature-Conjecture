import Curvature.Extension.Classical.Low.Selection
import Curvature.Extension.Classical.Low.Source
import Curvature.Extension.Classical.Agreement
import Curvature.Extension.Radial.RightInverse.Solution
import Curvature.Extension.Selection.Support

/-!
# Exterior support of the selected correction

The projection step of `st:classical-extension:low-properties`. The
equation is first solved on the whole Hilbert ball. Local agreement for
a different correction, constructed from the exterior source, then
forces agreement of these corrections.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open Curvature.Hilbert.ImplicitBall (pair)
open scoped ContDiff
noncomputable section

namespace Curvature.Extension.Classical.Low

open Residual
open Radial (ExteriorCorrection ExteriorSource)
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

variable {c : Choices} {K : ℝ} {M : ℕ → ℝ} {s : Param → Correction} {d : Data}

theorem exterior_residual {z : Correction} (hz : ExteriorCorrection z)
    (hy : pair z (d.seedClass c) ∈ ball (0 : Input) τ) :
    ExteriorSource (F (pair z (d.seedClass c))) := by
  have he := d.outside_FRaw c hz (domain hy).1
  obtain ⟨hl,hr⟩ := represents_F hy
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hl, he] with x hx hxe using
      hx.trans (congrArg WithLp.fst hxe)
  · filter_upwards [ae_restrict_of_ae hr, he] with x hx hxe using
      hx.trans (congrArg WithLp.snd hxe)

theorem exterior_selection (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) :
    let z := selected s (d.seedClass c)
    ExteriorCorrection z ∧ ExteriorSource (F (pair z (d.seedClass c))) := by
  let p := d.seedClass c
  have hw : pair (0 : X) p ∈ admissible K M := h.sizes.shifted hp
  obtain ⟨h₀, hl⟩ := contraction h hw
  obtain ⟨hz,he,_⟩ := on_closed_ball h b hp
  have hsmall : ‖p‖ < 2 * threshold τ K M := Sizes.seed_small hw
  have hc : K * ‖F (pair 0 p)‖ ≤ Selection.radius τ K M / 4 :=
    (mul_le_mul_of_nonneg_left h₀ h.sizes.K_pos.le).trans (by
      rw [← mul_assoc]; exact h.sizes.scaled_seed hsmall)
  exact support_of_contraction h.sizes.radius_pos h.sizes.K_pos (Radial.Q c.transition 0)
    (h.inv.norm _) (fun z => F (pair z p)) hc hl ExteriorSource ExteriorCorrection exterior
    exterior_bound exterior_vanish (fun _ _ => exterior_error _ _)
    (fun _ => Radial.Q_exterior c.transition)
    (fun _ hw' ht => exterior_residual (d := d) (c := c) ht (h.sizes.in_domain hsmall hw')) hz he

theorem vanishing_constraints (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) :
    Phi (pair (selected s (d.seedClass c)) (d.seedClass c)) = 0 := by
  have he := Radial.Q_right_inverse c.transition (exterior_selection h b hp).2
  rw [← (on_closed_ball h b hp).2.1, F] at he
  exact (sub_eq_self.mp he.symm)

theorem vanishing_raw (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) :
    PhiRaw (selected s (d.seedClass c)) (d.seedClass c) =ᵐ[volume] 0 := by
  have hw : pair (0 : X) (d.seedClass c) ∈ admissible K M := h.sizes.shifted hp
  have hy : pair (selected s (d.seedClass c)) (d.seedClass c) ∈ ball (0 : Input) τ :=
    h.sizes.in_domain (Sizes.seed_small hw) (on_closed_ball h b hp).1
  have he := represents_Phi hy
  rw [vanishing_constraints h b hp] at he
  have hl := he.1.symm.trans (on_volume Space.repr_zero)
  have hr := he.2.symm.trans (on_volume Space.repr_zero)
  filter_upwards [hl,hr] with x hx hx'
  exact (WithLp.equiv 2 (ℝ × X)).injective (Prod.ext hx hx')

end Curvature.Extension.Classical.Low
