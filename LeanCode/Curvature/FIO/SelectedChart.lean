import Curvature.FIO.SelectedChart.Mixed
import Curvature.FIO.SelectedChart.Cutoff
import Curvature.FIO.Branch.Integral

/-!
# Cutoff hypotheses for the selected signed phases

Lemma `st:fd028-2:chart`. The branch uses exactly the cutoff fixed
before the input and both signed phases of that input. Its uncut
operator is the scalar assembly operator on all bounded frequencies.
-/

open Filter Set Manifold Metric
open scoped ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.SelectedChart
open Angular (Sphere planeAt)
open Initial.PacketInput (Input Parameters)
open Initial.Bounds (Φ)
open Initial.Differentiate (unit unit_apply)
open Initial.Inversion (p)
open Optical.NormalData (plus minus)
open Branch (Sign homogeneous deviation mixed)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


variable {P : Parameters} {ε : ℝ} (D : Input P ε) (χ : Cutoff)
    (h : ε ≤ threshold P χ)

include h in
theorem weighted_profile :
    (1 + Branch.cutoffNorm χ.ρ) * Branch.profileNorm (p D.u) ≤ (2:ℝ)^(-(12:ℤ)) :=
  (mul_le_mul_of_nonneg_left (profile_le D)
    (add_nonneg zero_le_one χ.nonneg)).trans (weighted χ h)

def branch : Branch.Data where
  K := closedBall 0 (3/2)
  compact := isCompact_closedBall _ _
  p := p D.u
  smooth σ := (D.phase.signed σ).smooth
  exterior σ x hx := D.signed_exterior σ
    ((lt_of_not_ge (fun he => hx (mem_closedBall_zero_iff.mpr he))).le)
  ρ := χ.ρ
  smooth_ρ := χ.smooth
  radial := χ.radial
  range_ρ := χ.range
  low := χ.low
  high := χ.high
  small := (weighted_profile D χ h).trans_lt (by norm_num)

theorem small : (branch D χ h).κ ≤ (2:ℝ)^(-(12:ℤ)) := weighted_profile D χ h

theorem kappa_zero : (branch D χ h).κ₀ ≤ P.C * ε := profile_le D

theorem uncut (σ : Sign) (f : Initial.Bounds.D) :
    (branch D χ h).M σ ⊤ f = D.phase.M σ f :=
  (branch D χ h).M_uncut σ f

theorem chart (σ : Sign) {ξ : X} (hξ : ξ ≠ 0) :
    (branch D χ h).Y σ ⊤ ξ = Φ D.u (direction σ ξ) := by
  funext x
  have he : (branch D χ h).Φ σ ⊤ x = homogeneous (p D.u σ) x :=
    funext ((branch D χ h).Φ_top σ x)
  rw [Branch.Data.Y,he,gradient_signed D σ x hξ]
  exact (InnerProductSpace.toDual ℝ X).symm_apply_apply _

theorem regular (σ : Sign) (x : X) (w : Sphere) :
    fderiv ℝ (fun y => (branch D χ h).p σ (y,w)) x ≠ 0 :=
  (D.phase.signed σ).regular x w

theorem exterior (σ : Sign) {x : X} (hx : 3/2 ≤ ‖x‖) :
    D.g x = 1 ∧ ∀ w : Sphere, (branch D χ h).p σ (x,w) = ⟪x,w.val⟫ :=
  ⟨D.flat x hx,D.signed_exterior σ hx⟩

end Curvature.FIO.SelectedChart
