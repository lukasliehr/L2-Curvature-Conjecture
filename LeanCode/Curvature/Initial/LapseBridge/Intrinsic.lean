import Curvature.Initial.LapseBridge.Divergence
import Curvature.Initial.LapseBridge.Mean
import Curvature.Initial.LapseBridge.Compact

/-!
# The scalar equation before expanding the density derivatives

All horizontal contractions here use the inverse induced metric.
The normal action multiplied by the lapse is the time derivative
plus the graph drift, while both divergences use the area density.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ContDiff Topology Real InnerProductSpace Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.LapseBridge
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed slope strip labels)
open RicciCoordinates (Mat form)
open Continuity (times box Incoming)
open Local (rotate)
open BranchEnergy (Scalar spatial)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

local notation "D" => levels H

def principal (i : Fin 2) : Scalar :=
  fun s y => ∑ j, A H i j s y * spatial j (p H s) y

def raised (i : Fin 2) : Scalar :=
  fun s y => ∑ j, A H i j s y * J H j s y

def divergence (Y : Fin 2 → Scalar) : Scalar :=
  fun s y => ∑ i, spatial i (fun z => ρ H s z * Y i s z) y

theorem measures : GraphMeasures.Data b (g H) (f H) (speed (f H)) := by
  have hm := H.toNormalizedPrefix.measures
  refine ⟨H.interval.1,H.interval.2,hm.metric,hm.definite,hm.bounds,
    (chart H).rising.smooth.mono (chart H).subset,?_,
    fun _ hw => (chart H).rising.positive _ ((chart H).subset hw),
    (chart H).slope_le,?_⟩
  · intro t ht y
    exact ((chart H).rising.time.derivative t (before H ht) y).mono (fun _ hz => before H hz)
  rintro ⟨s,y⟩ hw
  change a H s y ∈ Icc (3/4:ℝ) (5/4)
  rw [a_eq H hw.1]
  exact H.lapse _ hw

variable {s : ℝ} (hs : s ∈ times b) (y : Plane)

theorem pull_q {s : ℝ} (hs : s < c H) (z : Plane) :
    LocalLevels.q (ambient H) (phase H) (X H s z) = p H s z :=
  q_eq H _ (mem H hs z)

include hs

theorem action_q :
    a H s y * LocalLevels.normalAction (ambient H) (phase H)
      (LocalLevels.q (ambient H) (phase H)) (X H s y) =
      q H s y + ∑ i, β H i s y * spatial i (p H s) y := by
  rw [normal_action H _ (D).smooth_q.contDiffOn (before H hs)]
  have he : (fun t => LocalLevels.q (ambient H) (phase H) (X H t y)) =ᶠ[𝓝 s]
      fun t => p H t y :=
    (gt_mem_nhds (before H hs)).mono fun _ ht => pull_q H ht y
  have hz : (fun z => LocalLevels.q (ambient H) (phase H) (X H s z)) = p H s :=
    funext (pull_q H (before H hs))
  rw [hz]
  exact congrArg (· + _) he.deriv_eq

theorem laplace_q :
    ρ H s y * (D).leafLaplace s (LocalLevels.q (ambient H) (phase H)) (leaf H (before H hs) y) =
      divergence H (principal H) s y := by
  have he := HeatRecovery.leaf_laplace (chart H).rising (smoothData H)
    (before H hs) (D).smooth_q y
  have hz : (fun z => LocalLevels.q (ambient H) (phase H) (Φ (f H) (s,z))) = p H s :=
    funext (pull_q H (before H hs))
  change (D).leafLaplace s (LocalLevels.q (ambient H) (phase H)) (leaf H (before H hs) y) =
    Chart.scalarLaplace (HeatRecovery.γ (g H) (f H) s)
      (fun z => LocalLevels.q (ambient H) (phase H) (Φ (f H) (s,z))) y at he
  rw [he,hz]
  exact StripParabolic.volume_laplace (measures H) (data_p H) hs y

theorem divergence_H :
    letI := ((D).embedded s).charted
    ρ H s y * (D).divForm s ((D).H (tensor H) s) (leaf H (before H hs) y) =
      divergence H (raised H) s y := by
  letI := ((D).embedded s).charted
  rw [(D).div_H,mul_neg,div_eta H _ (D).smooth_normal (before H hs)]
  have he (i) : (fun z => ρ H s z * raised H i s z) =
      -(fun z => ρ H s z * ∑ j, A H i j s z *
        T H (X H s z) (Xj H j s z) (N H (X H s z))) := by
    funext z
    rw [Pi.neg_apply,raised,← mul_neg,← Finset.sum_neg_distrib]
    apply congrArg (ρ H s z * ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [J,mul_neg]
    exact congrArg (fun w : ℝ => -(A H i j s z * w)) (T_symm H _ (mem H (before H hs) z) _ _)
  rw [divergence,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,spatial,spatial,fderiv_neg,neg_apply]

theorem intrinsic :
    q H s y + (∑ i, β H i s y * spatial i (p H s) y) =
      (ρ H s y)⁻¹ * divergence H (principal H) s y +
      a H s y * ((ρ H s y)⁻¹ * divergence H (raised H) s y) +
      a H s y * (h₁ H s y + FD H s y) := by
  letI := ((D).embedded s).charted
  have he := (D).normal_lapse_equation (tensor H) (k_regular H) (k_symm H)
    (phase_relation H) s (leaf H (before H hs) y)
  rw [LocalLevels.Data.phaseOperator] at he
  have ha := a_pos H (before H hs) y
  have hr := ρ_pos H s y
  rw [← action_q H hs y,← laplace_q H hs y,← divergence_H H hs y,
    inv_mul_cancel_left₀ hr.ne',inv_mul_cancel_left₀ hr.ne']
  change _ - (LocalLevels.lapse (ambient H) (phase H) (X H s y))⁻¹ * _ =
    _ + h₁ H s y + FD H s y at he
  rw [lapse_eq H (before H hs)] at he
  rw [show LocalLevels.normalAction (ambient H) (phase H) (LocalLevels.q (ambient H) (phase H))
    (X H s y) = _ from sub_eq_iff_eq_add.mp he]
  rw [mul_add,mul_inv_cancel_left₀ ha.ne']
  ring

end Curvature.Initial.LapseBridge
