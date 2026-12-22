import Curvature.Initial.LapseBridge.Action
import Curvature.Initial.LapseCoefficients
import Curvature.Initial.IncomingMultipliers
import Curvature.Initial.IncomingCoefficients

/-!
# Graph formula for the second normal derivative of the lapse

Step 5 of `st:fd069-2:differentiated`. The pullback identity
holds on both time caps and uses the original trial jets.
-/

open Filter MeasureTheory Set Manifold
open scoped Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NormalLapseRecovery
open Parabolic.Graph (Field Label Ambient Plane Φ speed)
open Continuity (times box region dV bulk leafSup Na)
open SpatialBounds (DqLength)
open Local (rotate)
open RicciCoordinates (Mat)
open Sobolev (axis Hs)
open ForcedStrip.Norms (Horizontal Represents size finite_iff lower_le size_zero)
open NormalLapseEstimate (Nq)
open LapseBridge (p q β a)
open BranchEnergy (energy top mixed spatial level embed Regular Lift)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

def factor (C : ℝ) :=
  IncomingMultipliers.cost (Incoming.constant C) (IncomingCoefficients.constant C)

theorem factor_one (C : ℝ) : 1 ≤ factor C := IncomingMultipliers.cost_one ..

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "U'" => Function.curry (Nq c' g' f' dt')

def drift (s : ℝ) (y : Plane) := ∑ i, β H i s y * spatial i (p H s) y

theorem jet : BranchEnergy.TimeJet b (p H) (q H) :=
  LapseBridge.time_jet H (LapseBridge.smooth_p H)

theorem smooth_q : BranchEnergy.Smooth b (q H) :=
  LapseBridge.smooth_slices H (LapseBridge.smooth_q H)

theorem smooth_drift : BranchEnergy.Smooth b (drift H) := by
  intro t ht
  have hp := LapseBridge.slice_smooth H (LapseBridge.smooth_p H) (LapseBridge.before H ht)
  exact ContDiff.sum fun i _ =>
    (LapseBridge.slice_smooth H (LapseBridge.smooth_β H i) (LapseBridge.before H ht)).mul
      (BranchEnergy.smooth_spatial i hp)

theorem smooth_inv : BranchEnergy.Smooth b (fun s y => (a H s y)⁻¹) :=
  fun _ hs => (LapseBridge.slice_smooth H (LapseBridge.smooth_a H)
    (LapseBridge.before H hs)).inv fun _ => (LapseBridge.a_pos H (LapseBridge.before H hs) _).ne'

theorem pullback {s : ℝ} (hs : s ∈ times b) (y : Plane) :
    Nq c' g' f' dt' (s,y) = (a H s y)⁻¹ * (q H s y + drift H s y) := by
  let V := GraphExtension.Na (LapseBridge.c H) g' (LapseBridge.f H)
  have he : EqOn (speed (LapseBridge.f H)) dt' (box b) :=
    fun w hw => LapseCoefficients.speed_eq H hw.1 w.2
  have ht := LapseBridge.normal_action H V (LapseBridge.chart H).smooth_Na
    (LapseBridge.before H hs) y
  have hn : (LapseBridge.N H (LapseBridge.X H s y) : Ambient) =
      Parabolic.Graph.normal g' f' (s,y) := by
    rw [LapseBridge.normal_eq H (LapseBridge.before H hs),Parabolic.Graph.normal,
      LapseBridge.f,GraphExtension.Phi_at hs.1,GraphExtension.slope_at hs.1]
    rfl
  change _ = _ * (LapseBridge.time (fun t z => V (LapseBridge.X H t z)) s y +
    ∑ i, β H i s y * spatial i (fun z => V (LapseBridge.X H s z)) y)
  rw [← ht,inv_mul_cancel_left₀ (LapseBridge.a_pos H (LapseBridge.before H hs) y).ne']
  unfold LocalLevels.normalAction Curvature.act
  rw [mvfderiv,mfderiv_eq_fderiv]
  change _ = fderiv ℝ V (LapseBridge.X H s y) (LapseBridge.N H (LapseBridge.X H s y))
  rw [hn,LapseBridge.X_eq H hs]
  exact LapseRecovery.derivative_q (LapseBridge.chart H) H.prefix he
    (show (s,y) ∈ box b from ⟨hs,trivial⟩) _

variable (hs : d^2 * ε ≤ 1)
include H hs

theorem coefficients : IncomingMultipliers.Result b d ε g' f' dt' (factor C) :=
  IncomingMultipliers.from_inputs H hs (Incoming.estimates H hs) (IncomingCoefficients.estimates H hs)

theorem beta_le {s : ℝ} (ht : s ∈ times b) (i : Fin 2) (y : Plane) :
    |β H i s y| ≤ factor C := by
  rw [β,LapseCoefficients.lapse_eq H ht,Parabolic.Graph.normal,LapseBridge.f,
    GraphExtension.Phi_at ht.1,GraphExtension.slope_at ht.1]
  exact ((coefficients H hs).B s ht i).sup y |>.trans
    (mul_le_of_le_one_right (zero_le_one.trans (factor_one C)) hs)

theorem inverse {s : ℝ} (ht : s ∈ times b) :
    IncomingMultipliers.Bound (fun y => (a H s y)⁻¹) (factor C) (factor C * (d^2 * ε)) := by
  simp_rw [LapseCoefficients.lapse_eq H ht]
  exact (coefficients H hs).lapse_inv s ht

end Curvature.Initial.NormalLapseRecovery
