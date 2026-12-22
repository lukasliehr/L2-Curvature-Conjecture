import Curvature.Initial.LapseBridge.Action
import Curvature.Initial.HeatRecovery.Regularity

/-!
# Weighted jets for the pullback of Na and the elliptic flux

Restriction of the ambient derivative and the time jet always
use the same graph extension.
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

open GraphExtension.Decay (Fast)
open MeasurableScale (Data jet)
open StripParabolic (Bounded Asymptotic)

theorem a_eq {s : ℝ} (hs : s ∈ times b) (y : Plane) :
    a H s y = Continuity.a (g H) u.solution.f u.solution.dt (s,y) := by
  have he := (geometry H).agreement.lapse (s,y) ⟨hs,trivial⟩
  rw [← GraphExtension.Phi_at hs.1,(chart H).lapse_value
    (show (s,y) ∈ domain H from ⟨before H hs,trivial⟩)] at he
  exact he

theorem data_p : Data b (Function.uncurry (p H)) :=
  HeatRecovery.data_of_fast (by linarith [H.interval.1]) H.interval.2
    (chart H).rising.open_strip (chart H).subset (smooth_p H) (chart H).Na_fast

theorem regular_p : BranchEnergy.Regular b (p H) := BranchEnergy.Regular.of_decay (data_p H)

theorem data_q : Data b (Function.uncurry (q H)) := by
  refine StripParabolic.equivalent (StripParabolic.differentiate (data_p H) [none]) ?_
  rintro ⟨s,y⟩ hs
  have hu := uniqueDiffOn_Icc (data_p H).lower s hs.1
  exact hu.eq_deriv _ (time_jet H (smooth_p H) s hs.1 y)
    ((data_p H).slice_time [] hs.1 y)

theorem bounded_inverse :
    Bounded b (fun w : Label => (a H w.1 w.2)⁻¹) :=
  StripParabolic.bounded_congr (StripParabolic.jets (geometry H)).lapse fun w hw =>
    congrArg Inv.inv (a_eq H hw.1 w.2)

theorem bounded_β (i : Fin 2) : Bounded b (Function.uncurry (β H i)) := by
  let L := (EuclideanSpace.proj (𝕜 := ℝ) i).comp Graph.horizontal
  have ha : Fast b (Function.uncurry (a H)) 1 :=
    (chart H).on_open (chart H).lapse_fast (fun _ hw => ((chart H).lapse_value hw).symm)
  have hn := (chart H).normal_fast.linear L
  refine StripParabolic.fast_bounded (data_p H).lower (chart H).rising.open_strip
    (chart H).subset (smooth_β H i) ((chart H).on_open (ha.mul hn) ?_)
  intro w hw
  change _ = _ * L (GraphExtension.normal _ _ _ (Φ _ w))
  rw [(chart H).normal_value hw]
  rfl

theorem bounded_K (i j : Fin 2) : Bounded b (Function.uncurry (K H i j)) := by
  obtain ⟨x,hx⟩ := StripParabolic.Chart.inverse (chart H) i j
  exact StripParabolic.Chart.bounded (chart H) (hx.sub
    (show Asymptotic b (domain H) (fun _ => (1:Mat 2) i j) ((1:Mat 2) i j) from
      ⟨contDiffOn_const,Fast.const _⟩))

theorem data_flux (i : Fin 2) :
    Data b (Function.uncurry (BranchEnergy.flux (K H) (p H) i)) :=
  StripParabolic.two (a := fun j => Function.uncurry (K H i j) *
    StripParabolic.space j (Function.uncurry (p H)))
      fun j => StripParabolic.mul (bounded_K H i j) (StripParabolic.space_data (data_p H) j)

theorem regular_flux (i : Fin 2) :
    BranchEnergy.Regular b (BranchEnergy.flux (K H) (p H) i) :=
  BranchEnergy.Regular.of_decay (data_flux H i)

end Curvature.Initial.LapseBridge
