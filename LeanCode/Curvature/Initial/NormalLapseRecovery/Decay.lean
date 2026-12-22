import Curvature.Initial.NormalLapseRecovery.Formula
import Curvature.Initial.LapseBridge.Decay

/-!
# Endpoint jets and square-integrable restrictions

Use the graph identity on the closed slab. Its factors have
bounded jets or inverse-square decay, so the mixed jets of the
normal derivative retain inverse-square decay.
-/

open Filter MeasureTheory Set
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

open MeasurableScale (Data)

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "U'" => Function.curry (Nq c' g' f' dt')

theorem data_drift : Data b (Function.uncurry (drift H)) :=
  StripParabolic.two (a := fun i => Function.uncurry (β H i) *
    StripParabolic.space i (Function.uncurry (p H))) fun i =>
      StripParabolic.mul (LapseBridge.bounded_β H i)
        (StripParabolic.space_data (LapseBridge.data_p H) i)

theorem data_Nq : Data b (Nq c' g' f' dt') := by
  refine StripParabolic.equivalent (StripParabolic.mul (LapseBridge.bounded_inverse H)
    (StripParabolic.add (LapseBridge.data_q H) (data_drift H))) ?_
  rintro ⟨s,y⟩ hs
  exact pullback H hs.1 y

theorem data_Na : Data b (Na c' g' f' dt') :=
  StripParabolic.equivalent (LapseBridge.data_p H) fun z hz => (LapseBridge.p_eq H hz.1 z.2).symm

include H in
theorem area_mem (s : ℝ) (hs : s ∈ times b) {F : Label → ℝ} (hF : Data b F) :
    MemLp (fun y => F (s,y)) 2 (Continuity.area g' f' s) := by
  refine ⟨(hF.slice_smooth [] hs).continuous.aestronglyMeasurable,?_⟩
  exact (FirstOrder.leaf_upper H.measures hs (by norm_num : (1:ℝ≥0∞) ≤ 2) _).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (hF.slice_mem [] hs).2)

theorem mem (s : ℝ) (hs : s ∈ times b) :
    MemLp (fun y => Na c' g' f' dt' (s,y)) 2 (Continuity.area g' f' s) ∧
    MemLp (fun y => Nq c' g' f' dt' (s,y)) 2 (Continuity.area g' f' s) :=
  ⟨area_mem H s hs (data_Na H),area_mem H s hs (data_Nq H)⟩

end Curvature.Initial.NormalLapseRecovery
