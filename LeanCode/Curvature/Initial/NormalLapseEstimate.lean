import Curvature.Initial.NormalLapseEstimate.Absorb

/-!
# The normal lapse estimate on trial prefixes

Lemma 55.3 (`st:fd069-2:differentiated`). All six terms use the
same lapse and phase, including the two restrictions at the caps.
Only the prepared bound and the defect constant enter the two
uniform constants.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NormalLapseEstimate
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength ricciLength Na)
open SpatialBounds (vLength DqLength D2aLength thetaSize partialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] Defect


variable {C CD ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "k'" => rotate Q k₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

theorem estimate (hCD : 1 ≤ CD) (hD : Defect b ε (rotate Q g₀) (rotate Q k₀) u.solution.f CD)
    (hs : d^2 * ε ≤ threshold C CD) :
    Result b c' d ε g' f' dt' (constant C CD) := by
  refine ⟨?_,NormalLapseRecovery.mem H⟩
  have he := NormalLapseRecovery.recover H (hs.trans (threshold_le C CD))
  rw [← energy_real H,← ENNReal.ofReal_mul (zero_le_one.trans (NormalLapseRecovery.one C))] at he
  refine he.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (absorbed H hCD hD hs)
    (zero_le_one.trans (NormalLapseRecovery.one C))).trans_eq ?_
  unfold constant
  ring

theorem uniform (C₀ CD : ℝ) (_h : 1 ≤ C₀) (hCD : 1 ≤ CD) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ τ ∈ Ioc (0:ℝ) 1, ∀ {ε b d : ℝ} {g k : Field} {Q : Mat 3} {S : WithTop ℝ}
      {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
      (h : TrialPrefix C₀ ε g k Q u b d), d^2 * ε ≤ τ →
      Defect b ε (rotate Q g) (rotate Q k) u.solution.f CD →
        Result b h.prefix.cap d ε (rotate Q g) u.solution.f u.solution.dt B :=
  ⟨constant C₀ CD,constant_one C₀ hCD,threshold C₀ CD,
    ⟨threshold_pos C₀ hCD,threshold_le C₀ CD⟩,fun h hs hD => estimate h hCD hD hs⟩

end Curvature.Initial.NormalLapseEstimate
