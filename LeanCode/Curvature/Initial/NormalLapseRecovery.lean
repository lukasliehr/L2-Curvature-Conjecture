import Curvature.Initial.NormalLapseRecovery.Gradient
import Curvature.Initial.NormalLapseRecovery.Normal

/-!
# Recovering the geometric estimates for the normal lapse

Step 5 of `st:fd069-2:differentiated`. The output is controlled
by the three terms of the planar energy on exactly the original
interval. The area L² assertions and the decay of all jets are
in `NormalLapseRecovery.mem` and `NormalLapseRecovery.data_Nq`.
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

def budget (C : ℝ) :=
  max 1 (max plane (1 + 1 + M C * (1 + 2*M C) + 8 + 8*plane + 32))

def constant (C : ℝ) := (budget C).toReal

theorem ofReal_constant (C : ℝ) : ENNReal.ofReal (constant C) = budget C := by
  refine ENNReal.ofReal_toReal ?_
  unfold budget plane M
  finiteness

theorem one (C : ℝ) : 1 ≤ constant C := by
  rw [← ENNReal.one_le_ofReal,ofReal_constant]
  exact le_max_left ..

theorem arithmetic (C : ℝ) (X Y Z : ℝ≥0∞) :
    X + Z + M C * (Y + 2*M C * Z) + 8*X + 8*(plane * X) + 32*Z ≤
      budget C * (X+Y+Z) := by
  let R := X+Y+Z
  have hx : X ≤ R := le_self_add.trans le_self_add
  have hy : Y ≤ R := le_add_self.trans le_self_add
  have hz : Z ≤ R := le_add_self
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hx hz)
    (mul_le_mul_right (add_le_add hy (mul_le_mul_right hz (2*M C))) (M C)))
    (mul_le_mul_right hx 8)) (mul_le_mul_right (mul_le_mul_right hx plane) 8))
    (mul_le_mul_right hz 32)).trans ?_
  have ha : 1 + 1 + M C * (1 + 2*M C) + 8 + 8*plane + 32 ≤ budget C :=
    (le_max_right ..).trans (le_max_right ..)
  refine le_trans ?_ (mul_le_mul_left ha R)
  ring_nf
  exact le_rfl

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "U'" => Function.curry (Nq c' g' f' dt')

theorem four (s : ℝ) (ht : s ∈ times b) :
    eLpNorm (p H s) 4 volume ≤ ENNReal.ofReal (constant C) * energy b (p H) (q H) := by
  rw [ofReal_constant]
  exact (four_leaf H s ht).trans (mul_le_mul' ((le_max_left ..).trans (le_max_right ..))
    (le_self_add.trans le_self_add))

theorem recover (hs : d^2 * ε ≤ 1) :
    NormalLapseEstimate.total b c' g' f' dt' ≤
      ENNReal.ofReal (constant C) * energy b (p H) (q H) := by
  have he : ∀ s ∈ times b, Function.curry (Na c' g' f' dt') s = p H s :=
    fun s ht => (funext (LapseBridge.p_eq H ht)).symm
  have ht : top b (1/2) (Function.curry (Na c' g' f' dt')) = top b (1/2) (p H) :=
    iSup_congr fun t => iSup_congr fun h => by rw [level,level,BranchEnergy.lift,BranchEnergy.lift,he t h]
  have hm : mixed b 1 (Function.curry (Na c' g' f' dt')) = mixed b 1 (p H) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    rw [level,level,BranchEnergy.lift,BranchEnergy.lift,he t h]
  rw [NormalLapseEstimate.total,ht,hm,ofReal_constant]
  exact (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (normal_mixed H hs)) (M₂ H)) (M₄ H)) (Dq_bound H)).trans (arithmetic C _ _ _)

end Curvature.Initial.NormalLapseRecovery
