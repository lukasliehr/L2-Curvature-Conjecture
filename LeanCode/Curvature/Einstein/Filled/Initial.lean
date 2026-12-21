import Curvature.Einstein.Filled.Initial.Derivative

/-!
# Initial weighted bounds for a filled datum

Part 5, Lemma 27.54 (`st:fd029-6:initial-state`). All four norms
are finite and their sum is estimated at the prescribed low order.
No integrability assumption on a higher jet is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Einstein.Filled

open Sobolev (S₃ classicalGradient)
open Weighted (MemSobolev weight)
open Iteration (size)
open CanonicalSlab (initial inputSize)
open EndWaves.Transfer (Bound)
open Datum (derivativeFactor derivativeFactor_nonneg)

def initialTotal (h k : ConstraintFields.Field) :=
  (eLpNorm (base h) 6 volume).toReal +
    (eLpNorm (weight⁻¹ • base h) 2 volume).toReal +
    (eLpNorm (weight • classicalGradient (initial h k)) 2 volume).toReal +
    size 2 (initial h k)

structure InitialControl (h k : ConstraintFields.Field) (B : ℝ) : Prop where
  decay : CanonicalSlab.Decay h
  six : MemLp (base h) 6
  two : MemLp (weight⁻¹ • base h) 2
  gradient : MemLp (weight • classicalGradient (initial h k)) 2
  state : MemSobolev ⊤ 2 (initial h k)
  bound : initialTotal h k ≤ B

variable {Λ B : ℝ} {h k : ConstraintFields.Field}

namespace InitialControl
variable (hc : InitialControl h k B)
include hc

theorem mono {C : ℝ} (hb : B ≤ C) : InitialControl h k C := { hc with bound := hc.bound.trans hb }

theorem state_bound : size 2 (initial h k) ≤ B :=
  (le_add_of_nonneg_left (add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg)).trans hc.bound

theorem gradient_bound : Bound 2 (weight • classicalGradient (initial h k)) B :=
  ⟨hc.gradient,(le_add_of_nonneg_left (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans
    ((le_add_of_nonneg_right (Iteration.size_nonneg _ _)).trans hc.bound)⟩

theorem base_bound : Bound 2 (weight⁻¹ • base h) B :=
  ⟨hc.two,(le_add_of_nonneg_left ENNReal.toReal_nonneg).trans
    ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans
      ((le_add_of_nonneg_right (Iteration.size_nonneg _ _)).trans hc.bound))⟩

end InitialControl

theorem initial_state (hΛ : 1 ≤ Λ) : ∃ C : ℝ, 0 < C ∧
    ∀ h k, Datum Λ h k → InitialControl h k (C * (1 + N h k)^2 * N h k) := by
  obtain ⟨D,hD,hd⟩ := CanonicalSlab.canonical_state hΛ (by norm_num : 2 ≤ (2:ℕ))
  obtain ⟨A,hA⟩ := gauge_bound hΛ
  have ha := derivativeFactor_nonneg hA.positive.le
  have hs := Sobolev.S₃_pos
  refine ⟨S₃ + 1 + derivativeFactor A + D,by positivity,fun h k d => ?_⟩
  obtain ⟨hm,hb⟩ := hd h k d.patch d.bounds d.gradient d.velocity
  have h₁ := d.weighted_initial hΛ hA
  refine ⟨d.decay.mem,d.base_six.mem,d.base_two.mem,h₁.mem,hm,?_⟩
  have hn := N_nonneg h k
  have hi := CanonicalSlab.inputSize_nonneg 2 h k
  have hv : N h k ≤ (1 + N h k)^2 * N h k :=
    le_mul_of_one_le_left hn (one_le_pow₀ (by linarith))
  have hd' : size 2 (initial h k) ≤ D * (1 + N h k)^2 * N h k := by
    refine hb.trans ?_
    have he := input_le h k
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right he _) _) hD.le)
      he hi (by positivity)
  have hc := add_le_add (add_le_add (add_le_add
    (d.base_six.le.trans (mul_le_mul_of_nonneg_left hv hs.le))
    (d.base_two.le.trans hv)) h₁.le) hd'
  exact hc.trans_eq (by ring)

end Curvature.Einstein.Filled
