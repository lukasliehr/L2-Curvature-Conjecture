import Curvature.Registration.Prefix.Induction.Terminal.Hierarchy
import Curvature.Registration.Prefix.JetEnergy.Derivative

/-!
# Terminal values in the physical prefix induction

Step 3 of st:fd195-2:induction. The factor depends on the uniform
energy constant, the family constants and j only. The estimate
holds on the given terminal fibre even before any summability
assumption on the right side.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Extension.Classical (Choices Setup)
open Harmonic (X)
open Sequence (ellTwo)
attribute [local instance] Temporal.Space.leaf_countable

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀}

namespace Prefix.Jets

def terminalFactor (F : FamilyConstants) (ME : ℝ) (j : ℕ) :=
  ((j:ℝ)+1) * max 1 (sliceFactor F ME + derivativeFactor F ME j).toReal

theorem terminalFactor_ge (F : FamilyConstants) (ME : ℝ) (j : ℕ) :
    1 ≤ terminalFactor F ME j :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) (le_max_left _ _)

theorem terminalFactor_bound (F : FamilyConstants) (ME : ℝ) (j : ℕ) :
    (j+1 : ℝ≥0∞) * (sliceFactor F ME + derivativeFactor F ME j) ≤
      ENNReal.ofReal (terminalFactor F ME j) := by
  let V := sliceFactor F ME + derivativeFactor F ME j
  have hv : V < ⊤ := ENNReal.add_lt_top.mpr
    ⟨sliceFactor_lt_top _ _,derivativeFactor_lt_top _ _ _⟩
  rw [terminalFactor,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one]
  exact mul_le_mul_right ((ENNReal.ofReal_toReal hv.ne).symm.trans_le
    (ENNReal.ofReal_le_ofReal (le_max_right _ _))) _

namespace Setting

variable {A : NormalizedInput s cStar Cext M η} {ι : Type*}
    {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting A P j ηE ME)

include h in
theorem terminal_bound :
    W.jetSize j W.b ≤ ENNReal.ofReal (terminalFactor F ME j) *
      ellTwo (fun i => (P.I i).totalY j) := by
  refine (h.terminal_sum (B := derivativeFactor F ME j) ?_).trans
    (mul_le_mul_left (terminalFactor_bound F ME j) _)
  intro i q hq
  have ht : (0 : ℝ) ∈ (P.I i).cut.J :=
    right_mem_Icc.mpr (neg_nonpos.mpr (P.I i).G.length.1.le)
  exact h.slice i hq 0 ht

end Setting
end Prefix.Jets
end Curvature.Registration
