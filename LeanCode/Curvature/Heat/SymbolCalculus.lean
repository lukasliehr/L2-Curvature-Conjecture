import Curvature.Heat.SymbolCalculus.Restriction

/-!
# Heat operators on the original and fixed Hilbert spaces

For `st:heat-b:setting` and `st:heat-b:calculus` (b) apply the
symbol estimates with both choices of scalar field. At the
initial time the operator is the identity by the unital law.
-/

open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ComplexOrder
noncomputable section

namespace Curvature.Heat

attribute [local instance] InnerProductSpace.complexToReal


namespace ClosedForm
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (F : ClosedForm H V) {s t : ℝ}

def heat (t : ℝ) : H →L[ℂ] H := F.op (Symbol.heat t)

@[simp] theorem heat_zero : F.heat 0 = 1 := by rw [heat,Symbol.heat_zero,map_one]

theorem heat_selfAdjoint (t : ℝ) : IsSelfAdjoint (F.heat t) := F.op_selfAdjoint _

theorem heat_nonneg (t : ℝ) (x : H) : 0 ≤ ⟪x,F.heat t x⟫_ℂ :=
  F.op_nonneg (Symbol.heat_nonneg _) x

theorem norm_heat_le (t : ℝ) : ‖F.heat t‖ ≤ 1 :=
  (F.norm_op_le _).trans (Symbol.norm_heat_le t)

theorem heat_mul (hs : 0 ≤ s) (ht : 0 ≤ t) : F.heat s * F.heat t = F.heat (s+t) := by
  rw [heat,heat,heat,← map_mul,Symbol.heat_mul hs ht]

theorem heat_sub_le (hs : 0 < s) (hst : s ≤ t) :
    ‖F.heat s - F.heat t‖ ≤ (t-s)/s := by
  rw [heat,heat,← map_sub]
  exact (F.norm_op_le _).trans (Symbol.heat_sub_le hs hst)

theorem continuousAt_heat (ht : 0 < t) : ContinuousAt F.heat t :=
  F.op_continuous.continuousAt.comp (Symbol.continuousAt_heat ht)

namespace Conjugation
variable {F} (A : Conjugation F)

def heat (t : ℝ) : A.ambient.fixed →L[ℝ] A.ambient.fixed := A.op (Symbol.heat t)

@[simp] theorem heat_apply (t : ℝ) (x : A.ambient.fixed) : (A.heat t x : H) = F.heat t x := rfl

@[simp] theorem heat_zero : A.heat 0 = 1 := by rw [heat,Symbol.heat_zero,map_one]

theorem heat_selfAdjoint (t : ℝ) : IsSelfAdjoint (A.heat t) := A.op_selfAdjoint _

theorem heat_nonneg (t : ℝ) (x : A.ambient.fixed) : 0 ≤ ⟪x,A.heat t x⟫_ℝ :=
  A.op_nonneg (Symbol.heat_nonneg _) x

theorem norm_heat_le (t : ℝ) : ‖A.heat t‖ ≤ 1 :=
  (A.norm_op_le _).trans (Symbol.norm_heat_le t)

theorem heat_mul (hs : 0 ≤ s) (ht : 0 ≤ t) : A.heat s * A.heat t = A.heat (s+t) := by
  rw [heat,heat,heat,← map_mul,Symbol.heat_mul hs ht]

theorem heat_sub_le (hs : 0 < s) (hst : s ≤ t) :
    ‖A.heat s - A.heat t‖ ≤ (t-s)/s := by
  rw [heat,heat,← map_sub]
  exact (A.norm_op_le _).trans (Symbol.heat_sub_le hs hst)

theorem continuousAt_heat (ht : 0 < t) : ContinuousAt A.heat t :=
  A.op_continuous.continuousAt.comp (Symbol.continuousAt_heat ht)

end Conjugation
end ClosedForm
end Curvature.Heat
