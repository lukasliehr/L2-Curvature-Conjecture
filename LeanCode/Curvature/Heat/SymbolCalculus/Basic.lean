import Curvature.Heat.Setting.Real
import Curvature.Heat.Setting.Symbols

/-!
# Bounded calculus in the half-line variable

For `st:heat-b:calculus` (a), the unital real algebra homomorphisms
carry all the algebra laws. The order and adjoint identities on the
fixed space follow by testing on its vectors.
-/

open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ComplexOrder
noncomputable section

namespace Curvature.Heat

attribute [local instance] InnerProductSpace.complexToReal


namespace ClosedForm
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (F : ClosedForm H V)

theorem op_selfAdjoint (g : Symbol) : IsSelfAdjoint (F.op g) :=
  F.resolvent_positiveContraction.calculus_selfAdjoint g

theorem norm_op_le (g : Symbol) : ‖F.op g‖ ≤ ‖g‖ :=
  F.resolvent_positiveContraction.norm_calculus_le g

theorem op_nonneg {g : Symbol} (hg : 0 ≤ g) (x : H) :
    0 ≤ ⟪x,F.op g x⟫_ℂ :=
  F.resolvent_positiveContraction.inner_calculus_nonneg hg x

theorem op_mono {g h : Symbol} (hg : g ≤ h) (x : H) :
    ⟪x,F.op g x⟫_ℂ ≤ ⟪x,F.op h x⟫_ℂ :=
  F.resolvent_positiveContraction.inner_calculus_mono hg x

theorem op_mul_comm (g h : Symbol) : F.op g * F.op h = F.op h * F.op g := by
  rw [← map_mul,← map_mul,mul_comm g h]

theorem inner_op_sq (g : Symbol) (x : H) :
    ⟪x,F.op (g*g) x⟫_ℂ = (↑(‖F.op g x‖ ^ 2) : ℂ) :=
  F.resolvent_positiveContraction.inner_calculus_sq g x

namespace Conjugation
variable {F} (A : Conjugation F)

theorem op_selfAdjoint (g : Symbol) : IsSelfAdjoint (A.op g) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪A.op g x,y⟫_ℝ = ⟪x,A.op g y⟫_ℝ
  apply Complex.ofReal_injective
  rw [← A.ambient.fixed_inner,← A.ambient.fixed_inner,A.op_apply,A.op_apply]
  exact (F.op_selfAdjoint g).isSymmetric x y

theorem norm_op_le_complex (g : Symbol) : ‖A.op g‖ ≤ ‖F.op g‖ :=
  (A.op g).opNorm_le_bound (norm_nonneg _) fun x => (F.op g).le_opNorm x

theorem norm_op_le (g : Symbol) : ‖A.op g‖ ≤ ‖g‖ :=
  (A.norm_op_le_complex g).trans (F.norm_op_le g)

theorem op_continuous : Continuous A.op := by
  have hh : LipschitzWith 1 A.op := by
    refine LipschitzWith.of_dist_le_mul fun g h => ?_
    rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
    exact A.norm_op_le _
  exact hh.continuous

theorem op_nonneg {g : Symbol} (hg : 0 ≤ g) (x : A.ambient.fixed) :
    0 ≤ ⟪x,A.op g x⟫_ℝ := by
  rw [← Complex.zero_le_real,← A.ambient.fixed_inner,A.op_apply]
  exact F.op_nonneg hg x

theorem op_mono {g h : Symbol} (hg : g ≤ h) (x : A.ambient.fixed) :
    ⟪x,A.op g x⟫_ℝ ≤ ⟪x,A.op h x⟫_ℝ := by
  rw [← Complex.real_le_real,← A.ambient.fixed_inner,← A.ambient.fixed_inner,
    A.op_apply,A.op_apply]
  exact F.op_mono hg x

theorem op_mul_comm (g h : Symbol) : A.op g * A.op h = A.op h * A.op g := by
  rw [← map_mul,← map_mul,mul_comm g h]

theorem inner_op_sq (g : Symbol) (x : A.ambient.fixed) :
    ⟪x,A.op (g*g) x⟫_ℝ = ‖A.op g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← A.ambient.fixed_inner,A.op_apply]
  exact F.inner_op_sq g x

end Conjugation
end ClosedForm
end Curvature.Heat
