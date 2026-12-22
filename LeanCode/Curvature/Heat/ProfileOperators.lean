import Curvature.Heat.ProfileOperators.Symbol
import Curvature.Initial.TensorBlocks.Complex

/-!
# Compact heat profiles as continuous multipliers

Lemma 22.23 (`st:heat-b:profile-operators`). The calculus commutes
with the Bochner integral of the symbol. Evaluating the resulting
operator and restricting to the real form use the original heat
integrals on vectors. The same proof applies to sections and covectors.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace Curvature.Heat

open Profile (symbol band)
open Initial.TensorBlocks (integralOp)
attribute [local instance] InnerProductSpace.complexToReal

namespace ClosedForm

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (F : ClosedForm H V) {ρ n : ℝ → ℝ} {N : ℕ}

theorem profile_eq (h : Profile ρ) (j : ℤ) :
    integralOp F ρ j = F.op (symbol ρ j) := by
  have he := (F.resolvent_positiveContraction.integral_calculus
    (Profile.kernel_integrable h j)).2.1
  change (∫ s in Time, F.op (Profile.kernel ρ j s)) = F.op (symbol ρ j) at he
  simp only [Profile.kernel,map_smul] at he
  exact he

theorem profile_apply (h : Profile ρ) (j : ℤ) (x : H) :
    F.op (symbol ρ j) x = ∫ s in Time, Profile.dilate ρ j s • F.heat s x := by
  rw [← F.profile_eq h]
  exact (Initial.TensorBlocks.integral_apply F h j x).2

theorem profile_selfAdjoint (h : Profile ρ) (j : ℤ) : IsSelfAdjoint (integralOp F ρ j) := by
  rw [F.profile_eq h]
  exact F.op_selfAdjoint _

theorem profile_comm (h : Profile ρ) (j : ℤ) (g : Symbol) :
    integralOp F ρ j * F.op g = F.op g * integralOp F ρ j := by
  rw [F.profile_eq h]
  exact F.op_mul_comm _ _

theorem low_high (h : Moments N n) (j : ℤ) :
    integralOp F n j = F.op (symbol n j) ∧
    integralOp F (band n) j = F.op (symbol (band n) j) :=
  ⟨F.profile_eq h.profile j,F.profile_eq (Profile.band_profile h) j⟩

namespace Conjugation
variable {F} (A : F.Conjugation)

theorem profile_eq (h : Profile ρ) (j : ℤ) :
    A.flow.heatIntegral ρ j = A.op (symbol ρ j) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [A.op_apply,← F.profile_eq h]
  exact Initial.TensorBlocks.restrict A h j x

theorem profile_apply (h : Profile ρ) (j : ℤ) (x : A.ambient.fixed) :
    A.op (symbol ρ j) x = ∫ s in Time, Profile.dilate ρ j s • A.heat s x := by
  rw [← A.profile_eq h]
  exact (A.flow.heatIntegral_apply h j x).2

theorem profile_selfAdjoint (h : Profile ρ) (j : ℤ) :
    IsSelfAdjoint (A.flow.heatIntegral ρ j) := by
  rw [A.profile_eq h]
  exact A.op_selfAdjoint _

theorem profile_comm (h : Profile ρ) (j : ℤ) (g : Symbol) :
    A.flow.heatIntegral ρ j * A.op g = A.op g * A.flow.heatIntegral ρ j := by
  rw [A.profile_eq h]
  exact A.op_mul_comm _ _

theorem low_high (h : Moments N n) (j : ℤ) :
    A.flow.Q n j = A.op (symbol n j) ∧ A.flow.P n j = A.op (symbol (band n) j) :=
  ⟨A.profile_eq h.profile j,A.profile_eq (Profile.band_profile h) j⟩

/-- Identification in the complex Hilbert space and on its fixed real subspace. -/
def Represents (ρ : ℝ → ℝ) (j : ℤ) : Prop :=
  integralOp F ρ j = F.op (symbol ρ j) ∧ A.flow.heatIntegral ρ j = A.op (symbol ρ j)

theorem represents (h : Profile ρ) (j : ℤ) : A.Represents ρ j :=
  ⟨F.profile_eq h j,A.profile_eq h j⟩

end Conjugation
end ClosedForm

set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

open Plane

/-- Both choices of bundle use precisely the same continuous symbol. -/
theorem Profile.on_bundles {ρ : ℝ → ℝ} (h : Profile ρ)
    (B : BundleData) {c : ℝ} (g : Comparable c) (j : ℤ) :
    (B.realForm g).Represents ρ j ∧ (B.realForm₁ g).Represents ρ j :=
  ⟨(B.realForm g).represents h j,(B.realForm₁ g).represents h j⟩

end Curvature.Heat
