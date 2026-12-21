import Curvature.Heat.Profile

/-!
# Complex heat integrals and real restrictions

Integrate in the space of bounded complex-linear maps. The restriction
to the fixed space is precisely the real integral used by `Heat.Flow`.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace Curvature.Initial.TensorBlocks
open Heat Heat.Profile
attribute [local instance] InnerProductSpace.complexToReal

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (F : ClosedForm H V) {ρ n : ℝ → ℝ}

def integralOp (ρ : ℝ → ℝ) (j : ℤ) : H →L[ℂ] H :=
  ∫ s in Time, dilate ρ j s • F.heat s

theorem integrable (h : Profile ρ) (j : ℤ) :
    IntegrableOn (fun s => dilate ρ j s • F.heat s) Time := by
  have hc : Continuous (dilate ρ j) :=
    continuous_const.mul (h.smooth.continuous.comp (continuous_const.mul continuous_id))
  have hs : ContinuousOn F.heat Time := fun s hp =>
    (F.continuousAt_heat hp).continuousWithinAt
  refine (h.dilation j).1.abs.mono'
    ((hc.continuousOn.smul hs).aestronglyMeasurable measurableSet_Ioi) (.of_forall fun s => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (F.norm_heat_le _)

theorem integral_apply (h : Profile ρ) (j : ℤ) (x : H) :
    IntegrableOn (fun s => dilate ρ j s • F.heat s x) Time ∧
    integralOp F ρ j x = ∫ s in Time, dilate ρ j s • F.heat s x := by
  have hi := integrable F h j
  exact ⟨(ContinuousLinearMap.apply ℂ H x).integrable_comp hi,
    ContinuousLinearMap.integral_apply hi x⟩

theorem difference (h : Moments 64 n) (j : ℤ) :
    integralOp F (band n) j = integralOp F n j - integralOp F n (j-1) := by
  unfold integralOp
  rw [← integral_sub (integrable F h.profile j) (integrable F h.profile (j-1))]
  apply integral_congr_ae
  filter_upwards with s
  simp only [Profile.difference,sub_smul]

variable {F} (A : F.Conjugation)

theorem restrict (h : Profile ρ) (j : ℤ) (x : A.ambient.fixed) :
    (A.flow.heatIntegral ρ j x : H) = integralOp F ρ j x := by
  obtain ⟨hi,he⟩ := A.flow.heatIntegral_apply h j x
  rw [he,(integral_apply F h j x).2]
  exact (A.ambient.fixed.subtypeL.integral_comp_comm hi).symm

end Curvature.Initial.TensorBlocks
