import Curvature.ProductSlab.Representatives
import Curvature.Recovery.ArrayDual.Completion

/-!
# The gradient completion of a comparable leaf

For `st:fd171-2:measures`. On a leaf with `Λ⁻¹ ≤ g ≤ Λ` the gradient norms of the leaf and of
Euclidean space are equivalent on the tests. So the tests have the same Cauchy sequences and the
same null sequences, and the two completions are identified by one linear equivalence that fixes
the tests. For real tests the Cartesian completion is the energy space `E`, and the norm of the leaf
completion is the size `‖dv‖₂` of the weak gradient in the metric and the volume of the leaf.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Recovery.ArrayDual

open ProductSlab (testElement gradientSize gradientSize_equiv gradientSize_continuous
  testElement_sizes energy energy_value energy_gradient leafGradient leafValue leaf_sizes)
open Restart.Completed (Elliptic leafVolume length)
open Sobolev (Domain ScalarEnergy classicalGradient)
open Sobolev.Homogeneous (Test DotH1 equivalence ι ι_dense testGradient_ae)

local notation "X" => Domain 3

section Classes

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The class of a test in the Cartesian gradient completion. -/
def testClass : Test F →ₗ[ℝ] DotH1 ℝ F :=
  (equivalence ℝ F).toLinearEquiv.toLinearMap ∘ₗ ι ℝ

theorem testClass_apply (Ψ : Test F) : testClass Ψ = testElement ℝ Ψ := rfl

theorem testClass_dense : DenseRange (testClass (F := F)) :=
  (equivalence ℝ F).surjective.denseRange.comp (ι_dense ℝ) (equivalence ℝ F).continuous

variable (M : LeafMetric)

/-- The Cartesian class of an element of the leaf completion. -/
def cartesianClass : GradientCompletion F M →L[ℝ] DotH1 ℝ F :=
  testClass.extendOfNorm (toCompletion F M)

variable {M} {Λ : ℝ} (h : ∀ x, Elliptic (M.G x) Λ)
include h

theorem testClass_bound (Ψ : Test F) :
    ‖testClass Ψ‖ ≤ Λ ^ (5/4:ℝ) * ‖toCompletion F M Ψ‖ := by
  have hΛ : 0 ≤ Λ ^ (5/4:ℝ) := Real.rpow_nonneg (zero_le_one.trans (h 0).one_le) _
  have hs := (gradientSize_equiv h (testClass Ψ)).2
  rw [testClass_apply,(testElement_sizes Ψ).2] at hs
  change _ ≤ _ * testNorm M.G Ψ at hs
  rw [← enorm_toCompletion,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hΛ] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΛ (norm_nonneg _))).mp hs

theorem cartesianClass_test (Ψ : Test F) :
    cartesianClass M (toCompletion F M Ψ) = testElement ℝ Ψ :=
  LinearMap.extendOfNorm_eq (dense_toCompletion M) ⟨_,testClass_bound h⟩ Ψ

variable (hG : Chart.IsMetricOn M.G univ)
include hG

/-- The norm of the leaf completion is the gradient size of the Cartesian class. -/
theorem cartesianClass_size (w : GradientCompletion F M) :
    gradientSize M.G (cartesianClass M w) = ‖w‖ₑ := by
  refine (dense_toCompletion M).induction_on w (isClosed_eq
    ((gradientSize_continuous h hG).comp (cartesianClass M).continuous) continuous_enorm)
      fun Ψ => ?_
  rw [cartesianClass_test h,(testElement_sizes Ψ).2,enorm_toCompletion]
  rfl

theorem cartesianClass_bijective : Function.Bijective (cartesianClass (F := F) M) := by
  have hi : Function.Injective (cartesianClass (F := F) M) :=
    (injective_iff_map_eq_zero _).mpr fun w hw => by
      have hs := cartesianClass_size h hG w
      have h₀ := (gradientSize_equiv h (0 : DotH1 ℝ F)).1
      rw [enorm_zero,mul_zero] at h₀
      rw [hw,le_antisymm h₀ bot_le] at hs
      exact enorm_eq_zero.mp hs.symm
  have hb (w : GradientCompletion F M) : ‖w‖ ≤ Λ ^ (5/4:ℝ) * ‖cartesianClass M w‖ := by
    have hΛ : 0 ≤ Λ ^ (5/4:ℝ) := Real.rpow_nonneg (zero_le_one.trans (h 0).one_le) _
    have hs := (gradientSize_equiv h (cartesianClass M w)).1
    rw [cartesianClass_size h hG,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hΛ] at hs
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΛ (norm_nonneg _))).mp hs
  have ha : AntilipschitzWith (Λ ^ (5/4:ℝ)).toNNReal (cartesianClass (F := F) M) :=
    AddMonoidHomClass.antilipschitz_of_bound _ fun w =>
      (hb w).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  have hc : IsClosed (range (cartesianClass (F := F) M)) :=
    ha.isClosed_range (cartesianClass M).uniformContinuous
  refine ⟨hi,range_eq_univ.mp ?_⟩
  refine hc.closure_eq.symm.trans (Dense.closure_eq ?_)
  exact testClass_dense.mono (range_subset_iff.mpr fun Ψ =>
    ⟨toCompletion F M Ψ,cartesianClass_test h Ψ⟩)

/-- The leaf completion and the Cartesian completion of the tests are the same space. -/
def leafClasses : GradientCompletion F M ≃ₗ[ℝ] DotH1 ℝ F :=
  LinearEquiv.ofBijective (cartesianClass M).toLinearMap (cartesianClass_bijective h hG)

theorem leafClasses_test (Ψ : Test F) :
    leafClasses h hG (toCompletion F M Ψ) = testElement ℝ Ψ := cartesianClass_test h Ψ

theorem leafClasses_size (w : GradientCompletion F M) :
    gradientSize M.G (leafClasses h hG w) = ‖w‖ₑ := cartesianClass_size h hG w

end Classes

/-! ### Real tests and the energy space -/

section Energy

variable {M : LeafMetric} {Λ : ℝ} (h : ∀ x, Elliptic (M.G x) Λ)
include h

/-- The two gradient norms on the energy space, with the constants `Λ^(±5/4)`. -/
theorem leafGradient_bounds (v : ScalarEnergy) :
    ENNReal.ofReal (Λ ^ (-(5/4):ℝ)) * eLpNorm (ScalarEnergy.gradient v) 2 volume ≤
        leafGradient M.G v ∧
      leafGradient M.G v ≤
        ENNReal.ofReal (Λ ^ (5/4:ℝ)) * eLpNorm (ScalarEnergy.gradient v) 2 volume := by
  have hΛ : 0 < Λ := zero_lt_one.trans_le (h 0).one_le
  have hn : ‖energy.symm v‖ₑ = eLpNorm (ScalarEnergy.gradient v) 2 volume := by
    have hv : (energy.symm v).gradient = ScalarEnergy.gradient v :=
      (energy_gradient _).symm.trans (by rw [LinearEquiv.apply_symm_apply])
    rw [← ofReal_norm,← DotH1.norm_gradient,hv,ofReal_norm,Lp.enorm_def]
  have hs := gradientSize_equiv h (energy.symm v)
  rw [(leaf_sizes (G := M.G) v).2,← hn]
  refine ⟨?_,hs.1⟩
  refine (mul_le_mul_right hs.2 _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hΛ.le _),← Real.rpow_add hΛ,
    neg_add_cancel,Real.rpow_zero,ENNReal.ofReal_one,one_mul]

variable (hG : Chart.IsMetricOn M.G univ)
include hG

/-- The identification of the real leaf completion with the energy space `E`. -/
def leafEnergy : GradientCompletion ℝ M ≃ₗ[ℝ] ScalarEnergy := (leafClasses h hG).trans energy

/-- The class of a test in `E` has the values and the gradient of the test. -/
theorem leafEnergy_test (φ : Test ℝ) :
    ScalarEnergy.value (leafEnergy h hG (toCompletion ℝ M φ)) =ᵐ[volume] φ ∧
      ScalarEnergy.gradient (leafEnergy h hG (toCompletion ℝ M φ)) =ᵐ[volume]
        classicalGradient φ := by
  have he : leafEnergy h hG (toCompletion ℝ M φ) = energy (testElement ℝ φ) :=
    congrArg energy (leafClasses_test h hG φ)
  rw [he,energy_value,energy_gradient,ProductSlab.testElement_gradient]
  exact ⟨ProductSlab.testElement_value ℝ φ,testGradient_ae ℝ φ⟩

/-- The norm of the leaf completion is the size `‖dv‖₂` on the leaf. -/
theorem leafEnergy_size (w : GradientCompletion ℝ M) :
    leafGradient M.G (leafEnergy h hG w) = ‖w‖ₑ := by
  rw [(leaf_sizes _).2,← leafClasses_size h hG w]
  exact congrArg _ (energy.symm_apply_apply _)

end Energy

end Curvature.Recovery.ArrayDual
