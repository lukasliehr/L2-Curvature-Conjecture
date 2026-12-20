import Curvature.Sobolev.Three
import Curvature.Sobolev.Operators
import Curvature.Sobolev.LocalTools

/-!
# The gradient inner product and its Hilbert completion

Part (a) of `sc:fourier:homogeneous-completion`. The test space is
identified linearly with its image in the Hilbert space of L² gradients.
That image carries the gradient norm. Its closure is the completion.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Distributions ContDiff Topology

namespace Curvature.Sobolev.Homogeneous

scoped instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Test (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : TopologicalSpace.Opens (Domain 3)), E)

abbrev L6 (E : Type*) [NormedAddCommGroup E] :=
  Lp E 6 (volume : Measure (Domain 3))

abbrev Gradients (E : Type*) [NormedAddCommGroup E] :=
  Lp (Gradient 3 E) 2 (volume : Measure (Domain 3))

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

theorem test_mem (φ : Test E) : MemLp φ 6 :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

theorem gradient_mem (φ : Test E) : MemLp (classicalGradient φ) 2 :=
  classicalGradient_memLp (φ.contDiff.of_le (by simp)) φ.hasCompactSupport 2

variable (𝕜)

def testValue : Test E →ₗ[𝕜] L6 E where
  toFun φ := (test_mem φ).toLp _
  map_add' φ ψ := by
    apply Lp.ext
    apply (test_mem (φ + ψ)).coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    rw [FunLike.coe_add]
    exact (test_mem φ).coeFn_toLp.symm.add (test_mem ψ).coeFn_toLp.symm
  map_smul' c φ := by
    apply Lp.ext
    apply (test_mem (c • φ)).coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_smul c _).symm
    rw [FunLike.coe_smul]
    exact (test_mem φ).coeFn_toLp.symm.const_smul c

def testGradient : Test E →ₗ[𝕜] Gradients E where
  toFun φ := (gradient_mem φ).toLp _
  map_add' φ ψ := by
    apply Lp.ext
    apply (gradient_mem (φ + ψ)).coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    apply EventuallyEq.trans _ ((gradient_mem φ).coeFn_toLp.symm.add (gradient_mem ψ).coeFn_toLp.symm)
    refine Eventually.of_forall fun x ↦ ?_
    ext j
    simp [FunLike.coe_add, classicalGradient,
      fderiv_add (φ.contDiff.differentiable (by simp) x) (ψ.contDiff.differentiable (by simp) x)]
  map_smul' c φ := by
    apply Lp.ext
    apply (gradient_mem (c • φ)).coeFn_toLp.trans
    apply EventuallyEq.trans _ (Lp.coeFn_smul c _).symm
    apply EventuallyEq.trans _ ((gradient_mem φ).coeFn_toLp.symm.const_smul c)
    refine Eventually.of_forall fun x ↦ ?_
    ext j
    simp [FunLike.coe_smul, classicalGradient,
      fderiv_const_smul (φ.contDiff.differentiable (by simp) x)]

theorem testValue_ae (φ : Test E) : (testValue 𝕜 φ : Domain 3 → E) =ᵐ[volume] φ :=
  (test_mem φ).coeFn_toLp

theorem testGradient_ae (φ : Test E) :
    (testGradient 𝕜 φ : Domain 3 → Gradient 3 E) =ᵐ[volume] classicalGradient φ :=
  (gradient_mem φ).coeFn_toLp

theorem testValue_injective : Function.Injective (testValue 𝕜 (E := E)) := by
  intro φ ψ he
  have hh : ⇑φ =ᵐ[volume] ⇑ψ :=
    (testValue_ae 𝕜 φ).symm.trans (he.symm ▸ testValue_ae 𝕜 ψ)
  exact TestFunction.ext (congrFun ((φ.continuous.ae_eq_iff_eq volume ψ.continuous).mp hh))

theorem test_bound (φ : Test E) : ‖testValue 𝕜 φ‖ ≤ S₃ * ‖testGradient 𝕜 φ‖ := by
  have h := sobolev_three_smooth (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (gradient_mem φ).2.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal S₃_pos.le] at he
  simpa only [Lp.norm_def, eLpNorm_congr_ae (testValue_ae 𝕜 φ),
    eLpNorm_congr_ae (testGradient_ae 𝕜 φ)] using he

theorem testGradient_injective : Function.Injective (testGradient 𝕜 (E := E)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ he
  apply testValue_injective 𝕜
  rw [map_zero, ← norm_eq_zero]
  have h := test_bound 𝕜 φ
  rw [he, norm_zero, mul_zero] at h
  exact le_antisymm h (norm_nonneg _)

/-- The Hilbert inner product on tests, expressed with the manuscript's
linear-first convention by `pairing`. -/
theorem testGradient_inner (φ ψ : Test E) :
    pairing 𝕜 (testGradient 𝕜 φ) (testGradient 𝕜 ψ) =
      ∫ x, ∑ j : Fin 3, pairing 𝕜 (fderiv ℝ φ x (axis j)) (fderiv ℝ ψ x (axis j)) := by
  rw [pairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testGradient_ae 𝕜 φ, testGradient_ae 𝕜 ψ] with x hx hy
  rw [hx,hy,PiLp.inner_apply]
  rfl

variable (E)

/-- The additive test space carries this inner product without replacing
the ambient test-function topology globally. -/
abbrev gradientInner : InnerProductSpace.Core 𝕜 (Test E) := by
  letI : NormedAddCommGroup (Test E) :=
    NormedAddCommGroup.induced _ _ (testGradient 𝕜) (testGradient_injective 𝕜)
  letI : InnerProductSpace 𝕜 (Test E) := InnerProductSpace.induced (testGradient 𝕜)
  exact InnerProductSpace.toCore

def gradientClosure : Submodule 𝕜 (Gradients E) :=
  (LinearMap.range (testGradient 𝕜)).topologicalClosure

abbrev Space := ↥(gradientClosure 𝕜 E)

instance completeSpace [CompleteSpace E] : CompleteSpace (Space 𝕜 E) :=
  (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

variable {E}

/-- The inclusion into the completion. -/
def ι : Test E →ₗ[𝕜] Space 𝕜 E :=
  LinearMap.codRestrict _ (testGradient 𝕜) fun φ ↦
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ φ)

theorem ι_val (φ : Test E) : (ι 𝕜 φ).val = testGradient 𝕜 φ := rfl

theorem ι_injective : Function.Injective (ι 𝕜 (E := E)) :=
  fun _ _ he ↦ testGradient_injective 𝕜 (congrArg Subtype.val he)

theorem ι_norm (φ : Test E) :
    ‖ι 𝕜 φ‖ = (eLpNorm (classicalGradient φ) 2 volume).toReal := Lp.norm_toLp _ (gradient_mem φ)

theorem ι_inner (φ ψ : Test E) :
    pairing 𝕜 (ι 𝕜 φ) (ι 𝕜 ψ) =
      ∫ x, ∑ j : Fin 3, pairing 𝕜 (fderiv ℝ φ x (axis j)) (fderiv ℝ ψ x (axis j)) :=
  testGradient_inner 𝕜 φ ψ

theorem ι_dense : DenseRange (ι 𝕜 (E := E)) := by
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact x.property

end Curvature.Sobolev.Homogeneous
