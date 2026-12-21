import Curvature.Fourier.HyperplaneTrace.Energy

/-!
# The half-order trace on a Euclidean hyperplane

Theorem 4.42 (`sc:fourier:hyperplane-trace`). The real restriction
is the restriction of the same operator on the complexification.
The dense compact core determines both maps.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real ContDiff Distributions Topology
noncomputable section

namespace Curvature.Fourier.HyperplaneTrace
open Sobolev (L2Class Domain Hs Complexified)
variable {d : ℕ}

def flatTest (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] :
    Test (1+d) E →ₗ[𝕜] Test d E where
  toFun φ := sectionAt φ 0
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

section Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E]
attribute [local instance 50] InnerProductSpace.complexToReal

def onTests : Test (1+d) E →ₗ[ℂ] Hs (1/2) d E :=
  (complexTest (1/2)).comp (flatTest ℂ)

theorem onTests_bound (φ : Test (1+d) E) :
    ‖onTests φ‖ ≤ constant * ‖(complexModel (1+d) E).core φ‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg constant_nonneg (norm_nonneg _))
  rw [mul_pow,constant_sq]
  exact test_bound φ

def complex : Hs 1 (1+d) E →L[ℂ] Hs (1/2) d E :=
  onTests.extendOfNorm (complexModel (1+d) E).core

theorem complex_test (φ : Test (1+d) E) :
    complex (complexTest 1 φ) = complexTest (1/2) (sectionAt φ 0) :=
  LinearMap.extendOfNorm_eq (complexModel (1+d) E).dense ⟨_,onTests_bound⟩ φ

theorem complex_norm : ‖complex (d := d) (E := E)‖ ≤ constant :=
  LinearMap.opNorm_extendOfNorm_le (complexModel (1+d) E).dense constant_nonneg onTests_bound

theorem complex_sq (u : Hs 1 (1+d) E) : ‖complex u‖^2 ≤ 1/2 * ‖u‖^2 := by
  simpa only [mul_pow,constant_sq] using
    pow_le_pow_left₀ (norm_nonneg _) (complex.le_of_opNorm_le complex_norm u) 2

theorem complex_ae (φ : Test (1+d) E) :
    ⇑(Hs.physical (by norm_num) (complex (complexTest 1 φ))) =ᵐ[volume]
      fun y => φ (prependTime d (0,y)) := by
  rw [complex_test]
  exact complex_value _ _

theorem complex_unique (A : Hs 1 (1+d) E →L[ℂ] Hs (1/2) d E)
    (h : ∀ φ : Test (1+d) E, ⇑(Hs.physical (by norm_num) (A (complexTest 1 φ))) =ᵐ[volume]
      fun y => φ (prependTime d (0,y))) : A = complex :=
  (complexModel (1+d) E).unique fun φ => Hs.physical_injective (by norm_num)
    (Lp.ext ((h φ).trans (complex_ae φ).symm))

end Complex

section Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def embedTest (φ : Test d E) : Test d (Complexified E) :=
  TestFunction.postcompCLM Sobolev.Complexified.embed.toContinuousLinearMap φ

theorem embedReal (s : ℝ) (φ : Test d E) :
    (realTest s φ).val = complexTest s (embedTest φ) := rfl

theorem complex_real_test (φ : Test (1+d) E) :
    complex (realTest 1 φ).val = (realTest (1/2) (sectionAt φ 0)).val := by
  rw [embedReal,complex_test,embedReal]
  rfl

theorem preserves (u : Hs.realSpace 1 (1+d) E) :
    complex u.val ∈ Hs.realSpace (1/2) d E := by
  refine (realModel (1+d) E).dense.induction_on u
    (Hs.isClosed_realSpace.preimage (complex.continuous.comp continuous_subtype_val)) ?_
  intro φ
  rw [show (realModel (1+d) E).core φ = realTest 1 φ from rfl,complex_real_test]
  exact Subtype.property _

def real : Hs.realSpace 1 (1+d) E →L[ℝ] Hs.realSpace (1/2) d E :=
  ((complex.restrictScalars ℝ).comp (Hs.realSpace 1 (1+d) E).subtypeL).codRestrict _ preserves

theorem real_val (u : Hs.realSpace 1 (1+d) E) : (real u).val = complex u.val := rfl

theorem real_test (φ : Test (1+d) E) : real (realTest 1 φ) = realTest (1/2) (sectionAt φ 0) :=
  Subtype.ext (complex_real_test φ)

theorem real_ae (φ : Test (1+d) E) :
    ⇑(Hs.realPhysical (by norm_num) (real (realTest 1 φ))) =ᵐ[volume]
      fun y => φ (prependTime d (0,y)) := by
  rw [real_test]
  exact real_value _ _

theorem real_sq (u : Hs.realSpace 1 (1+d) E) : ‖real u‖^2 ≤ 1/2 * ‖u‖^2 := complex_sq u.val

theorem real_norm : ‖real (d := d) (E := E)‖ ≤ constant :=
  real.opNorm_le_bound constant_nonneg fun u => complex.le_of_opNorm_le complex_norm u.val

theorem real_unique (A : Hs.realSpace 1 (1+d) E →L[ℝ] Hs.realSpace (1/2) d E)
    (h : ∀ φ : Test (1+d) E, ⇑(Hs.realPhysical (by norm_num) (A (realTest 1 φ))) =ᵐ[volume]
      fun y => φ (prependTime d (0,y))) : A = real :=
  (realModel (1+d) E).unique fun φ => Hs.realPhysical_injective (by norm_num)
    (Lp.ext ((h φ).trans (real_ae φ).symm))

end Real
end Curvature.Fourier.HyperplaneTrace
