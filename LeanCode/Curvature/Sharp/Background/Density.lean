import Curvature.Sharp.PlaneAction
import Curvature.Sobolev.RealSobolev
import Curvature.Measure.Mollifier.Translation
import Curvature.Sobolev.Compatibility

/-!
# Density and the Fourier pairing in the plane

Items (B8), (B10) and (B15) of Remark 23.3. The Sobolev norm is
the ordinary weak first-order norm, both on real and complex
lists. The test pairing is bilinear.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)
open scoped Distributions
open Sobolev (Gradient HasWeakGradient)

variable {E : Type*} [NormedAddCommGroup E]

theorem test_dense [NormedSpace ℝ E] (u : L2Class 2 E) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(⊤,E), eLpNorm (⇑φ - ⇑u) 2 volume < ENNReal.ofReal ε :=
  Sobolev.exists_test_approximation (by norm_num) (by simp) (Lp.memLp u) hε

theorem test_zero [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    {U : Opens (Domain d)} {f : Domain d → E} (hf : LocallyIntegrableOn f U)
    (h : ∀ φ : 𝓓(U,ℝ), (∫ x in (U : Set (Domain d)), φ x • f x) = 0) :
    f =ᵐ[volume.restrict (U : Set (Domain d))] 0 := by
  letI := FiniteDimensional.complete ℝ E
  exact Sobolev.test_separation hf h

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem h1_dense (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    Dense ((Hs.ofSchwartz 1) '' {φ : 𝓢(X,E) | HasCompactSupport φ}) :=
  Hs.dense_compact_physical 1 2

theorem h1_norm (u : H 1 E) :
    ∃ G : L2Class 2 (Gradient 2 E), HasWeakGradient ⊤ (Hs.physical zero_le_one u) G ∧
      ‖u‖^2 = ‖Hs.physical zero_le_one u‖^2 + ‖G‖^2 := by
  obtain ⟨G,hG⟩ := Hs.exists_gradient u
  exact ⟨G,hG,Hs.norm_one_sq hG⟩

theorem bilinear_pair (u : L2Class 2 E) (φ : 𝓢(X,ℂ)) :
    (∫ x, φ x • u x) = (∫ ξ, 𝓕 φ (-ξ) • (𝓕 u : L2Class 2 E) ξ) ∧
      (∫ x, φ x • u x) = Hs.action 0 ((Hs.zeroEquiv 2 E).symm u) φ := by
  let f := (Hs.zeroEquiv 2 E).symm u
  have he : (∫ x, φ x • u x) = Hs.action 0 f φ := by
    rw [Hs.action_zero,show Hs.zeroEquiv 2 E f = u from (Hs.zeroEquiv 2 E).apply_symm_apply _]
  have hh := Hs.fourier_physical le_rfl f
  rw [Hs.physical_zero,show Hs.zeroEquiv 2 E f = u from (Hs.zeroEquiv 2 E).apply_symm_apply _] at hh
  exact ⟨he.trans (Hs.action_of_representative f hh.symm φ),he⟩

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem h1_real_dense (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Dense ((Hs.ofRealSchwartz 1) '' {φ : 𝓢(X,E) | HasCompactSupport φ}) :=
  Hs.dense_real_compact 1

theorem h1_real_norm (u : Hs.realSpace 1 2 E) :
    ∃ G : L2Class 2 (Gradient 2 E), HasWeakGradient ⊤ (Hs.realPhysical zero_le_one u) G ∧
      ‖u‖^2 = ‖Hs.realPhysical zero_le_one u‖^2 + ‖G‖^2 := by
  obtain ⟨G,hG⟩ := Hs.real_exists_gradient u
  exact ⟨G,hG,Hs.real_norm_one_sq hG⟩

end Real

end Curvature.Sharp
