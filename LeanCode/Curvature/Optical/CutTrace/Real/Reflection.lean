import Curvature.Optical.CutTrace.Setting

/-!
# Real values on compact tests characterize real distributions

There is no sign condition on the Sobolev order. At a real compact
test, frequency reflection and conjugation become conjugation of the
tested value. Density of Schwartz inputs proves this before using
separation by real and imaginary parts of compact tests.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions SchwartzMap
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X coordinateH coordinateLp complexBasis)
open Sobolev (Hs Complexified)
open Sobolev.Complexified (embed conjugate)
open Sobolev.VectorDistribution (complexInjection realInjection L1Loc Test embedTest
  evaluate schwartz complexInjection_apply realInjection_apply complexInjection_injective)
open Initial.ForcedStrip

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {a : ℝ}

set_option maxHeartbeats 500000

omit [FiniteDimensional ℝ E] in
theorem reflected_test (u : Hs a 2 (Complexified E)) (φ : Test 2 ℝ) :
    evaluate a (embedTest φ) (Hs.reflectStar E u) =
      conjugate E (evaluate a (embedTest φ) u) := by
  refine (Hs.dense_ofSchwartz a).induction_on u ?_ ?_
  · exact isClosed_eq ((evaluate a (embedTest φ)).continuous.comp (Hs.reflectStar E).continuous)
      ((conjugate E).continuous.comp (evaluate a (embedTest φ)).continuous)
  intro w
  rw [Hs.reflectStar_ofSchwartz,Sobolev.VectorDistribution.evaluate_apply,
    Sobolev.VectorDistribution.evaluate_apply,Hs.action_ofSchwartz,Hs.action_ofSchwartz]
  have hi : Integrable fun x => φ x • w x :=
    w.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      φ.continuous φ.hasCompactSupport
  simp only [Sobolev.VectorDistribution.schwartz_apply,Sobolev.VectorDistribution.embedTest_apply,
    Complex.coe_smul]
  refine Eq.trans ?_ ((conjugate E).toContinuousLinearMap.integral_comp_comm hi)
  exact integral_congr_ae (Eventually.of_forall fun x => (map_smul (conjugate E) (φ x) (w x)).symm)

theorem real_of_tests (u : Hs a 2 (Complexified E)) (f : X → E)
    (hf : LocallyIntegrable f volume)
    (h : ∀ φ : Test 2 ℝ, evaluate a (embedTest φ) u = embed (∫ x, φ x • f x)) :
    ∃ v : Hs.realSpace a 2 E, v.val = u ∧
      realInjection a v = L1Loc.injection (L1Loc.ofFunction ℝ hf) := by
  have he : u ∈ Hs.realSpace a 2 E := by
    rw [Hs.mem_realSpace]
    apply complexInjection_injective a
    refine Subtype.ext (funext fun φ => ?_)
    have hr (ψ : Test 2 ℝ) :
        (complexInjection a (Hs.reflectStar E u)).val (embedTest ψ) =
          (complexInjection a u).val (embedTest ψ) := by
      change evaluate a (embedTest ψ) (Hs.reflectStar E u) = evaluate a (embedTest ψ) u
      rw [reflected_test,h,Sobolev.Complexified.conjugate_embed]
    have h₁ := (complexInjection a (Hs.reflectStar E u)).property
    have h₂ := (complexInjection a u).property
    rw [Sobolev.VectorDistribution.split_test φ,h₁.add,h₂.add,h₁.smul,h₂.smul,hr,hr]
  refine ⟨⟨u,he⟩,rfl,Subtype.ext (funext fun φ => embed.injective ?_)⟩
  rw [realInjection_apply,L1Loc.injection_ofFunction]
  exact h φ

end Curvature.Optical.CutTrace
