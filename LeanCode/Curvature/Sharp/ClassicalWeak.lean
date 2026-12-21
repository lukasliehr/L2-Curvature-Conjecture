import Curvature.Sobolev.SchwartzCoordinates
import Curvature.Sobolev.Coordinates

/-!
# Classical coordinate partials on an open set

Lemma 23.24 (`st:fm025-2:classical-weak`). The open-domain
identity gives local integrability and the real test equation
on every open set, including products of unbounded intervals.
-/

open MeasureTheory TopologicalSpace Set
open scoped ContDiff Distributions

namespace Curvature.Sharp
open Sobolev (Domain axis HasWeakDeriv)

theorem classical_weak {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (Domain d)} {f : Domain d → V} (hf : ContDiffOn ℝ 1 f Ω) (i : Fin d) :
    HasWeakDeriv volume Ω [axis i] f (fun x => fderiv ℝ f x (axis i)) :=
  Sobolev.hasWeakDeriv_of_contDiffOn hf _

theorem classical_partial {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens (Domain d)} {f : Domain d → V} (hf : ContDiffOn ℝ 1 f Ω) (i : Fin d) :
    LocallyIntegrableOn f Ω ∧ LocallyIntegrableOn (fun x => fderiv ℝ f x (axis i)) Ω ∧
    ∀ φ : 𝓓(Ω,ℝ), (∫ x in (Ω : Set (Domain d)), φ x • fderiv ℝ f x (axis i)) =
      -(∫ x in (Ω : Set (Domain d)), fderiv ℝ φ x (axis i) • f x) := by
  have he := classical_weak hf i
  refine ⟨he.source,he.target,fun φ => ?_⟩
  rw [Sobolev.test_integral_eq]
  have h := he.equation φ
  rw [List.length_singleton,pow_one,neg_smul,one_smul] at h
  refine h.trans (congrArg Neg.neg ?_)
  rw [← Sobolev.test_integral_eq]
  simp only [Sobolev.testD_cons,Sobolev.testD_nil]

end Curvature.Sharp
