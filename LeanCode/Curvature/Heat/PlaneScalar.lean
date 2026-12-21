import Curvature.Heat.PlaneScalar.Tests
import Curvature.Heat.Plane.Energy

/-!
# The scalar plane form

Part 5, `st:heat-a:plane`. The real line bundle with its flat connection
gives the energy of ordinary complex-valued test functions. Their images
are dense in the same Hilbert completion as the compact smooth sections.
-/

open MeasureTheory
noncomputable section

namespace Curvature.Heat.PlaneScalar
open Plane (X Comparable)
open Sobolev (axis)
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

variable {c : ℝ} (P : Comparable c)

abbrev V₀ := (scalar.testGraph P).Domain

def q₀ := (scalar.testGraph P).q

def lift : Test →ₗ[ℂ] V₀ P :=
  (scalar.testGraph P).lift.comp tests.toLinearMap

theorem completion :
    Function.Injective (lift P) ∧ DenseRange (lift P) ∧ CompleteSpace (V₀ P) ∧
      Continuous (Function.uncurry (q₀ P)) := by
  obtain ⟨hi,hd,hc,_,_,hq,_⟩ := scalar.completion P
  refine ⟨hi.comp tests.injective, ?_, hc, hq⟩
  intro u
  exact closure_mono (show Set.range (scalar.testGraph P).lift ⊆ Set.range (lift P) from by
    rintro _ ⟨s,rfl⟩
    exact ⟨tests.symm s, congrArg (scalar.testGraph P).lift (tests.apply_symm_apply s)⟩) (hd u)

theorem energy (f g : Test) :
    q₀ P (lift P f) (lift P g) =
      ∫ x, P.formPair x (fun i => fderiv ℝ f x (axis i)) (fun i => fderiv ℝ g x (axis i)) ∂P.μ := by
  refine (scalar.q_test P (tests f) (tests g)).trans (integral_congr_ae (.of_forall fun x => ?_))
  simp only [Plane.Comparable.formPair,cov]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (_ * ·) (identify.inner_map_map _ _)

theorem test_inner (f g : Test) :
    inner ℂ (lift P g) (lift P f) = (∫ x, inner ℂ (g x) (f x) ∂P.μ) +
      ∫ x, P.formPair x (fun i => fderiv ℝ f x (axis i)) (fun i => fderiv ℝ g x (axis i)) ∂P.μ := by
  rw [← energy]
  refine ((scalar.testGraph P).inner_eq_add ((scalar.testGraph P).lift (tests f))
    ((scalar.testGraph P).lift (tests g))).trans ?_
  refine congrArg (· + q₀ P (lift P f) (lift P g)) ?_
  refine (scalar.test_pair P (tests f) (tests g)).2.trans (integral_congr_ae (.of_forall fun x => ?_))
  exact identify.inner_map_map (g x) (f x)

end Curvature.Heat.PlaneScalar
