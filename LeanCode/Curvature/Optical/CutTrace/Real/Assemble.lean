import Curvature.Optical.CutTrace.Real.Reflection
import Curvature.Optical.Planar.Euclidean.Column

/-!
# Real Sobolev lists from scalar compact-test identities

Assemble the weighted Fourier classes in the complexified orthonormal
basis. Commuting the coordinate projection with the Bochner integral
identifies the resulting vector distribution and its exact Hilbert norm.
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

section Complex

open Planar.Euclidean (column column_coord)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem assemble (b : OrthonormalBasis ι ℂ V) (w : ι → Hs a 2 ℂ) :
    ∃ u : Hs a 2 V, ∀ i, coordinateH b i a u = w i := by
  classical
  let v := ∑ i, column (b i) ((Hs.store a 2 ℂ) (w i))
  refine ⟨(Hs.store a 2 V).symm v,fun i => ?_⟩
  change (Hs.store a 2 ℂ).symm
    (coordinateLp b i ((Hs.store a 2 V) ((Hs.store a 2 V).symm v))) = w i
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply (Hs.store a 2 ℂ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp [v,map_sum,column_coord,OrthonormalBasis.repr_self,PiLp.single_apply]

theorem coordinate_evaluate (b : OrthonormalBasis ι ℂ V) (i : ι) (u : Hs a 2 V)
    (φ : Test 2 ℂ) :
    b.repr (evaluate a φ u) i = evaluate a φ (coordinateH b i a u) := by
  change Sharp.coord b i (Hs.action a u (schwartz φ)) =
    Hs.action a (coordinateH b i a u) (schwartz φ)
  rw [Hs.action_integral,Hs.action_integral,
    ← (Sharp.coord b i).integral_comp_comm (Hs.integrable_action u _)]
  apply integral_congr_ae
  filter_upwards [Sharp.coordinateH_frequency b i u] with ξ hξ
  rw [map_smul,hξ]
  rfl

end Complex

theorem coordinate_real_test (b : OrthonormalBasis ι ℝ E) (i : ι)
    {f : X → E} (hf : LocallyIntegrable f volume) (φ : Test 2 ℝ) :
    (complexBasis b).repr (embed (∫ x, φ x • f x)) i =
      ∫ x, (embedTest φ x) • (b.repr (f x) i : ℂ) := by
  let P := (EuclideanSpace.proj i).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hi := hf.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  rw [Sharp.complexBasis_repr]
  change Complex.ofRealCLM (P (∫ x, φ x • f x)) = _
  rw [← P.integral_comp_comm hi,← Complex.ofRealCLM.integral_comp_comm
    (P.integrable_comp hi)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul,map_smul,Sobolev.VectorDistribution.embedTest_apply,Complex.coe_smul]
  rfl

theorem realize_basis (b : OrthonormalBasis ι ℝ E) (f : X → E) (hf : LocallyIntegrable f volume)
    (h : ∀ i, size a (fun x => b.repr (f x) i) < ⊤) :
    ∃ u : Hs.realSpace a 2 E, realInjection a u = L1Loc.injection (L1Loc.ofFunction ℝ hf) ∧
      ‖u‖ₑ ^ 2 = ∑ i, size a (fun x => b.repr (f x) i) ^ 2 := by
  choose w hw using fun i => Norms.finite_iff.mp (h i).ne
  obtain ⟨v,hv⟩ := assemble (complexBasis b) w
  have he (φ : Test 2 ℝ) : evaluate a (embedTest φ) v = embed (∫ x, φ x • f x) := by
    apply (complexBasis b).repr.injective
    refine PiLp.ext fun i => ?_
    rw [coordinate_evaluate,hv,coordinate_real_test b i hf φ]
    obtain ⟨hi,hi'⟩ := hw i
    change (complexInjection a (w i)).val (embedTest φ) = _
    rw [hi',L1Loc.injection_ofFunction]
  obtain ⟨u,hu,hu'⟩ := real_of_tests v f hf he
  refine ⟨u,hu',?_⟩
  change ‖u.val‖ₑ ^ 2 = _
  rw [hu,Sharp.coordinateH_sq (complexBasis b)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv]
  exact congrArg (· ^ 2) (hw i).size_eq.symm

end Curvature.Optical.CutTrace
