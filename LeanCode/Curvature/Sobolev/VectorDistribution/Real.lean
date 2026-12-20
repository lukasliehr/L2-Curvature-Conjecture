import Curvature.Sobolev.VectorDistribution.Complex
import Curvature.Sobolev.ComplexTests

/-!
# Restricting the distributional injection to real targets

For real-valued tests the action lies in the embedded real subspace.
This holds first on the real Schwartz core by integration and hence at
every order by density and continuity. Real and imaginary test parts
then recover the original complex action.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap

namespace Curvature.Sobolev.VectorDistribution

open Complexified

variable {d : ℕ}

def embedTest : Test d ℝ →L[ℝ] Test d ℂ := TestFunction.postcompCLM Complex.ofRealCLM

theorem embedTest_apply (φ : Test d ℝ) (x : Domain d) : embedTest φ x = (φ x : ℂ) := rfl

theorem embedTest_support (φ : Test d ℝ) : tsupport (embedTest φ) = tsupport φ := by
  have he : Function.support (embedTest φ) = Function.support φ := by
    ext x
    simp [Function.mem_support,embedTest_apply]
  exact congrArg closure he

theorem embedTest_size (k : ℕ) (φ : Test d ℝ) :
    testSize k (embedTest φ) = testSize k φ := by
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  unfold testSup embedTest
  rw [testD_postcomp]
  simp only [TestFunction.postcompCLM_apply, Function.comp_apply,
    Complex.ofRealCLM_apply, Complex.norm_real]

theorem split_test (φ : Test d ℂ) :
    φ = embedTest (TestFunction.postcompCLM Complex.reCLM φ) +
      Complex.I • embedTest (TestFunction.postcompCLM Complex.imCLM φ) := by
  ext x : 1
  change φ x = ↑(φ x).re + Complex.I * ↑(φ x).im
  rw [mul_comm,Complex.re_add_im]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def realEval (s : ℝ) (φ : Test d ℝ) : Hs.realSpace s d E →L[ℝ] E :=
  realPart E ∘L (evaluate s (embedTest φ)).restrictScalars ℝ ∘L (Hs.realSpace s d E).subtypeL

theorem realEval_apply (s : ℝ) (φ : Test d ℝ) (u : Hs.realSpace s d E) :
    realEval s φ u = realPart E (evaluate s (embedTest φ) u.val) := rfl

theorem embed_realEval (s : ℝ) (φ : Test d ℝ) (u : Hs.realSpace s d E) :
    embed (realEval s φ u) = evaluate s (embedTest φ) u.val := by
  refine (Hs.dense_ofRealSchwartz (E := E) (d := d) s).induction_on u ?_ ?_
  · exact isClosed_eq (embed.continuous.comp (realEval s φ).continuous)
      ((evaluate s (embedTest φ)).continuous.comp continuous_subtype_val)
  intro w
  have hi : Integrable fun x ↦ φ x • w x :=
    w.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      φ.continuous φ.hasCompactSupport
  have he : evaluate s (embedTest φ) (Hs.ofRealSchwartz s w).val =
      embed (∫ x, φ x • w x) := by
    change Hs.action s (Hs.ofSchwartz s (Hs.complexify w)) _ = _
    rw [Hs.action_ofSchwartz]
    apply Eq.trans _ (embed.toContinuousLinearMap.integral_comp_comm hi)
    apply integral_congr_ae
    filter_upwards with x
    change (↑(φ x) : ℂ) • embed (w x) = embed (φ x • w x)
    rw [Complex.coe_smul,map_smul]
  rw [realEval_apply,he,realPart_embed]

theorem realEval_distribution [NeZero d] (s : ℝ) (u : Hs.realSpace s d E) :
    IsDistribution (fun φ ↦ realEval s φ u) := by
  refine ⟨fun φ ψ ↦ ?_, fun c φ ↦ ?_, fun K hK ↦ ?_⟩
  · simp only [realEval_apply,evaluate_apply,map_add]
  · simp only [realEval_apply, evaluate_apply, map_smul, LinearMap.map_smul_of_tower]
    rw [← Complex.coe_smul c (schwartz _), map_smul, Complex.coe_smul, map_smul]
  · obtain ⟨A,hA,k,hk⟩ := evaluate_bound s u.val K hK
    refine ⟨A,hA,k,fun φ hs ↦ ?_⟩
    rw [← embed.norm_map, embed_realEval, ← embedTest_size]
    exact hk _ ((embedTest_support φ).subset.trans hs)

variable [NeZero d]

def realInjection (s : ℝ) : Hs.realSpace s d E →L[ℝ] Space d ℝ E :=
  (ContinuousLinearMap.pi (fun φ ↦ realEval s φ)).codRestrict _ (realEval_distribution s)

theorem realInjection_apply (s : ℝ) (u : Hs.realSpace s d E) (φ : Test d ℝ) :
    embed ((realInjection s u).val φ) = (complexInjection s u.val).val (embedTest φ) :=
  embed_realEval _ _ _

theorem realInjection_injective (s : ℝ) :
    Function.Injective (realInjection (d := d) (E := E) s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply Subtype.ext
  apply complexInjection_injective s
  rw [Submodule.coe_zero, map_zero]
  apply Subtype.ext
  funext φ
  have he (ψ : Test d ℝ) : (complexInjection s u.val).val (embedTest ψ) = 0 := by
    rw [← realInjection_apply, hu]
    exact map_zero embed
  have h := (complexInjection s u.val).property
  have he' := congrArg (complexInjection s u.val).val (split_test φ)
  rw [h.add, h.smul, he, he, smul_zero, add_zero] at he'
  exact he'

theorem realInjection_physical {s : ℝ} (hs : 0 ≤ s) (u : Hs.realSpace s d E) :
    realInjection s u = L1Loc.injection (L1Loc.ofFunction ℝ
      ((Lp.memLp (Hs.realPhysical hs u)).locallyIntegrable (by norm_num))) := by
  refine Subtype.ext (funext fun φ ↦ embed.injective ?_)
  rw [realInjection_apply, complexInjection_apply, Hs.action_physical hs, L1Loc.injection_ofFunction]
  have hi : Integrable (fun x ↦ φ x • Hs.realPhysical hs u x) :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      φ.continuous φ.hasCompactSupport
  apply Eq.trans _ (embed.toContinuousLinearMap.integral_comp_comm hi)
  apply integral_congr_ae
  filter_upwards [Hs.realPhysical_embed hs u] with x hx
  rw [schwartz_apply, embedTest_apply, Complex.coe_smul, ← hx]
  exact (map_smul embed _ _).symm

end Curvature.Sobolev.VectorDistribution
