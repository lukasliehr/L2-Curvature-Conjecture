import Curvature.Sobolev.Directional
import Curvature.Sobolev.Coordinates

/-!
# Locality, composition and permutation of weak partial derivatives

For Lemmas 5.7 and 5.9 the same real tests are used for real and
complex targets. All equalities are relative to the indicated open set.
-/

open Filter MeasureTheory TopologicalSpace Set
open scoped Distributions ContDiff

noncomputable section

namespace Curvature.Sobolev

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω V : Opens X} {vs ws : List X}

/-- Regard a test on the smaller open set as a test on the larger one. -/
def enlargeTest (hv : V ≤ Ω) (φ : 𝓓(V, ℝ)) : 𝓓(Ω, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hv⟩

theorem testD_perm (hp : vs.Perm ws) (φ : 𝓓(Ω, ℝ)) : testD vs φ = testD ws φ := by
  have hc : ContDiffOn ℝ vs.length (⇑φ) univ :=
    (φ.contDiff.of_le (by exact_mod_cast (le_top : (vs.length : ℕ∞) ≤ ⊤))).contDiffOn
  have he := directional_perm isOpen_univ hc le_rfl hp
  apply TestFunction.ext
  intro x
  simpa only [directional_testD] using he (mem_univ x)

variable [MeasurableSpace X] {μ : Measure X} {f g h k : X → E}

theorem HasWeakDeriv.restrict (hd : HasWeakDeriv μ Ω vs f g) (hV : V ≤ Ω) :
    HasWeakDeriv μ V vs f g := by
  refine ⟨hd.source.mono_set hV, hd.target.mono_set hV, fun φ => ?_⟩
  have he : ⇑(testD vs (enlargeTest hV φ)) = ⇑(testD vs φ) := by
    rw [← directional_testD, ← directional_testD]
    rfl
  have hh := hd.equation (enlargeTest hV φ)
  rw [he] at hh
  exact hh

theorem HasWeakDeriv.perm (hd : HasWeakDeriv μ Ω vs f g) (hp : vs.Perm ws) :
    HasWeakDeriv μ Ω ws f g := by
  refine ⟨hd.source, hd.target, fun φ => ?_⟩
  rw [hd.equation, hp.length_eq, testD_perm hp]

/-- Recover a weak derivative of an intermediate derivative by applying
its weak equation to the differentiated test. -/
theorem HasWeakDeriv.of_append (hd : HasWeakDeriv μ Ω vs f g)
    (hk : HasWeakDeriv μ Ω (vs ++ ws) f k) : HasWeakDeriv μ Ω ws g k := by
  refine ⟨hd.target, hk.target, fun φ => ?_⟩
  rw [hk.equation, hd.equation, testD_append, List.length_append, add_comm, pow_add, mul_smul]

theorem HasWeakDeriv.zero_of_source [BorelSpace X] [FiniteDimensional ℝ X] [CompleteSpace E]
    (hd : HasWeakDeriv μ Ω vs f g) (hz : f =ᵐ[μ.restrict Ω] 0) : g =ᵐ[μ.restrict Ω] 0 := by
  refine test_separation hd.target fun φ => ?_
  rw [test_integral_eq, hd.equation, test_integral_congr _ hz]
  simp

theorem HasWeakDeriv.eq_of_source [BorelSpace X] [FiniteDimensional ℝ X] [CompleteSpace E]
    (hd : HasWeakDeriv μ Ω vs f g) (hk : HasWeakDeriv μ Ω vs h k)
    (he : f =ᵐ[μ.restrict Ω] h) : g =ᵐ[μ.restrict Ω] k :=
  (hd.congr he EventuallyEq.rfl).unique hk

variable [OpensMeasurableSpace X]

theorem HasWeakDeriv.add (hd : HasWeakDeriv μ Ω vs f g) (hk : HasWeakDeriv μ Ω vs h k) :
    HasWeakDeriv μ Ω vs (fun x => f x + h x) (fun x => g x + k x) := by
  refine ⟨hd.source.add hk.source, hd.target.add hk.target, fun φ => ?_⟩
  simp only [smul_add]
  rw [integral_add (integrable_test_smul hd.target φ) (integrable_test_smul hk.target φ),
    integral_add (integrable_test_smul hd.source _) (integrable_test_smul hk.source _),
    hd.equation, hk.equation, smul_add]

omit [OpensMeasurableSpace X] in
theorem HasWeakDeriv.smul (hd : HasWeakDeriv μ Ω vs f g) (t : ℝ) :
    HasWeakDeriv μ Ω vs (fun x => t • f x) (fun x => t • g x) := by
  refine ⟨hd.source.smul t, hd.target.smul t, fun φ => ?_⟩
  simp only [smul_comm (φ _) t, smul_comm ((testD vs φ) _) t, integral_smul]
  rw [hd.equation, smul_comm]

theorem HasWeakDeriv.finset_sum {ι : Type*} {u w : ι → X → E} (s : Finset ι)
    (h : ∀ i ∈ s, HasWeakDeriv μ Ω vs (u i) (w i)) :
    HasWeakDeriv μ Ω vs (fun x => ∑ i ∈ s, u i x) (fun x => ∑ i ∈ s, w i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Curvature.Sobolev
