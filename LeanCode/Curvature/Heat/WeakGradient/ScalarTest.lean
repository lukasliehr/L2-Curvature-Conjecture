import Curvature.Heat.WeakGradient.ScalarTest.Leibniz
import Curvature.Heat.WeakGradient.ScalarTest.Limit
import Curvature.Heat.Plane.Energy

/-!
# Scalar H¹ multiples of compact bundle tests

Part 5, Lemma 22.11(5) (`st:heat-a:form-domain`). One mollification
sequence gives convergence of the section and every term of its covariant
derivative. The fixed section, its derivative and its coordinate rows have
bounded metric lengths by compact support. No bound on a global connection
coefficient is needed.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace Curvature.Heat.Plane.BundleData

open Sobolev ScalarTest

variable (B : BundleData) {c : ℝ} (P : Comparable c)

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

private theorem multiple_limit (s : B.tests) {f : X → ℂ}
    (hf : MemLp f 2 volume) {φ : ℕ → X → ℂ} (hφ : ∀ n, ContDiff ℝ ∞ (φ n))
    (ht : Tendsto (fun n => eLpNorm (φ n - f) 2 volume) atTop (𝓝 0)) :
    ∃ w : B.H P, ⇑w =ᵐ[P.μ] (fun x => f x • B.coords.encode s.val x) ∧
      Tendsto (fun n => B.testClass P (multiple B s (hφ n))) atTop (𝓝 w) := by
  refine multiplier_limit P (B.test_mem P ⊤ s).2 hf (fun n => (hφ n).continuous) ht _ ?_
  intro n
  exact (B.testClassLp_ae P 2 (multiple B s (hφ n))).trans (.of_eq
    (funext fun x => map_smul (B.coords.iso x) (φ n x) (s.val x)))

private theorem form_multiple_limit (z : B.formTests) {f : X → ℂ}
    (hf : MemLp f 2 volume) {φ : ℕ → X → ℂ} (hφ : ∀ n, ContDiff ℝ ∞ (φ n))
    (ht : Tendsto (fun n => eLpNorm (φ n - f) 2 volume) atTop (𝓝 0)) :
    ∃ w : B.G P, Tendsto (fun n =>
      B.formTestClass P (formMultiple B z (hφ n))) atTop (𝓝 w) := by
  obtain ⟨w, -, hw⟩ := multiplier_limit P (B.form_test_mem P ⊤ z).2 hf
    (fun n => (hφ n).continuous) ht (fun n => B.formTestClass P (formMultiple B z (hφ n)))
    (fun n => (B.formTestClassLp_ae P 2 (formMultiple B z (hφ n))).trans (.of_eq
      (funext fun x => map_smul ((B.formCoords P).iso x) (φ n x) (z.val x))))
  exact ⟨w, hw⟩

/-- A scalar with square integrable first weak derivatives can weight a
compact test inside the closed connection energy domain. -/
theorem scalar_test_mem (s : B.tests) {f : X → ℂ} {g : Fin 2 → X → ℂ}
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ i, HasWeakDeriv volume ⊤ [axis i] f (g i)) :
    ∃ u : (B.testGraph P).Domain,
      ⇑((B.testGraph P).iota u) =ᵐ[P.μ] fun x => f x • B.coords.encode s.val x := by
  obtain ⟨φ, hφ, h₀, h₁⟩ := regularize hf hg hw
  obtain ⟨v, hv, ht⟩ := multiple_limit B P s hf hφ h₀
  obtain ⟨z, hz⟩ := form_multiple_limit B P (B.testDeriv s) hf hφ h₀
  choose w hw using fun i => form_multiple_limit B P (row B s i) (hg i)
    (fun n => directional_contDiff (hφ n) [axis i]) (h₁ i)
  have he : ∃ u : (B.testGraph P).Domain,
      (B.testGraph P).iota u = v ∧ (B.testGraph P).gradient u = z + ∑ i, w i := by
    refine ((B.testGraph P).mem_iff_limit _ _).mpr ⟨fun n => multiple B s (hφ n), ht, ?_⟩
    refine (hz.add (tendsto_finsetSum Finset.univ fun i _ => hw i)).congr' ?_
    filter_upwards with n
    change _ = B.formTestClass P (B.testDeriv (multiple B s (hφ n)))
    rw [ScalarTest.derivative, map_add, map_sum]
  obtain ⟨u, hu, -⟩ := he
  exact ⟨u, hu.symm ▸ hv⟩

end Curvature.Heat.Plane.BundleData
