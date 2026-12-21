import Curvature.Heat.Plane.TestClasses
import Curvature.Heat.ClosedForm.Gradient

/-!
# The completion for the connection energy

Definition 22.10(5) (`st:heat-a:plane`). Lift actual test sections into
the Hilbert sum of the value and covariant derivative targets. Its closed
test subspace is the completion. Injectivity of the value projection
on the entire completion is a separate assertion in Lemma 22.11.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Heat.Plane.BundleData

variable (B : BundleData) {c : ℝ} (P : Comparable c)

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

/-- The graph on smooth compact tests. Both entries use the same
volume, and the second entry uses the inverse metric in its new slot. -/
def testGraph : TestGraph B.tests (B.H P) (B.G P) where
  val := B.testClass P
  grad := (B.formTestClass P).comp B.testDeriv

theorem q_test (s t : B.tests) :
    (B.testGraph P).q ((B.testGraph P).lift s) ((B.testGraph P).lift t) =
      ∫ x, P.formPair x (B.cov s.val x) (B.cov t.val x) ∂P.μ :=
  (B.form_test_pair P (B.testDeriv s) (B.testDeriv t)).2

theorem test_energy (s t : B.tests) :
    inner ℂ ((B.testGraph P).lift t) ((B.testGraph P).lift s) =
      (∫ x, inner ℂ (t.val x) (s.val x) ∂P.μ) +
        ∫ x, P.formPair x (B.cov s.val x) (B.cov t.val x) ∂P.μ :=
  congrArg₂ (· + ·) (B.test_pair P s t).2 (B.q_test P s t)

/-- The norm on tests is positive definite, and the completion carries
the unique continuous extension of the sesquilinear energy integral. -/
theorem completion :
    let T := B.testGraph P
    Function.Injective T.lift ∧ DenseRange T.lift ∧ CompleteSpace T.Domain ∧
    (∀ s : B.tests, ‖T.lift s‖ ^ 2 = ‖T.val s‖ ^ 2 +
      (∫ x, P.formPair x (B.cov s.val x) (B.cov s.val x) ∂P.μ).re) ∧
    (∀ u v : T.Domain, ‖T.q u v‖ ≤ ‖u‖ * ‖v‖) ∧
    Continuous (Function.uncurry T.q) ∧
    ∀ q : T.Domain → T.Domain → ℂ, Continuous (Function.uncurry q) →
      (∀ s t, q (T.lift s) (T.lift t) =
        ∫ x, P.formPair x (B.cov s.val x) (B.cov t.val x) ∂P.μ) → q = T.q := by
  intro T
  refine ⟨T.lift_injective (B.test_injective P 2),T.test_dense,inferInstance,?_,
    T.norm_q_le,T.continuous_q,fun q hq h => T.q_unique _ hq fun s t =>
      (h s t).trans (B.q_test P s t).symm⟩
  intro s
  rw [T.norm_sq_lift,← B.q_test P,T.q_lift,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

end Curvature.Heat.Plane.BundleData
