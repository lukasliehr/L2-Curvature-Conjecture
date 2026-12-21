import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Bernstein approximation on the closed unit interval

Lemma 22.17 (`st:heat-b:weierstrass`). Each approximant is the
restriction of a real polynomial. Its continuous-map norm is the
supremum norm, with convergence including both endpoints.
-/

open Filter
open scoped unitInterval Topology

noncomputable section

namespace Curvature.Heat.Bernstein

def polynomial (n : ℕ) (f : C(I, ℝ)) : Polynomial ℝ :=
  ∑ k : Fin (n+1), bernsteinPolynomial ℝ n k * Polynomial.C (f (bernstein.z k))

def approx (n : ℕ) (f : C(I, ℝ)) : C(I, ℝ) :=
  (polynomial n f).toContinuousMapOn I

theorem approx_eq (n : ℕ) (f : C(I, ℝ)) : approx n f = bernsteinApproximation n f := by
  ext x
  rw [bernsteinApproximation.apply]
  change (polynomial n f).eval x.val = _
  simp [polynomial,Polynomial.eval_finsetSum,bernstein,Polynomial.toContinuousMapOn,
    Polynomial.toContinuousMap]

theorem formula (n : ℕ) (f : C(I, ℝ)) (x : I) :
    approx n f x = ∑ k : Fin (n+1), f (bernstein.z k) * (n.choose k : ℝ) *
      (x : ℝ) ^ (k : ℕ) * (1-(x : ℝ)) ^ (n-k.val) := by
  rw [approx_eq,bernsteinApproximation.apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [bernstein_apply,smul_eq_mul]
  ring

theorem sample {n : ℕ} (k : Fin (n+1)) :
    (bernstein.z k : ℝ) = (k.val : ℝ) / n := rfl

theorem uniform (f : C(I, ℝ)) : Tendsto (fun n => approx n f) atTop (𝓝 f) := by
  simp_rw [approx_eq]
  exact bernsteinApproximation_uniform f

theorem norm_error (f : C(I, ℝ)) :
    Tendsto (fun n => ‖approx n f - f‖) atTop (𝓝 0) := by
  simpa only [sub_self,norm_zero] using ((uniform f).sub_const f).norm

end Curvature.Heat.Bernstein
