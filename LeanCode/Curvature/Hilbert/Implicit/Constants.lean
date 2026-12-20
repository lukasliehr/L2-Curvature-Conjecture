import Curvature.Calculus.Principal

/-!
# Uniform constants for the implicit solution

Step 4 of Theorem 6.16 (`st:hilbert-a:implicit-ball`). These are defined
solely from the inverse bound and the outer derivative bounds, before any
choice of branch, parameter or directions.
-/

open Finset Curvature.Calculus
noncomputable section

namespace Curvature.Hilbert.ImplicitBall

/-- Only the first derivative of the identity contributes to the graph. -/
def graphBound (n : ℕ) (C : ℝ) : ℝ := if n = 1 then 1 + C else C

def constant (K : ℝ) (M : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then K * M 1 else
    K * ∑ π ∈ (properPartitions n).attach, M π.val.length *
      ∏ i, graphBound (π.val.partSize i) (constant K M (π.val.partSize i))
termination_by n
decreasing_by exact partSize_lt π.property i

@[simp] theorem constant_one (K : ℝ) (M : ℕ → ℝ) : constant K M 1 = K * M 1 := by
  rw [constant]; simp

theorem constant_eq (K : ℝ) (M : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    constant K M n = K * ∑ π ∈ properPartitions n, M π.length *
      ∏ i, graphBound (π.partSize i) (constant K M (π.partSize i)) := by
  rw [constant, if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1)]
  exact congrArg (K * ·) (sum_attach (properPartitions n)
    (fun π => M π.length * ∏ i, graphBound (π.partSize i) (constant K M (π.partSize i))))

end Curvature.Hilbert.ImplicitBall
