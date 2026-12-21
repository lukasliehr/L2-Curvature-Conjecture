import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Projection data for the unshifted heat inverse

In `sc:parabolic:heat-inverse`, the ambient, trace and lift spaces
are the orders s, s+1 and s+2. The operator A is the negative
Laplacian. Its bounded approximations act on the ambient space.
The two norm identities fix the normalization in both fields.
-/

open Filter
open scoped InnerProductSpace Topology
noncomputable section

namespace Curvature.Parabolic.HeatInverse

variable {𝕜 X Y Z : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]

structure Model (i : Y →L[𝕜] X) (j : Z →L[𝕜] Y) (A : Z →L[𝕜] X) where
  P : ℕ → X →L[𝕜] X
  L : ℕ → X →L[𝕜] Z
  contract : ∀ n x, ‖P n x‖ ≤ ‖x‖
  strong : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x)
  middle : ∀ y, Tendsto (fun n => j (L n (i y))) atTop (𝓝 y)
  lift : ∀ n x, i (j (L n x)) = P n x
  project : ∀ n x, L n (P n x) = L n x
  commute : ∀ n z, A (L n (i (j z))) = P n (A z)
  symmetric : ∀ n x y, RCLike.re ⟪x,A (L n y)⟫_𝕜 = RCLike.re ⟪y,A (L n x)⟫_𝕜
  nonnegative : ∀ n x, 0 ≤ RCLike.re ⟪x,A (L n x)⟫_𝕜
  first : ∀ z, ‖j z‖ ^ 2 = ‖i (j z)‖ ^ 2 + RCLike.re ⟪i (j z),A z⟫_𝕜
  second : ∀ z, ‖z‖ = ‖i (j z) + A z‖

namespace Model
variable {i : Y →L[𝕜] X} {j : Z →L[𝕜] Y} {A : Z →L[𝕜] X} (M : Model i j A)

def B (n : ℕ) := A.comp (M.L n)

theorem B_apply (n : ℕ) (x : X) : M.B n x = A (M.L n x) := rfl

theorem idempotent (n : ℕ) (x : X) : M.P n (M.P n x) = M.P n x := by
  exact (M.lift n (M.P n x)).symm.trans ((congrArg (fun z => i (j z)) (M.project n x)).trans (M.lift n x))

theorem B_project (n : ℕ) (x : X) : M.B n (M.P n x) = M.B n x := by
  rw [B_apply,M.project,B_apply]

theorem project_B (n : ℕ) (x : X) : M.P n (M.B n x) = M.B n x := by
  rw [B_apply,← M.commute,M.lift,M.project]

theorem first_band (n : ℕ) (x : X) :
    ‖j (M.L n x)‖^2 = ‖M.P n x‖^2 + RCLike.re ⟪M.P n x,M.B n x⟫_𝕜 := by
  rw [M.first,M.lift,M.B_apply]

end Model
end Curvature.Parabolic.HeatInverse
