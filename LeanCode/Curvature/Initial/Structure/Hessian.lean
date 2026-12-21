import Curvature.Initial.Structure.Hessian.Projected
import Curvature.Initial.Structure.Hessian.Normal
import Curvature.Initial.LevelData.TraceSplit

/-!
# Scalar Hessians on a regular level

Lemma 49.9 (`st:initial-angular:structure`), part (b). Trace the
tangential Hessian formula for the induced connection. All terms
use the same leaf through the point and the same orientation of N.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {f : M → ℝ}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem leaf_laplace (s : ℝ) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (x : level U u s) :
    D.leafLaplace s f x = D.laplace f x.val -
      Tensor.evaluate Fin.elim0 ![normal g u x.val,normal g u x.val] (D.hessian f x.val) -
      D.mean x.val * normalAction g u f x.val := by
  rw [D.laplace_split s x f (D.hessian_tangent s hf x),add_sub_cancel_right,
    add_sub_cancel_right]

/-- Pointwise form of all scalar identities, with the tangential
arguments chosen freely in the tangent space to the given level. -/
theorem hessian_identities (s : ℝ) (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (x : level U u s) :
    letI := (D.embedded s).charted
    let N := normal g u x.val
    let A := D.hessian f x.val
    let H := fun v w => Tensor.evaluate Fin.elim0 ![v,w] A
    D.leafLaplace s f x = D.laplace f x.val - H N N -
      D.mean x.val * normalAction g u f x.val ∧
    (∀ v, H N (D.incl s x v) =
      mvfderiv I (normalAction g u f) x.val (D.incl s x v) -
        D.theta x.val (D.incl s x v) (dP g u f x.val)) ∧
    (∀ v w, H (D.incl s x v) (D.incl s x w) =
      Tensor.evaluate Fin.elim0 ![v,w] (D.leafHessian s f x) +
        D.theta x.val (D.incl s x v) (D.incl s x w) * normalAction g u f x.val) ∧
    H N N = normalAction g u (normalAction g u f) x.val +
      (lapse g u x.val)⁻¹ * g x.val (dP g u (lapse g u) x.val) (dP g u f x.val) := by
  letI := (D.embedded s).charted
  exact ⟨D.leaf_laplace s hf x,fun v =>
    D.hessian_mixed hf x.property.1 ((D.tangent_iff s x _).mp ⟨v,rfl⟩),
    D.hessian_tangent s hf x,D.hessian_normal hf x.property.1⟩

end Curvature.Initial.LocalLevels.Data
