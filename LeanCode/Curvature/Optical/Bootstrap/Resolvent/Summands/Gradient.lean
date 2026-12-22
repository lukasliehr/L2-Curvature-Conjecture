import Curvature.Optical.Bootstrap.Resolvent.Summands.Basic

/-!
# Parallel maps and the real differential expression

For `st:fd112-2:resolvent`, the inclusion and projection carry
the infinitesimal rotations into each other. Consequently applying
the block gradient and projecting recovers the classical covariant
gradient. The formula uses precisely the given orthonormal directions.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X)
open Sharp.Frame (Leaf ListSpace)
open Sobolev (Gradient)
open Massive (leafCoordinates spin)
open Massive.Commutator (tensorS)
attribute [local instance] InnerProductSpace.complexToReal

variable {r : ℕ} {K : ℝ} {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

theorem rows_spin (L : Leaf K) (u : X → ListSpace r) (x : X) (i : Fin 2) :
    rows L u x i = fderiv ℝ u x (L.e x i) + spin (leafCoordinates L) x i • tensorS ℝ r (u x) := by
  rw [rows_apply,Leaf.derivative_apply,sub_eq_add_neg]
  change _ + -Hodge.Components.action ((leafCoordinates L).omega x (L.e x i)) (u x) =
    _ + _ • -Hodge.Components.action Massive.turn (u x)
  rw [smul_neg]
  congr 2
  apply PiLp.ext
  intro w
  simp only [Hodge.Components.action_apply,PiLp.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [Massive.omega_eq (leafCoordinates L),mul_smul]
    rfl

namespace Summand

variable {D : Massive.Block W} (S : Summand r Z D) (L : Leaf K)
    {u : X → ListSpace r}

theorem grad (hu : ContDiff ℝ ∞ u) (x : X) :
    D.grad (leafCoordinates L) (S.iota ∘ u) x =
      WithLp.toLp 2 fun i => S.iota (rows L u x i) := by
  apply PiLp.ext
  intro i
  change _ = S.iota (rows L u x i)
  rw [Massive.Block.grad_apply,rows_spin,map_add,map_smul,fderiv_comp _ S.iota.differentiableAt
    (hu.differentiable (by simp) x),S.iota.fderiv,ContinuousLinearMap.comp_apply,Function.comp_apply,
    S.parallel_iota]
  rfl

theorem project_grad {g : X → W} (hg : ContDiff ℝ ∞ g) (x : X) :
    S.pi (D.grad (leafCoordinates L) g x) = rows L (S.project ∘ g) x := by
  apply PiLp.ext
  intro i
  rw [pi_apply,Massive.Block.grad_apply,rows_spin,map_add,map_smul,fderiv_comp _
    S.project.differentiableAt (hg.differentiable (by simp) x),S.project.fderiv,
    ContinuousLinearMap.comp_apply,Function.comp_apply,S.parallel_project]
  rfl

theorem pi_grad (hu : ContDiff ℝ ∞ u) (hv : ∀ x, u x ∈ S.valid) (x : X) :
    S.pi (D.grad (leafCoordinates L) (S.iota ∘ u) x) = rows L u x := by
  have he : S.project ∘ (S.iota ∘ u) = u := funext fun y => S.project_iota _ (hv y)
  rw [S.project_grad L (S.iota.contDiff.comp hu),he]

theorem rows_valid (hu : ContDiff ℝ ∞ u) (hv : ∀ x, u x ∈ S.valid) (x : X) (i : Fin 2) :
    rows L u x i ∈ S.valid := by
  rw [← S.pi_grad L hu hv]
  exact S.pi_valid _ _

theorem expr (hu : ContDiff ℝ ∞ u) (hv : ∀ x, u x ∈ S.valid) (x : X) :
    D.expr (leafCoordinates L) (S.iota ∘ u) x = S.jmath (S.contract (rows L u x)) := by
  rw [Massive.Block.expr,S.grad L hu,S.contraction _ (S.rows_valid L hu hv x)]

end Summand
end Curvature.Optical.Bootstrap.Resolvent
