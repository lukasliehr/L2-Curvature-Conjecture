import Curvature.Optical.Massive.Commutator.Lists
import Curvature.Optical.Massive.Blocks.First

/-!
# Components of the real summands in the massive blocks

For `st:fd112-2:resolvent`, keep the full input list and its real
linear constraint. The output inclusion incorporates the block factor.
The derivative direction stays first, separate from the old tensor word.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X)
open Sharp.Frame (Leaf ListSpace)
open Sobolev (Gradient)
open Massive.Commutator (tensorS)
attribute [local instance] InnerProductSpace.complexToReal

variable {r : ℕ} {K : ℝ} {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def rows (L : Leaf K) (u : X → ListSpace r) (x : X) : Gradient 2 (ListSpace r) :=
  WithLp.toLp 2 fun i => L.derivative u x (L.e x i)

theorem rows_apply (L : Leaf K) (u : X → ListSpace r) (x : X) (i : Fin 2) :
    rows L u x i = L.derivative u x (L.e x i) := rfl

structure Summand (r : ℕ) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : Massive.Block W) where
  valid : Submodule ℝ (ListSpace r)
  iota : ListSpace r →L[ℝ] W
  jmath : Z →L[ℝ] W
  project : W →L[ℝ] ListSpace r
  contract : Gradient 2 (ListSpace r) →L[ℝ] Z
  outputRotation : Z →L[ℝ] Z
  iota_le : ‖iota‖ ≤ 1
  jmath_le : ‖jmath‖ ≤ √2
  project_le : ‖project‖ ≤ 1
  project_valid : ∀ w, project w ∈ valid
  project_iota : ∀ u ∈ valid, project (iota u) = u
  parallel_iota : ∀ u, D.S (iota u) = iota (tensorS ℝ r u)
  parallel_jmath : ∀ z, D.S (jmath z) = jmath (outputRotation z)
  parallel_project : ∀ w, project (D.S w) = tensorS ℝ r (project w)
  contraction : ∀ g : Gradient 2 (ListSpace r), (∀ i, g i ∈ valid) →
    D.A (WithLp.toLp 2 fun i => iota (g i)) = jmath (contract g)

namespace Summand

variable {D : Massive.Block W} (S : Summand r Z D)

private def projection : Gradient 2 W →ₗ[ℝ] Gradient 2 (ListSpace r) where
  toFun g := WithLp.toLp 2 fun i => S.project (g i)
  map_add' g h := PiLp.ext fun i => map_add S.project (g i) (h i)
  map_smul' c g := PiLp.ext fun i => map_smul S.project c (g i)

private theorem projection_le (g : Gradient 2 W) : ‖S.projection g‖ ≤ 1 * ‖g‖ := by
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((S.project.le_of_opNorm_le S.project_le (g i)).trans_eq (one_mul _)) 2

def pi : Gradient 2 W →L[ℝ] Gradient 2 (ListSpace r) :=
  S.projection.mkContinuous 1 S.projection_le

theorem pi_apply (g : Gradient 2 W) (i : Fin 2) : S.pi g i = S.project (g i) := rfl

theorem pi_le : ‖S.pi‖ ≤ 1 :=
  S.projection.mkContinuous_norm_le zero_le_one S.projection_le

theorem pi_valid (g : Gradient 2 W) (i : Fin 2) : S.pi g i ∈ S.valid :=
  S.project_valid (g i)

theorem pi_iota (g : Gradient 2 (ListSpace r)) (hg : ∀ i, g i ∈ S.valid) :
    S.pi (WithLp.toLp 2 fun i => S.iota (g i)) = g :=
  PiLp.ext fun i => S.project_iota _ (hg i)

end Summand
end Curvature.Optical.Bootstrap.Resolvent
