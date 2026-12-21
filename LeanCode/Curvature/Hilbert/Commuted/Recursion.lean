import Curvature.Hilbert.Commuted.Step

/-!
# The scalar commutation identity in every order

At each stage the existing terms produce their two successors,
with one new derivative assigned to one or the other input.
The remaining terms are the single commutation at the current rank.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Hilbert.Commuted
open Tensor Tensor.WeightedContractions
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s t u : ℕ} {p : M}
local notation "b" => Initial.basis
local notation "Rg" => Tensor.RegularOn b ∞
local notation "D" => Tensor.covariantDerivative b hg.toSmoothMetric

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] tangent
open Harmonic (laplacian)
variable {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w)

def terms : (m : ℕ) → List (Term m)
  | 0 => []
  | m+1 => advance (terms m) ++ extra m

include hw

theorem laplace_jet_regular (m : ℕ) : Rg (jet hg (laplacian hg w) m) univ := by
  induction m with
  | zero =>
    rw [jet,← rough_scalar hg hw]
    exact rough_regular hg (smooth_scalar b isOpen_univ hw.contMDiffOn)
  | succ m ih => exact smooth_covariantDerivative hg.toSmoothMetric isOpen_univ ih

theorem rough_jet (m : ℕ) :
    rough hg (jet hg w m) = jet hg (laplacian hg w) m - total hg w (terms m) := by
  induction m with
  | zero =>
    rw [terms,total,List.map_nil,List.sum_nil,sub_zero]
    exact rough_scalar hg hw
  | succ m ih =>
    have hh := step_extra hg hw m
    rw [ih,derivative_sub hg (laplace_jet_regular hg hw m) (total_regular hg hw _),
      derivative_total hg hw] at hh
    rw [terms,total_append,jet_succ hg (laplacian hg w)]
    rw [sub_eq_iff_eq_add.mp hh]
    abel

end Curvature.Hilbert.Commuted
