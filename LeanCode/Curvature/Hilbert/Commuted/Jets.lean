import Curvature.Hilbert.Commuted.Parallel
import Curvature.ScalarRegion.ConnectionProducts.Jet
import Curvature.Geometry.CurvatureTensor

/-!
# Scalar and curvature jets on smooth spatial manifolds

The rank of a scalar jet is its order, including rank zero. We use
the actual intrinsic curvature tensor and its ambient jet convention
throughout Lemma 6.26.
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


def jet (w : M → ℝ) : (m : ℕ) → Field X M 0 m
  | 0 => scalar X w
  | m+1 => D (jet w m)

theorem jet_regular {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w) (m : ℕ) :
    Rg (jet hg w m) univ := by
  induction m with
  | zero => exact smooth_scalar b isOpen_univ hw.contMDiffOn
  | succ m ih => exact smooth_covariantDerivative hg.toSmoothMetric isOpen_univ ih

theorem jet_succ (w : M → ℝ) (m : ℕ) :
    jet hg w (m+1) = D (jet hg w m) := rfl

theorem curvature_succ (m : ℕ) :
    hg.jetTensor (m+1) = D (hg.jetTensor m) := by
  let ha : HasChartExtensions I I (id : M → M) := chartExtensions_of_smooth contMDiff_id
  rw [← ScalarRegion.ConnectionProducts.derivative_jet ha hg.toSmoothMetric b m,
    Cap.localDerivative_global ha hg.toSmoothMetric (hg.regular_jetTensor ha b m),
    Cap.derivative_eq_covariantDerivative]

theorem curvature_regular (m : ℕ) : Rg (hg.jetTensor m) univ := by
  induction m with
  | zero => exact hg.smooth_curvatureTensor b
  | succ m ih =>
    rw [curvature_succ hg]
    exact smooth_covariantDerivative hg.toSmoothMetric isOpen_univ ih

end Curvature.Hilbert.Commuted
