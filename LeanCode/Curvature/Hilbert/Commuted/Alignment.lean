import Curvature.Hilbert.Commuted.Jets

/-!
# Scalar jet alignment

A scalar field starts in rank zero. The only difference between
the two descriptions of its jets is the indexing by 0 + m or m.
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

private theorem derivative_heq {P : Field X M 0 r} {Q : Field X M 0 s}
    (h : r = s) (he : HEq P Q) : HEq (D P) (D Q) := by
  subst s
  rw [eq_of_heq he]

private theorem norm_heq {P : Field X M 0 r} {Q : Field X M 0 s}
    (h : r = s) (he : HEq P Q) (p : M) : hg.tensorNorm (P p) = hg.tensorNorm (Q p) := by
  subst s
  rw [eq_of_heq he]

variable {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w)

theorem scalar_alignment (m : ℕ) :
    HEq (hg.covJets (smooth_scalar b isOpen_univ hw.contMDiffOn).coarea m) (jet hg w m) := by
  induction m with
  | zero => exact HEq.rfl
  | succ m ih =>
    rw [hg.covJets_succ,jet_succ]
    exact derivative_heq hg (Nat.zero_add _) ih

theorem norm_covJets_scalar (m : ℕ) (p : M) :
    hg.tensorNorm (hg.covJets (smooth_scalar b isOpen_univ hw.contMDiffOn).coarea m p) =
      hg.tensorNorm (jet hg w m p) :=
  norm_heq hg (Nat.zero_add _) (scalar_alignment hg hw m) p

end Curvature.Hilbert.Commuted
