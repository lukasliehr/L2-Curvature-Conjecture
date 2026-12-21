import Curvature.Introduction.Size.Jets
import Curvature.Tensor.Derivative

/-!
# Iterated derivatives of smooth covariant fields

Use the original first-slot convention at every order. The jets
are smooth on every chart, as required by the product rule.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Tensor
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s t : ℕ}
local notation "b₀" => Initial.basis
local notation "Reg" => Tensor.RegularOn b₀ ∞
local notation "D" => Tensor.covariantDerivative b₀ hg.toSmoothMetric

theorem jets_regular {T : Field X M 0 t} (hT : Reg T univ) (j : ℕ) :
    Reg (hg.covJets hT.coarea j) univ := by
  induction j with
  | zero => exact hT
  | succ j ih =>
    rw [hg.covJets_succ hT.coarea j]
    exact smooth_covariantDerivative hg.toSmoothMetric isOpen_univ ih

end Curvature.Hilbert
