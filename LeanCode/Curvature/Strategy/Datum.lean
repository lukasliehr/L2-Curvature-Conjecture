import Curvature.Strategy.Slab
import Curvature.Introduction.Development.Datum
import Curvature.Reduction.SmallData

/-!
# The leaves of a framed slab as initial data

Item (S2) of `st:strategyoftheproof:setting`. A connected leaf with its induced metric and
second fundamental form is a complete maximal vacuum datum.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

open Harmonic (X)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u
variable (S : Slab.{u})

theorem constraints (s : S.J) : Initial.Constraints (S.riemannian s) (S.k s) :=
  fun p => ⟨(S.maximal.level s).maximal p,(S.maximal.maximal_vacuum s).initial_divergence p,
    (S.maximal.maximal_vacuum s).scalar_eq_kLength_sq p⟩

/-- The labels of this datum are the points of the full leaf. -/
def datum (s : S.J) (hc : ConnectedSpace (S.Leaf s)) : MaximalData.{u} where
  M := S.Leaf s
  connected := hc
  g := S.h s
  metric := S.riemannian s
  complete := (S.maximal.level s).complete
  k := S.k s
  regular := (Tensor.regularOn_ofFormField_iff _).mp
    ((S.maximal.maximal_vacuum s).k_smooth Initial.basis)
  symmetric := (S.maximal.maximal_vacuum s).second_symmetric
  constraints := S.constraints s

/-- The flow makes every leaf connected once one leaf is. -/
theorem connected (hc : ConnectedSpace (S.Leaf S.zero)) (s : S.J) : ConnectedSpace (S.Leaf s) :=
  (S.flow s).surjective.connectedSpace (S.flow s).continuous

end Curvature.Strategy.Slab
