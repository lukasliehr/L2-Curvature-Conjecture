import Curvature.Registration.Prefix.Initial.Labels
import Curvature.Sequence.InitialHierarchy

/-!
# Products in the initial hierarchy

Lemma 130.6 (`st:fd195-1:initial`). The zero-offset hierarchy on
the actual scaled labels gives a homogeneous product estimate,
including when either index or the zeroth size vanishes.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.PhysicalPrefix
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {K v₀ T₀ η r : ℝ} {m j u v : ℕ} (P : PhysicalPrefix K v₀ T₀ η r m)
attribute [local instance] Temporal.Space.leaf_countable

def productFactor (j : ℕ) := Sequence.InitialHierarchy.L j ^ 2

theorem productFactor_ge (j : ℕ) : 1 ≤ productFactor j :=
  one_le_pow₀ (Sequence.InitialHierarchy.one_le_L j)

theorem initial_product (hj : 1 ≤ j) (hm : j ≤ m) (huv : u+v ≤ j) :
    P.Q u * P.Q v ≤ productFactor j * P.Q 0 * P.Q (u+v) :=
  Sequence.InitialHierarchy.intrinsic_product P.scaled_initial.spatial
    (P.scaled_initial.k_smooth Initial.basis) P.scaled_complete hj (P.Qₑ_finite hm) huv

end Curvature.Registration.PhysicalPrefix
