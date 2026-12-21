import Curvature.Registration.Prefix.Initial.Ambient
import Curvature.Registration.Prefix.Initial.Product

/-!
# Normalized initial budgets

Lemma 130.6 (`st:fd195-1:initial`). Both factors are fixed before
the prefix and are valid simultaneously for every permitted top
order. No positivity of the initial norm is required.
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

theorem initial_budgets :
    0 ≤ P.Q 0 ∧ P.Q 0 ≤ η ∧
    (∀ i j : ℕ, i ≤ j → j ≤ m → P.Q i ≤ P.Q j) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ m →
      1 ≤ initialFactor j P.positive ∧ 1 ≤ productFactor j ∧
      P.h j P.start ≤ initialFactor j P.positive * P.Q j ∧
      ∀ u v : ℕ, u+v ≤ j → P.Q u * P.Q v ≤ productFactor j * P.Q 0 * P.Q (u+v) :=
  ⟨P.Q_nonneg _,P.Q_zero,fun _ _ => P.Q_mono,fun j hj hm =>
    ⟨initialFactor_ge j P.positive,productFactor_ge j,P.initial_ambient hj hm,
      fun _ _ => P.initial_product hj hm⟩⟩

end Curvature.Registration.PhysicalPrefix
