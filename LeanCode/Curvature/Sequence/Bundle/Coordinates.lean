import Curvature.Sequence.Bundle.AtPoint
import Curvature.Sequence.Bundle.Components.Frame

/-!
# Coordinate formula for the bundle connection

In Definition 8.7 every old cotangent slot contributes one connection
term. The possibly nontrivial output bundle is differentiated by its
own connection.

See `st:sequence:bundle-setting`.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle

open Atlas Function

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]
local notation "I" => 𝓘(ℝ,E)
variable {i : ℕ} {p : M} {O : Set M} {g : BilinearField 𝓘(ℝ,E) M}
    {D : CovariantDerivative 𝓘(ℝ,E) A V}
variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
    {U : Field E V i} (hg : SmoothMetric 𝓘(ℝ,E) g) (D : CovariantDerivative 𝓘(ℝ,E) A V)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : OpenPartialHomeomorph M E}

def inChart (b : Basis ι ℝ E) (χ : OpenPartialHomeomorph M E) (U : Field E V i) (J : Fin i → ι) :=
  eval U (fun j => constantField χ (b (J j)))

omit [VectorBundle ℝ A V] in
theorem rate_coordinates (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (b : Basis ι ℝ E) (U : Field E V i) (a : ι) (J : Fin i → ι) :
    rate hg D U p (constantField χ (b a) p) (fun j => constantField χ (b (J j))) =
      D (inChart b χ U J) p (constantField χ (b a) p) -
        ∑ j : Fin i, ∑ k, b.dualBasis k (Chart.christoffel (coefficients χ g)
          (χ p) (b a) (b (J j))) • inChart b χ U (update J j k) p := by
  unfold rate
  apply congrArg (fun v => D (inChart b χ U J) p (constantField χ (b a) p) - v)
  apply Finset.sum_congr rfl
  intro j _
  rw [vectorDerivative_constantField hg hχ hp b,MultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [MultilinearMap.map_update_smul]
  apply congrArg (_ • ·)
  apply congrArg (U p)
  funext l
  by_cases hl : l = j
  · subst l
    simp
  · simp [hl]

end Curvature.Sequence.Bundle
