import Curvature.Tensor.Vector.Derivative
import Curvature.Tensor.Vector.Pairing

/-!
# The vector and divergence identifications

Part 2, Definition 10.22 (`st:geometry:tensor-derivative`) and Lemma 10.23
(`st:geometry:tensor-derivative-props`). `vectorFieldEquiv` and `ofVector`
are inverse changes of representation. Tensor divergence and the trace
in the geometric integration-by-parts theorem agree on every open set.
-/

open Module Set
open scoped Manifold ContDiff

namespace Curvature.Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [Fintype ι] [DecidableEq ι] {U : Set M} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} (b : Basis ι ℝ E)
local notation "I₀" => 𝓘(ℝ, E)

theorem contract_covariantDerivative_eq_divergence (hg : SmoothMetric I₀ g)
    {F : Field E M 1 0} (ho : IsOpen U) (hp : p ∈ U) (hF : RegularOn b ∞ F U) :
    scalarEquiv _ (contract 0 0 (covariantDerivative b hg F p)) =
      hg.divergence (vectorFieldEquiv E M F) p := by
  have hX := (regularOn_vectorFieldEquiv_iff b (k := ∞) (by simp) ho F).mpr hF
  have he := contract_covariantDerivative_ofVector b hg
    ((hX.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  rw [ofVector_vectorFieldEquiv] at he
  exact he

theorem smooth_vectorFieldEquiv {F : Field E M 1 0} (ho : IsOpen U)
    (hF : RegularOn b ∞ F U) : SmoothOn (vectorFieldEquiv E M F) U :=
  (regularOn_vectorFieldEquiv_iff b (k := ∞) (by simp) ho F).mpr hF

end Curvature.Tensor
