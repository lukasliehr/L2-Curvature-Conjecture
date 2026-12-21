import Curvature.Sequence.Bundle.AtPoint

/-!
# Smoothness of the covariant expression on local fields

The first term differentiates one section of the original bundle.
Each subtracted term evaluates on the Levi-Civita derivative of one
test field. Only local smoothness on the open domain is needed.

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

theorem rate_regular (hD : Current.SmoothConnection D)
    (hU : Regular A ∞ O U) (ho : IsOpen O)
    {X : Vector E M} {Y : Fin i → Vector E M}
    (hX : SmoothOn X O) (hY : ∀ j, SmoothOn (Y j) O) :
    ContMDiffOn I ((I).prod 𝓘(ℝ,A)) ∞
      (fun p => TotalSpace.mk' A p (rate hg D U p (X p) Y)) O := by
  let Z (j : Fin i) := eval U (update Y j (hg.cov X (Y j)))
  have hs (j) : ContMDiffOn I ((I).prod 𝓘(ℝ,A)) ∞ (T% (Z j)) O :=
    hU O Subset.rfl ho _ (smooth_update hY j (hg.cov_smooth ho hX (hY j)))
  have hm : ContMDiffOn I ((I).prod 𝓘(ℝ,A)) ∞ (T% (fun p => ∑ j, Z j p)) O :=
    ContMDiffOn.sum_section (s := Finset.univ) (t := Z) (fun j _ => hs j)
  have he := Current.smooth_along D (hD O ho) (hU O Subset.rfl ho Y hY) hX
  apply (he.sub_section hm).congr
  intro p _
  apply congrArg (TotalSpace.mk' A p)
  simp only [rate,Pi.sub_apply,Z,eval,update_at,Current.along,SmoothMetric.cov]

end Curvature.Sequence.Bundle
