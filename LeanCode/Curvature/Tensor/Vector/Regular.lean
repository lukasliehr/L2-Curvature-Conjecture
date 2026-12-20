import Curvature.Tensor.Vector.Basic

/-!
# Vector fields and tensor component regularity

Part 2, Definition 10.22 (`st:geometry:tensor-derivative`). The one upper
component in each chart is the ordinary coordinate of the tangent vector.
A finite basis expansion inverts this identity on every open domain.
-/

open Filter Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace Curvature.Tensor

open Atlas

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [Fintype ι] [DecidableEq ι]
    {χ : OpenPartialHomeomorph M E} {X : TangentField E M}
    {U : Set M} {p : M} (b : Basis ι ℝ E)
local notation "I₀" => 𝓘(ℝ, E)

theorem inChart_ofVector (hχ : χ ∈ maximalAtlas I₀ ∞ M) {y : E} (hy : y ∈ χ.target)
    (X : TangentField E M) (i : Fin 1 → ι) (j : Fin 0 → ι) :
    inChart b χ (ofVector X) i j y = b.dualBasis (i 0) (vectorCoords χ X y) := by
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hy
  rw [inChart_apply b hχ hp, ofVector_apply, vector_components,
    dual_coordinateBasis hχ hp, vectorCoords_apply hχ hp]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Every finite order and smoothness are preserved in both directions. -/
theorem regularOn_ofVector_iff {k : ℕ∞ω} (hk : k + 1 ≤ ∞) (ho : IsOpen U) :
    RegularOn b k (ofVector X) U ↔ ContMDiffOn I₀ (I₀).tangent k (T% X) U := by
  rw [Atlas.regularOn_iff_coords hk ho]
  constructor
  · intro h χ hχ
    have hc : ContDiffOn ℝ k
        (fun y ↦ ∑ i, inChart b χ (ofVector X) (fun _ ↦ i) Fin.elim0 y • b i)
        (χ.target ∩ χ.symm ⁻¹' U) :=
      ContDiffOn.sum fun i _ ↦ (h χ hχ _ _).smul contDiffOn_const
    refine hc.congr fun y hy ↦ ?_
    simp only [inChart_ofVector b hχ hy.1, Basis.dualBasis_apply, b.sum_repr]
  · intro h χ hχ i j
    have hc := (b.dualBasis (i 0)).toContinuousLinearMap.contDiff.comp_contDiffOn (h χ hχ)
    exact hc.congr fun y hy ↦ inChart_ofVector b hχ hy.1 X i j

theorem regularOn_vectorFieldEquiv_iff {k : ℕ∞ω} (hk : k + 1 ≤ ∞) (ho : IsOpen U)
    (F : Field E M 1 0) :
    ContMDiffOn I₀ (I₀).tangent k (T% (vectorFieldEquiv E M F)) U ↔ RegularOn b k F U := by
  rw [← regularOn_ofVector_iff b hk ho, ofVector_vectorFieldEquiv]

theorem smoothOn_ofVector_iff (ho : IsOpen U) :
    RegularOn b ∞ (ofVector X) U ↔ SmoothOn X U :=
  regularOn_ofVector_iff b (by simp) ho

end Curvature.Tensor
