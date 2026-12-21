import Curvature.Sequence.Bundle.Components.Frame
import Curvature.Sequence.Bundle.Components.Section
import Curvature.Sequence.Bundle.Components.Connection

/-!
# Smoothness of bundle-valued forms in components

Definition `st:sequence:bundle-setting`, items (1) and (2). In an
arbitrary base chart the tangent frame used to evaluate a form and
the trivialization used to read its output need only overlap. The
criterion includes rank zero and all finite orders of regularity.
-/

open Filter Module Set IsManifold Bundle FiberBundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle
open Atlas

variable {E M A ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V] [ContMDiffVectorBundle ∞ A V 𝓘(ℝ,E)]
    {k : ℕ∞ω} {O : Set M} {i : ℕ} {U : Field E V i}

local notation "I" => 𝓘(ℝ,E)
local notation "B" => ModelWithCorners.prod I 𝓘(ℝ,A)

theorem regular_iff_scalar_components (b : Basis ι ℝ E) (c : Basis κ ℝ A)
    (hk : k + 1 ≤ ∞) (ho : IsOpen O) :
    Regular A k O U ↔
      ∀ χ ∈ maximalAtlas I ∞ M, ∀ J : Fin i → ι,
      ∀ e : Trivialization A (TotalSpace.proj : TotalSpace A V → M),
      ContMDiffOn B B ∞ e e.source → ∀ j,
        let u := eval U (fun l => constantField χ (b (J l)))
        ContDiffOn ℝ k (fun y => c.repr (e ((T% u) (χ.symm y))).2 j)
          (χ.target ∩ χ.symm ⁻¹' (O ∩ e.baseSet)) := by
  have hk' : k ≤ ∞ := le_trans le_self_add hk
  rw [regular_iff_components b hk ho]
  constructor
  · intro h χ hχ J e he j
    have hc := (section_iff_components c hk' (ho.inter χ.open_source)).mp (h χ hχ J) χ hχ e he j
    exact hc.mono fun y hy => ⟨hy.1,⟨hy.2.1,χ.map_target hy.1⟩,hy.2.2⟩
  intro h χ hχ J
  exact section_of_components c hk' ho hχ (h χ hχ J)

end Curvature.Sequence.Bundle
