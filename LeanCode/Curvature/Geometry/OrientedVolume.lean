import Curvature.Geometry.OrientedVolume.Smooth
import Curvature.Geometry.OrientedVolume.Normalization

/-!
# Normalized volume in an oriented normal product

Lemma `st:fm010-3:volume-form`. The alternating metric volume is
smooth in the full maximal atlas. The product-chart formula holds
in every chart of the given positive spatial atlas, and normalization
on positive orthonormal spatial bases characterizes the form.
-/

open Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.NormalFoliation.OrientedVolume

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {I : Opens ℝ}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)

/-- The unique volume form is `volume d b a`, given in coordinates by `formula`.
Its characterization uses only the unit normal and the oriented spatial metric. -/
theorem existsUnique (d : Data (E := E) I M) (b : Basis (Fin 3) ℝ E) (a : PositiveAtlas E M) :
    ∃! ε : ∀ q : I × M, AlternatingMap ℝ (TangentSpace A q) ℝ (Fin 4),
      Tensor.RegularOn (timeFirst b) ∞ (field ε) univ ∧
      ∀ (q : I × M) (f : Basis (Fin 3) ℝ (TangentSpace S q.2)), Positive b a f →
        Observer.OrthoFrame (d.h q.1 q.2).toBilinForm f → ε q (frame d q f) = 1 := by
  refine ⟨volume d b a,⟨smooth d b a _,fun q _ => normalized d b a q⟩,?_⟩
  intro ε hε
  funext q
  exact unique_at d b a q (ε q) (hε.2 q)

end Curvature.NormalFoliation.OrientedVolume
