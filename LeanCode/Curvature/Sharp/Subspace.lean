import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Almost everywhere restriction to a subspace

Lemma 23.5 (`st:fm025-1:subspace-measurable`). Restrict the given
function where it belongs to the subspace and use zero elsewhere.
The embedding criterion for a.e. strong measurability works even
when the subspace is not closed.
-/

open Filter MeasureTheory

namespace Curvature.Sharp.Subspace

theorem measurable {X B 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup B] [Semiring 𝕜] [Module 𝕜 B]
    (Y : Submodule 𝕜 B) {u : X → B} (hu : AEStronglyMeasurable u μ)
    (hy : ∀ᵐ x ∂μ, u x ∈ Y) :
    ∃ v : X → Y, AEStronglyMeasurable v μ ∧ (fun x => (v x).val) =ᵐ[μ] u := by
  classical
  let v : X → Y := fun x => if h : u x ∈ Y then ⟨u x,h⟩ else 0
  have he : (fun x => (v x).val) =ᵐ[μ] u := hy.mono fun x hx => by simp [v,hx]
  exact ⟨v,Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
    (hu.congr he.symm),he⟩

end Curvature.Sharp.Subspace
