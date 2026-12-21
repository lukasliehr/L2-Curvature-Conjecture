import Curvature.Weighted.WeakCalculus.Classical
import Curvature.Weighted.Spaces

/-!
# Classical coordinate jets in the multi-index Sobolev norm

Lemma 27.53 (`st:fd029-6:weak-jets`). The order-zero term and all
higher terms use the same compact-test convention. Their global norm
is the finite square sum with each multi-index counted once.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Einstein

open Weighted (X Region Index JetIndex LocalL2 LocalSobolev MemSobolev derivative
  unweightedNorm unweightedNorm_finite_iff unweightedNorm_sq vol)
open Sobolev (HasWeakPartial directional coordinateDirections axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Weighted.Region} {m : ℕ} {f : X → E}

theorem weak_jets (hf : ContDiffOn ℝ m f Ω) :
    LocalSobolev Ω m f ∧
    (∀ α : JetIndex m,
      HasWeakPartial Ω α.val f (directional (coordinateDirections α.val) f) ∧
      LocalL2 Ω (directional (coordinateDirections α.val) f) ∧
      derivative Ω α.val f =ᵐ[vol Ω] directional (coordinateDirections α.val) f) ∧
    (MemSobolev Ω m f ↔ ∀ α : JetIndex m,
      eLpNorm (directional (coordinateDirections α.val) f) 2 (vol Ω) < ⊤) ∧
    unweightedNorm Ω m f ^ 2 = ∑ α : JetIndex m,
      eLpNorm (directional (coordinateDirections α.val) f) 2 (vol Ω) ^ 2 := by
  letI := FiniteDimensional.complete ℝ E
  have hw (α : JetIndex m) := Sobolev.classical_weak hf α.val (Sobolev.mem_indices.mp α.property)
  have he (α : JetIndex m) := Weighted.derivative_unique (hw α).1
  have hl := Weighted.classical_localSobolev hf
  refine ⟨hl,fun α => ⟨(hw α).1,(hw α).2,he α⟩,?_,?_⟩
  · rw [MemSobolev,and_iff_right hl,unweightedNorm_finite_iff]
    exact forall_congr' fun α => by rw [eLpNorm_congr_ae (he α)]
  · rw [unweightedNorm_sq,Weighted.unweightedSq]
    exact Finset.sum_congr rfl fun α _ => congrArg (· ^ 2) (eLpNorm_congr_ae (he α))

theorem memSobolev_of_jets (hf : ContDiffOn ℝ m f Ω)
    (h : ∀ α : JetIndex m, MemLp (directional (coordinateDirections α.val) f) 2 (vol Ω)) :
    MemSobolev Ω m f :=
  (weak_jets hf).2.2.1.mpr fun α => (h α).2

end Curvature.Einstein
