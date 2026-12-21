import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measurable extension from a subspace

Lemma 30.3 (`st:xb-032:constant-extension`). The default value on the
complement can be any prescribed element of the target measurable space.
-/

open Set

namespace Curvature.Coarea

theorem constant_extension {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {S : Set X} (hs : MeasurableSet S) {f : S → Y} (hf : Measurable f) (c : Y) :
    let F := Function.extend Subtype.val f (fun _ => c)
    Measurable F ∧ (∀ x : S, F x = f x) ∧ ∀ x ∉ S, F x = c := by
  refine ⟨(MeasurableEmbedding.subtype_coe hs).measurable_extend hf measurable_const,
    Subtype.val_injective.extend_apply f _,fun x hx => Function.extend_apply' _ _ _ ?_⟩
  rintro ⟨z,rfl⟩
  exact hx z.property

end Curvature.Coarea
