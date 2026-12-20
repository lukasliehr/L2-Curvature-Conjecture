import Curvature.Tensor.Vector.Basic

/-!
# Vector and one-form metric contractions

Part 2, Lemma 10.23 (`st:geometry:tensor-derivative-props`).
Vector tensors use the metric and one-form tensors use the inverse
metric, so pairing with the lowering of a vector is evaluation.
-/

open Module
open scoped Manifold ContDiff

namespace Curvature.Tensor

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem metricPair_oneForm (L : V ≃ₗ[ℝ] Dual ℝ V) (α β : Tensor V 0 1) :
    metricPair L 0 1 α β = oneFormEquiv V α (L.symm (oneFormEquiv V β)) := by
  have he (A : Tensor V 0 1) : A = elementary Fin.elim0 (fun _ ↦ oneFormEquiv V A) := by
    apply (oneFormEquiv V).injective
    simp
  rw [he α, he β]
  simp [metricPair_elementary]

theorem metricPair_vector_tensor (L : V ≃ₗ[ℝ] Dual ℝ V) (v w : Tensor V 1 0) :
    metricPair L 1 0 v w = L (vectorEquiv V v) (vectorEquiv V w) := by
  simpa only [LinearEquiv.symm_apply_apply] using
    metricPair_vector L (vectorEquiv V v) (vectorEquiv V w)

end Algebra

variable {E M H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {p : M} {g : BilinearField I M} (hg : SmoothMetric I g)

theorem metricPair_flat (v w : TangentSpace I p) :
    metricPair (hg.flat p) 1 0 ((vectorEquiv _).symm v) ((vectorEquiv _).symm w) = g p v w :=
  metricPair_vector _ v w

theorem metricPair_form_vector (α : Tensor (TangentSpace I p) 0 1) (v : TangentSpace I p) :
    metricPair (hg.flat p) 0 1 α ((oneFormEquiv _).symm (hg.flat p v)) = oneFormEquiv _ α v := by
  rw [metricPair_oneForm, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

theorem metricPair_sharp_vector (α : Tensor (TangentSpace I p) 0 1) (v : TangentSpace I p) :
    metricPair (hg.flat p) 1 0 ((vectorEquiv _).symm ((hg.flat p).symm (oneFormEquiv _ α)))
      ((vectorEquiv _).symm v) = oneFormEquiv _ α v := by
  rw [metricPair_vector, LinearEquiv.apply_symm_apply]

theorem metricPair_lowered (v w : TangentSpace I p) :
    metricPair (hg.flat p) 0 1 ((oneFormEquiv _).symm (hg.flat p v))
      ((oneFormEquiv _).symm (hg.flat p w)) = g p v w := by
  rw [metricPair_form_vector, LinearEquiv.apply_symm_apply, hg.flat_apply]

end Curvature.Tensor
