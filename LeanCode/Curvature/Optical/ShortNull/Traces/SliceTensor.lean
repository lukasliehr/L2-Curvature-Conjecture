import Curvature.Geometry.IsometricPullbacks.Algebra
import Curvature.Optical.ShortNull.Leaves
import Curvature.Optical.ShortNull.Slab.Length

/-!
# Slices of tensors on the kernel of the time differential

For `st:short-null:fixed:traces`(2). The tangent space of a slice is the kernel of `dt`. A tensor
of the bundle `ker dt` over the slab thus restricts to a tensor field on each slice, and its
length for the ambient metric is the length for the induced metric.
-/

open Set Manifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g}
    (h : Dispersive.TimeSlab (V := V) I g J t P j o) {a b : ℕ}
local notation "S" => 𝓘(ℝ,V)

/-- Tensors with `a` vector and `b` covector slots in the kernel of `dt`. -/
abbrev LeafTensor (_h : Dispersive.TimeSlab (V := V) I g J t P j o) (a b : ℕ) :=
  ∀ p : M, Tensor ((Ambient.ofTimeSlab _h).leafSpace p) a b

omit [FiniteDimensional ℝ V] in
/-- The tangent space of a slice as the kernel of `dt`. -/
def leafTangent (r : J) (z : P r) :
    TangentSpace S z ≃ₗ[ℝ] (Ambient.ofTimeSlab h).leafSpace (j r z) :=
  (LinearEquiv.ofInjective (mfderiv S I (j r) z).toLinearMap (h.immersion r z)).trans
    (LinearEquiv.ofEq _ _ (h.tangent_eq_ker r z))

omit [FiniteDimensional ℝ V] in
theorem leafTangent_apply (r : J) (z : P r) (v : TangentSpace S z) :
    (leafTangent h r z v : TangentSpace I (j r z)) = mfderiv S I (j r) z v := rfl

omit [FiniteDimensional ℝ V] in
/-- The restriction of a tensor on `ker dt` to a slice. -/
def sliceTensor (U : LeafTensor h a b) (r : J) : Tensor.Field V (P r) a b := fun z =>
  IsometricPullback.fibre (leafTangent h r z) a b (U (j r z))

/-- The square-sum length of a tensor on `ker dt`. -/
def leafLength (U : LeafTensor h a b) (p : M) : ℝ :=
  Tensor.metricNorm ((Ambient.ofTimeSlab h).flatOn p ((Ambient.ofTimeSlab h).leafSpace p)) (U p)

theorem leafLength_slice (U : LeafTensor h a b) (r : J) (z : P r) :
    leafLength h U (j r z) = (h.slice_metric r).tensorNorm (sliceTensor h U r z) := by
  letI := tangent_finite S z
  obtain ⟨B,hB⟩ := (h.slice_metric r).exists_ortho z
  have hb (i k) : (h.slice_metric r).flat z (B i) (B k) = if i = k then 1 else 0 := hB i k
  have hc (i k) : (Ambient.ofTimeSlab h).flatOn (j r z) _ (B.map (leafTangent h r z) i)
      (B.map (leafTangent h r z) k) = if i = k then 1 else 0 := by
    rw [Ambient.leaf_metric]
    exact hb i k
  letI : FiniteDimensional ℝ ((Ambient.ofTimeSlab h).leafSpace (j r z)) :=
    (B.map (leafTangent h r z)).finiteDimensional_of_finite
  rw [leafLength,IsRiemannian.tensorNorm,Tensor.metricNorm_ortho hb,Tensor.metricNorm_ortho hc,
    sliceTensor,IsometricPullback.components_fibre]

end Curvature.Optical.ShortNull
