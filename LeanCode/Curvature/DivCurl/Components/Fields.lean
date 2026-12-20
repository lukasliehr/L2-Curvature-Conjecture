import Curvature.DivCurl.Vacuum
import Curvature.Tensor.Derivative.Field

/-!
# Second-form arrays of the actual vacuum data

For `st:weighted-divcurl:components`, both the components of the second
form and its first covariant derivative use the same spatial frame.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}

def kBlock (b : Frame h.spatial p) : Block :=
  tensorBlock b.val (Tensor.ofFormField h.k p)

def dkArray (b : Frame h.spatial p) : ThreeArray Spatial :=
  tensorThree b.val (Tensor.covariantDerivative (finBasis ℝ E) h.spatial.toSmoothMetric
    (Tensor.ofFormField h.k) p)

theorem kBlock_apply (b : Frame h.spatial p) (i l : Spatial) :
    h.kBlock b i l = h.k p (b.val i) (b.val l) := by
  letI := tangent_finite 𝓘(ℝ, E) p
  rw [kBlock, Tensor.ofFormField, tensorBlock_ofBilinear]
  rfl

theorem kBlock_norm (b : Frame h.spatial p) :
    h.spatial.tensorNorm (Tensor.ofFormField h.k p) = blockNorm (h.kBlock b) :=
  tensorNorm_block (b := b.val) (L := h.spatial.flat p) (fun i j ↦ b.property i j) _

theorem dkArray_norm (b : Frame h.spatial p) :
    h.spatial.tensorNorm (Tensor.covariantDerivative (finBasis ℝ E) h.spatial.toSmoothMetric
      (Tensor.ofFormField h.k) p) = threeNorm (h.dkArray b) :=
  tensorNorm_three (b := b.val) (L := h.spatial.flat p) (fun i j ↦ b.property i j) _

end Curvature.DivCurl.MaximalVacuum
