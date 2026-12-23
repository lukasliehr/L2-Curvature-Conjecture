import Curvature.Introduction.Size.Ricci
import Curvature.Recovery.TimeWord.LeafCurvature

/-!
# Conversion for the jets in the intrinsic size of a leaf

Lemma `st:a25-cap-data:conversion` for the tensors `∇^n Ric(g)` and `∇^n k` in the form in which
`IsRiemannian.intrinsicSize` uses them, on a leaf modelled on `ℝ³`.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery.Conversion

open Connection (Level Setting)
open Connection.Words (composite)
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)
  {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N] {s : ℝ} {j : N → M}
  (L : Level I 𝓘(ℝ,X) t s j)

/-- The second form as the tensor of the intrinsic size. -/
theorem secondTensor_eq : secondTensor C 𝓘(ℝ,X) j = Tensor.ofFormField (C.leafK 𝓘(ℝ,X) j) := rfl

theorem jets_ricci (n : ℕ) : (Cap.jets L.atlas (C.spatial L).toSmoothMetric
    ((C.spatial L).regular_ricciJetTensor L.atlas Initial.basis 0) n).val =
      (C.spatial L).ricciJetTensor n :=
  (C.spatial L).covJets_ricci n

theorem jets_second (n : ℕ)
    (hk : Coarea.RegularTensor 𝓘(ℝ,X) Initial.basis ∞ (Tensor.ofFormField (C.leafK 𝓘(ℝ,X) j))) :
    (Cap.jets L.atlas (C.spatial L).toSmoothMetric (C.regular_leafK L Initial.basis) n).val =
      (C.spatial L).covJets hk n := rfl

end Curvature.Recovery.Conversion
