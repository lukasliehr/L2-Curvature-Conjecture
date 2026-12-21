import Curvature.Geometry.BorelNorm.Along
import Curvature.Geometry.BorelNorm.Jets

/-!
# Measurable squared norms of geometric tensors

Applications of `st:fd008-1:borel-norm` to `st:sequence:scaling`. The
observer contracts the ambient curvature jets before any integration
over the slice. The two intrinsic families use the induced metric.
-/

open Filter Module Set MeasureTheory
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature

variable {E H M N ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    [TopologicalSpace N] {j : N → M} {p : ℕ}

variable {g : BilinearField I M} {b : Basis ι ℝ E}
    {F : ∀ x : M, Tensor (TangentSpace I x) 0 p}

namespace IsRiemannian

theorem continuous_tensorNorm_regular (hg : IsRiemannian I g)
    (hF : Coarea.RegularTensor I b ∞ F) : Continuous fun x => hg.tensorNorm (F x) :=
  BorelNorm.continuous_along (j := id) continuous_id b hg.flat F hg.symm
    (BorelNorm.continuous_flat hg.toSmoothMetric continuous_id b)
    (BorelNorm.continuous_components continuous_id hF)

variable [MeasurableSpace M] [OpensMeasurableSpace M]

theorem measurable_tensorNorm_sq (hg : IsRiemannian I g)
    (hF : Coarea.RegularTensor I b ∞ F) :
    Measurable fun x => ENNReal.ofReal (hg.tensorNorm (F x) ^ 2) :=
  (ENNReal.continuous_ofReal.comp ((hg.continuous_tensorNorm_regular hF).pow 2)).measurable

theorem measurable_ricciJet_sq (hg : IsRiemannian I g)
    (ha : HasChartExtensions I I (id : M → M)) (k : ℕ) :
    Measurable fun x => ENNReal.ofReal (hg.tensorNorm (hg.ricciJetTensor k x) ^ 2) :=
  hg.measurable_tensorNorm_sq (hg.regular_ricciJetTensor ha (finBasis ℝ E) k)

end IsRiemannian

namespace IsLorentzian

variable {T : ∀ x, TangentSpace I (j x)}

theorem continuous_observerNorm_regular (hg : IsLorentzian I g)
    (hj : Continuous j) (ht : ∀ x, g (j x) (T x) (T x) = -1)
    (hn : ∀ a, ContinuousOn (fun x => chartD I a (j x) (T x)) (j ⁻¹' (extChartAt I a).source))
    (hF : Coarea.RegularTensor I b ∞ F) :
    Continuous fun x => hg.observerNorm (ht x) (F (j x)) :=
  BorelNorm.continuous_along hj b (fun x => hg.observerFlat (ht x)) (fun x => F (j x))
    (fun x => hg.observerFlat_symm (ht x)) (BorelNorm.continuous_observerFlat hg hj ht hn b)
    (BorelNorm.continuous_components hj hF)

variable [MeasurableSpace N] [OpensMeasurableSpace N]

theorem measurable_jet_sq (hg : IsLorentzian I g)
    (ha : HasChartExtensions I I (id : M → M)) (hj : Continuous j)
    (ht : ∀ x, g (j x) (T x) (T x) = -1)
    (hn : ∀ a, ContinuousOn (fun x => chartD I a (j x) (T x)) (j ⁻¹' (extChartAt I a).source))
    (k : ℕ) :
    Measurable fun x => ENNReal.ofReal (hg.observerNorm (ht x) (hg.jetTensor k (j x)) ^ 2) :=
  (ENNReal.continuous_ofReal.comp ((hg.continuous_observerNorm_regular hj ht hn
    (hg.regular_jetTensor ha (finBasis ℝ E) k)).pow 2)).measurable

end IsLorentzian
end Curvature
