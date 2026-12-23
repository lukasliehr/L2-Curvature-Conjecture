import Curvature.Showcase.Data.Volume
import Curvature.Showcase.Coordinates.Slice

/-!
# The `L²` norms of the covariant derivatives

The pointwise squares `|∇ʲ Ric|²` and `|∇ʲ k|²` of the showcase are the squares of the intrinsic
tensor norms of the library. Together with the comparison of the volumes this identifies the `L²`
norms on a Riemannian three-manifold.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section

universe u

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (g : Metric S) (h : IsRiemannian 𝓘₃ g.inner) (k : Tensor2 S)

theorem L2_ricciSq (j : ℕ) : L2 g (ricciSq g · j) = h.tensorL2 (h.ricciJetTensor j) :=
  L2_eq_tensorL2 g h _ fun x => ricciSq_eq g h x j

theorem L2_tensorSq (hk : Coarea.RegularTensor 𝓘₃ Initial.basis ∞ (Tensor.ofFormField k)) (j : ℕ) :
    L2 g (tensorSq g k · j) = h.tensorL2 (h.covJets hk j) :=
  L2_eq_tensorL2 g h _ fun x => tensorSq_eq g h k hk x j

end Curvature.Showcase
