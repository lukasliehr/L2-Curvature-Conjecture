import Curvature.Green.MaximumPrinciple
import Curvature.Green.Conventions.Distance

/-!
# Lapse bound on a noncompact leaf

Lemma 13.16, `st:fd013-2:lapse-order`. The normalization at infinity is
a limit along the cocompact filter. No uniformity in the choice of leaf
or quantitative rate of approach to one is required.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Green

open Harmonic (X laplacian)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [PreconnectedSpace M] [NoncompactSpace M] {g : BilinearField I M} (hg : IsRiemannian I g)

/-- Positivity of the lapse and nonnegativity of its potential give
subharmonicity of the excess over one. -/
theorem lapse_order {m V : M → ℝ} (hm : ContMDiff I R ∞ m) (_hV : ContMDiff I R ∞ V)
    (hmpos : ∀ x, 0 < m x) (hVnonneg : ∀ x, 0 ≤ V x)
    (he : ∀ x, laplacian hg m x = V x * m x) (hlim : Tendsto m (cocompact M) (𝓝 1))
    (x : M) : m x ≤ 1 := by
  have hf : ContMDiff I R ∞ (fun y => m y - 1) := hm.sub contMDiff_const
  apply sub_nonpos.mp
  refine maximum_principle_of_laplacian hg hf ?_ ?_ x
  · intro y _
    rw [Harmonic.laplacian_sub_const,he]
    exact mul_nonneg (hVnonneg y) (hmpos y).le
  · intro δ hδ
    obtain ⟨K,hK,hout⟩ := (cocompact_iff m 1).mp hlim δ hδ
    exact ⟨K,hK,hK.ne_univ,fun y hy => (le_abs_self _).trans (hout y hy).le⟩

end Curvature.Green
