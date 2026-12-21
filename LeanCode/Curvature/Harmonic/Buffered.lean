import Curvature.Harmonic.Buffered.Derivative

/-!
# Metric and two-tensor estimates in a harmonic chart

For `st:fd036-1:buffered-chart-bounds` use the universal metric
constant `Ch` and take the tensor constant to be eight. The proof
only needs smoothness of the covariant two-tensor, so it applies in
particular to every smooth symmetric one.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Buffered

open RicciCoordinates (Mat Γ)
open Sobolev (axis Gradient)
open Extension.Ball.Density (D₁ D₂)
open DivCurl (arrayNorm arrayNorm_contract)

open Atlas (coefficients coordinateBasis)
local notation "I" => 𝓘(ℝ, X)
local notation "b₀" => Initial.basis
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {ε r : ℝ}
    {hg : IsRiemannian I g} (hχ : χ ∈ maximalAtlas I ∞ M)
    (hk : Atlas.SmoothEntries b₀ k) {y : X}

theorem chart_bounds [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (h : IsHarmonicChart hg p r ε χ) (hK : IsCompact (Harmonic.closedBall hg p r))
    (hreg : Atlas.SmoothEntries b₀ k) {P : ℝ} (hP : 0 ≤ P)
    (h₀ : eLpNorm (fun z => hg.tensorNorm (Tensor.ofFormField k z)) 4 (volumeMeasure hg) ≤
      ENNReal.ofReal (√P))
    (h₁ : eLpNorm (fun z => hg.tensorNorm (nabla hg k z)) 2 (volumeMeasure hg) ≤ ENNReal.ofReal P) :
    let G := metricMatrix χ g
    let K := metricMatrix χ k
    let μ := volume.restrict (ball (0:X) (r/4))
    Metric.closedBall (0:X) (r/2) ⊆ χ.target ∧
    (∀ y ∈ χ.target, ‖G y - 1‖ ≤ 2*ε ∧ ∀ v : X,
      1/2 * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G y *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ G y *ᵥ v.ofLp ≤ 2 * ‖v‖^2) ∧
    eLpNorm (D₁ G) 6 μ + eLpNorm (D₂ G) 2 (volume.restrict (ball 0 (r/2))) ≤
      ENNReal.ofReal (G₀ ε r) ∧
    eLpNorm (D₁ G) 4 μ ≤ ENNReal.ofReal (F₀ ε r) ∧
    eLpNorm K 4 μ ≤ ENNReal.ofReal (K₀ P) ∧
    eLpNorm (D₁ K) 2 μ ≤ ENNReal.ofReal (D₀ ε r P) := by
  intro G K μ
  refine ⟨half_ball h hK,fun y hy => ⟨close h hK hy,fun v => ?_⟩,
    metric_sum h hK,metric_four h hK,tensor_four h hK h₀,derivative_two hreg h hK hP h₀ h₁⟩
  rw [show G = _ from rfl,metric_quadratic,one_div]
  exact comparison h hK y hy v

end Curvature.Harmonic.Buffered
