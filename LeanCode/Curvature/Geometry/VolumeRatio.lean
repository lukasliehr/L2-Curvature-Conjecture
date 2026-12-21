import Curvature.Introduction.VolumeRadius

/-!
# Restricting integral sizes and testing a lower volume ratio

Part 7, `st:fd036-1:restrict-size` and `st:fd036-1:volume-ratio`.
The size inequality includes infinite integrals. The volume test
uses extended distance, also on disconnected or empty manifolds.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold

namespace Curvature

theorem restrict_size {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {E F : Set A} (h : E ⊆ F) (f : A → ℝ≥0∞) {b : ℝ} (hb : 0 < b) :
    (∫⁻ x in E, f x ∂μ) ^ (1 / b) ≤ (∫⁻ x in F, f x ∂μ) ^ (1 / b) :=
  ENNReal.rpow_le_rpow (lintegral_mono_set h) (by positivity)

open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)

theorem volumeRadius.ofReal_le_iff {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {R b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal b ≤ volumeRadius hg R ↔
      ∀ p : M, ∀ s ∈ Ioc (0 : ℝ) R,
        ENNReal.ofReal (b * s^3) ≤ volumeMeasure hg (hg.spatialBall p s) := by
  simp only [volumeRadius.le_iff, ENNReal.ofReal_mul hb]

end Curvature
