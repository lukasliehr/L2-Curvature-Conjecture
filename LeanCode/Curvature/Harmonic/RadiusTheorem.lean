import Curvature.Harmonic.RadiusTheorem.Estimate
import Curvature.Harmonic.SmallCarrier

/-!
# The three-dimensional interior harmonic H² radius

Theorem 17.64 (`sc:harmonic:radius-theorem`). The same numerical function
is used in every universe. Its inputs are a positive lower volume
parameter and an admissible positive tolerance. The size on the right
is the actual Ricci norm on the original radius-2R ball.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

universe u

namespace RadiusTheorem

theorem normalized (a : Parameters) :
    Normalized.{u} a.1.val a.2.val (constant a).val :=
  normalized_lift (normalized_small a)

theorem applies : Applies.{u} constant := by
  intro a M _ _ _ _ _ _ _ g hg p R hR hk hv
  exact estimate hg (normalized.{u} a) hk ⟨hR,a.1.property,hv⟩

end RadiusTheorem

open RadiusTheorem

/-- The constant is chosen before the manifold, centre and radius. -/
theorem radius_theorem :
    ∃ C : Parameters → Ioc (0:ℝ) 1, Applies.{u} C :=
  ⟨constant,applies⟩

/-- Direct application at a prescribed centre. -/
theorem radius_lower_bound {M : Type u} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {g : BilinearField 𝓘(ℝ, X) M}
    (hg : IsRiemannian 𝓘(ℝ, X) g) {v ε R : ℝ} {p : M}
    (hv : 0 < v) (he : ε ∈ Ioc (0:ℝ) LimitNotation.ε₁) (hR : 0 < R)
    (hk : hg.LengthComplete ∨ IsCompact (closedBall hg p (2*R)))
    (hb : ∀ q : M, ∀ s ∈ Ioc (0:ℝ) (2*R), hg.spatialBall q s ⊆ hg.spatialBall p (2*R) →
      ENNReal.ofReal (v * s^3) ≤ volumeMeasure hg (hg.spatialBall q s)) :
    let P := ricciSize hg (hg.spatialBall p (2*R))
    P < ⊤ ∧ ENNReal.ofReal ((constant (⟨v,hv⟩,⟨ε,he⟩)).val * R / (1 + R * P.toReal^2)) ≤
      radius hg ε p :=
  applies (⟨v,hv⟩,⟨ε,he⟩) M g hg p R hR hk hb

end Curvature.Harmonic
