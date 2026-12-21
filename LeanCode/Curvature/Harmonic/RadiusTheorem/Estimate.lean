import Curvature.Harmonic.RadiusTheorem.Constant
import Curvature.Harmonic.Normalization
import Curvature.Harmonic.CompactBalls

/-!
# Reduction of the interior estimate to the normalized test

Step 4 of `sc:harmonic:radius-theorem`. The bound is stated for arbitrary
pointed manifolds. Neither global connectedness nor completeness is
necessary when the specified closed ball is compact.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.RadiusTheorem

local notation "I" => 𝓘(ℝ, X)
universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {v ε c R : ℝ} {p : M}

theorem estimate (hn : Normalized.{u} v ε c)
    (hk : hg.LengthComplete ∨ IsCompact (closedBall hg p (2*R)))
    (hv : Noncollapse hg p R v) :
    let P := ricciSize hg (hg.spatialBall p (2*R))
    P < ⊤ ∧ ENNReal.ofReal (c * R / (1 + R * P.toReal^2)) ≤ radius hg ε p := by
  have hc : IsCompact (closedBall hg p (2*R)) := by
    rcases hk with h|h
    · have hR : 0 ≤ 2*R := mul_nonneg (by norm_num) hv.1.le
      simpa only [closedBall,hR,true_and] using hg.compact_length_ball h p hR
    · exact h
  have h := normalization hg hn hc hv
  simpa only [mul_div_assoc] using h

/-- All manifold data and the radius are quantified after the function
of the volume lower bound and tolerance. -/
def Applies (C : Parameters → Ioc (0:ℝ) 1) : Prop :=
  ∀ (a : Parameters) (M : Type u) [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (g : BilinearField I M)
    (hg : IsRiemannian I g) (p : M) (R : ℝ), 0 < R →
    (hg.LengthComplete ∨ IsCompact (closedBall hg p (2*R))) →
    (∀ q : M, ∀ s ∈ Ioc (0:ℝ) (2*R), hg.spatialBall q s ⊆ hg.spatialBall p (2*R) →
      ENNReal.ofReal (a.1.val * s^3) ≤ volumeMeasure hg (hg.spatialBall q s)) →
    let P := ricciSize hg (hg.spatialBall p (2*R))
    P < ⊤ ∧ ENNReal.ofReal ((C a).val * R / (1 + R * P.toReal^2)) ≤ radius hg a.2.val p

end Curvature.Harmonic.RadiusTheorem
