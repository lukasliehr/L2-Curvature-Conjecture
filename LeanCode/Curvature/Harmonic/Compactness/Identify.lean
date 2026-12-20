import Curvature.Harmonic.Flatten
import Curvature.Harmonic.Flat
import Curvature.Harmonic.LimitChains
import Curvature.Harmonic.LimitGrowth
import Curvature.Harmonic.Realization
import Curvature.Harmonic.Transition

/-!
# Transport the simultaneous metric limits to Euclidean space

In `sc:harmonic:compactness-theorem`, the distance realization is
restricted to the same subsequence as the metric limits. A single
pointed isometry identifies all the charts with Euclidean charts,
including the transition estimates on their overlaps.
-/

open Filter Metric Set Manifold MeasureTheory
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Compactness
open FixedChart (MetricField)
open Sobolev.Ball (region)

local notation "I" => 𝓘(ℝ, X)
universe u v w
variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] {g : ∀ j, BilinearField I (M j)}
    {hg : ∀ j, IsRiemannian I (g j)} {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}
    {S : Samples hg p r₀ ε A} {G : A → MetricField} {Y : Type w} [MetricSpace Y]

theorem flat_limit (a : A) (h : S.MetricLimit a (G a)) :
    Realization.FlatLimit S a (G a) := by
  have hp := S.positive
  have hsub : region 0 (2*(r₀/10)) ≤ region 0 (4*(r₀/10)) :=
    ball_subset_ball (by linarith)
  exact ⟨h.smooth.mono hsub,h.comparable.restrict hsub,fun x hx =>
    (h.equations x (hsub hx)).2.1,h.uniform _ (by positivity) (by linarith)⟩

variable [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]
    [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)] [∀ j, SecondCountableTopology (M j)]

/-- The lower volume hypothesis is used separately at each integer.
The resulting chart transport and transition estimates hold for all labels. -/
theorem identify (R : Realization S Y) (hG : ∀ a, S.MetricLimit a (G a))
    {v : ℝ} (hv : 0 < v) (hvol : ∀ n : ℕ, 0 < n → ∀ᶠ j in atTop,
      ENNReal.ofReal (v * (n:ℝ)^3) ≤ volumeMeasure (hg j) ((hg j).spatialBall (p j) n)) :
    ∃ (R' : Realization S X) (χ : A → OpenPartialHomeomorph X X),
      R'.pX = 0 ∧ Transition.Charts R' χ G ∧ ∀ a b, LimitCutoffs.Transitions S χ a b := by
  have hflat (a) := flat_limit (G := G) a (hG a)
  obtain ⟨H,hH⟩ := Flat.flat_development R.pX (fun r _ => R.compact_closedBall r)
    (R.charts hflat) R.chains (R.growth hv hvol)
  choose χ hs he h₁ h₂ hm using fun a => R.smooth_transport (hflat a) H
  have hc : Transition.Charts (R.transport H) χ G :=
    ⟨hs, fun a => (he a).symm, h₁, h₂, fun a => (hG a).smooth,fun a => (hG a).comparable,
      fun a x hx => ((hG a).equations x hx).1,hm⟩
  exact ⟨R.transport H,χ,hH,hc,fun a b =>
    (hc.atlas (fun i => Transition.at_three (G := G) (hG i)) a b).2⟩

end Curvature.Harmonic.Compactness
