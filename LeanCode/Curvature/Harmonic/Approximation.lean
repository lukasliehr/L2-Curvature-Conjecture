import Curvature.Harmonic.Approximation.Tests
import Curvature.Harmonic.LimitNotation
import Curvature.Harmonic.Mixed
import Curvature.Harmonic.Change

/-!
# Finite Euclidean chart approximation

Definition 17.56 (`st:fm019-3:euclidean-data`). The finite set of labels
is represented by a finite type. Index n denotes the original manifold
at start + n, including the first admissible index. No point or chart
is required before that threshold. Distances use the length infimum,
with finiteness imposed separately to allow disconnected manifolds.
-/

open Filter Metric Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic
open Extension.Ball.Density
open Sobolev.Ball (region)

namespace Approximation

/-- The pullback of the standard metric in the ordered coordinate basis. -/
def euclideanMetric (h : X → X) (x : X) : RicciCoordinates.Mat 3 :=
  Matrix.of fun i j => ⟪fderiv ℝ h x (Sobolev.axis i),fderiv ℝ h x (Sobolev.axis j)⟫

theorem euclideanMetric_eq {h : X → X} {G : X → RicciCoordinates.Mat 3} {x : X}
    (he : ∀ v w : X, ⟪fderiv ℝ h x v,fderiv ℝ h x w⟫ = RicciCoordinates.field G x v w) :
    euclideanMetric h x = G x := by
  ext i j
  exact (he _ _).trans (RicciCoordinates.form_axis _ i j)

/-- H² convergence of the smooth metric differences in the sum norm. -/
def MetricConvergence (s : ℝ) (g : ℕ → X → RicciCoordinates.Mat 3)
    (u : X → RicciCoordinates.Mat 3) : Prop :=
  TendstoUniformlyOn g u atTop (ball 0 (2*s)) ∧
  Tendsto (fun n => let f := g n - u
    orderedSize (region 0 (2*s)) 2 2 f (D₁ f) (D₂ f)) atTop (𝓝 0)

end Approximation

open Approximation
local notation "I" => 𝓘(ℝ, X)
universe u v
variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] {g : ∀ j, BilinearField I (M j)}

structure EuclideanData (hg : ∀ j, IsRiemannian I (g j)) (p : ∀ j, M j)
    (ε L s : ℝ) (A : Type v) [Fintype A] where
  tolerance : ε ∈ Ioc (0 : ℝ) LimitNotation.ε₁
  scale : 1 ≤ L
  positive : 0 < s
  base : A
  start : ℕ
  ψ : X → ℝ
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  support : tsupport ψ ⊆ ball 0 s
  range : ∀ x, ψ x ∈ Icc (0:ℝ) 1
  h : A → OpenPartialHomeomorph X X
  source : ∀ a, (h a).source = ball 0 (2*s)
  regular : ∀ a, ContDiffOn ℝ ∞ (h a) (h a).source
  inverse : ∀ a, ContDiffOn ℝ ∞ (h a).symm (h a).target
  χ : A → ∀ n : ℕ, OpenPartialHomeomorph (M (start+n)) X
  target : ∀ a n, (χ a n).target = ball 0 (2*s)
  atlas : ∀ a n, χ a n ∈ maximalAtlas I ∞ (M (start+n))
  center : ∀ n, (χ base n).symm 0 = p (start+n)
  origin : h base 0 = 0
  comparison : ∀ a n, Comparison (g (start+n)) (χ a n) (Real.exp ε)
  compact_ball : ∀ n, IsCompact (closedBall (hg (start+n)) (p (start+n)) (8*L))
  metric : ∀ a, MetricConvergence s (fun n => metricMatrix (χ a n) (g (start+n)))
    (euclideanMetric (h a))
  finite : ∀ a b, ∀ᶠ n in atTop, ∀ y ∈ ball 0 (2*s), ∀ z ∈ ball 0 (2*s),
    (hg (start+n)).edist ((χ a n).symm y) ((χ b n).symm z) < ⊤
  distances : ∀ a b, TendstoUniformlyOn
    (fun n yz => ((hg (start+n)).edist ((χ a n).symm yz.1) ((χ b n).symm yz.2)).toReal)
    (fun yz => dist (h a yz.1) (h b yz.2)) atTop (ball 0 (2*s) ×ˢ ball 0 (2*s))
  cover : ∀ n, ∀ x ∈ closedBall (hg (start+n)) (p (start+n)) (10*L),
    1 ≤ ∑ a, extend (χ a n) s ψ x
  limit_cover : ∀ x ∈ Metric.closedBall (0:X) (10*L), 1 ≤ ∑ a, extend (h a).symm s ψ x
  tests : ∀ a b (O : Set X), IsOpen O → closure O ⊆ ball 0 (2*s) →
    ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 s →
      Mixed O (fun n => extend (χ b n) s φ ∘ (χ a n).symm)
        (extend (h b).symm s φ ∘ h a)

end Curvature.Harmonic
