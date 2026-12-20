import Curvature.Harmonic.InteriorHessian
import Curvature.Harmonic.Integrability

/-!
# Strong convergence on a common harmonic chart

`sc:harmonic:strong-fixed-chart`. Use the original representatives and
the restriction of Euclidean volume to each interior ball. The target
and the entire sequence have finite norms in the convergence statements.
-/

open Filter MeasureTheory Metric
open scoped ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.FixedChart
open Sobolev Extension.Ball.Density RicciCoordinates

abbrev Point := Domain 3
abbrev MetricField := Point → Mat 3
abbrev Grad := Gradient 3 (Mat 3)
abbrev Hess := Hessian 3 (Mat 3)
abbrev measure (c : Point) (r : ℝ) : Measure Point := volume.restrict (ball c r)

variable {E : Type*} [NormedAddCommGroup E]

structure Strong (μ : Measure Point) (p : ℝ≥0∞) (f : ℕ → Point → E) (u : Point → E) : Prop where
  mem : ∀ n, MemLp (f n) p μ
  limit : MemLp u p μ
  tendsto : Tendsto (fun n => eLpNorm (f n - u) p μ) atTop (𝓝 0)

structure CauchyIn (μ : Measure Point) (p : ℝ≥0∞) (f : ℕ → Point → E) : Prop where
  mem : ∀ n, MemLp (f n) p μ
  tendsto : Tendsto (fun ij : ℕ × ℕ => eLpNorm (f ij.1 - f ij.2) p μ) atTop (𝓝 0)

/-- Finiteness and boundedness of the sum of the three ordered norms. -/
structure BoundedH₂ (c : Point) (r : ℝ) (g : ℕ → MetricField) : Prop where
  data : ∀ n, OrderedData (Sobolev.Ball.region c r) 2 2 (g n) (D₁ (g n)) (D₂ (g n))
  bound : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
    orderedSize (Sobolev.Ball.region c r) 2 2 (g n) (D₁ (g n)) (D₂ (g n)) ≤ C

/-- The representative on this ball is tied to both derivative arrays. -/
structure JetLimit (c : Point) (r : ℝ) (g : ℕ → MetricField) (u : MetricField)
    (P : Point → Grad) (T : Point → Hess) : Prop where
  jets : OrderedJets (Sobolev.Ball.region c r) u (fun x i => P x i) (fun x i j => T x i j)
  first : Strong (measure c r) 2 (fun n => D₁ (g n)) P
  second : Strong (measure c r) 2 (fun n => D₂ (g n)) T

end Curvature.Harmonic.FixedChart
