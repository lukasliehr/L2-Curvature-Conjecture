import Curvature.Hilbert.Conventions
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Scalar test functions and the graph of the differential

The closure in `st:hilbert-a:identification` and the chain rule used in
`sc:hilbert:truncation`. The output of D is a representative in the
chosen coordinates of the fibres. The differential of a composition
only needs to agree almost everywhere in those coordinates.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace Curvature.Hilbert

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact smooth tests are closed under composition with smooth
functions of one variable that vanish at zero. -/
structure ChainTests (μ : Measure X) (T : Submodule ℝ (X → ℝ)) (D : T →ₗ[ℝ] (X → E)) : Prop where
  value : ∀ t : T, MemLp t.val 6 μ
  differential : ∀ t : T, MemLp (D t) 2 μ
  chain : ∀ (t : T) (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → ψ 0 = 0 →
    ∃ s : T, s.val = ψ ∘ t.val ∧ D s =ᵐ[μ] fun x => deriv ψ (t.val x) • D t x

/-- A single sequence simultaneously approximates the value in L⁶
and the differential in L². -/
structure EnergyGraph (μ : Measure X) (T : Submodule ℝ (X → ℝ)) (D : T →ₗ[ℝ] (X → E))
    (u : X → ℝ) (b : X → E) : Prop where
  value : MemLp u 6 μ
  differential : MemLp b 2 μ
  approx : ∃ t : ℕ → T, Tendsto (fun n => eLpNorm ((t n).val - u) 6 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (D (t n) - b) 2 μ) atTop (𝓝 0)

end Curvature.Hilbert
