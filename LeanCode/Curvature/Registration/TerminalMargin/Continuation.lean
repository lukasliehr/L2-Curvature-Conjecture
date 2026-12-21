import Curvature.Registration.TerminalMargin.Build
import Curvature.Registration.TerminalMargin.Germs
import Curvature.Registration.TerminalMargin.Flow
import Curvature.Registration.TerminalMargin.Slices
import Curvature.Registration.TerminalInfimum

/-!
# Registered comparison from matching terminal data

Proposition 32.29 (`st:registration:comparison-margin:terminal`).
The threshold is the function of four numerical parameters in
`Threshold.ε₀`, chosen before either manifold. Continuation from the
first branch is independent of the model with corners.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

namespace TerminalSetting

variable {d}

theorem terminal_margin {A : TerminalSetting d} {a : ℝ} (B : Branch A a)
    (hl : p.ℓ ≤ p.c) (hs : p.κ + p.η ≤ p.ε₀) : Nonempty (TerminalMargin d) := by
  obtain ⟨C⟩ := terminal_infimum B hl hs
  exact ⟨C.comparison_margin⟩

end TerminalSetting

end Curvature.Registration
