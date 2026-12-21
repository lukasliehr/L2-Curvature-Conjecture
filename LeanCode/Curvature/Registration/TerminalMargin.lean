import Curvature.Registration.TerminalMargin.Continuation
import Curvature.Registration.TerminalStart

/-!
# Terminal comparison for the two original slabs

Proposition 32.29 (`st:registration:comparison-margin:terminal`).
Use the standard four-dimensional half-space atlases for the matching
of the terminal faces. All subsequent estimates are in the original
clock and leaf coordinates, including the two ends of the interval.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)
local notation "I₄" => 𝓡∂ 4

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {J J' : Time.Domain} {γ : BilinearField S N}
    {V V' : Type*} [TopologicalSpace V] [TopologicalSpace V']
    [ChartedSpace (EuclideanHalfSpace 4) V] [ChartedSpace (EuclideanHalfSpace 4) V']
    [IsManifold I₄ ∞ V] [IsManifold I₄ ∞ V']
    [T2Space V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    [T2Space V'] [SecondCountableTopology V'] [MeasurableSpace V'] [BorelSpace V']
    {G : BilinearField I₄ V} {G' : BilinearField I₄ V'} {u : V → ℝ} {w : V' → ℝ}
    {X₀ : ℝ × N → V}
    [∀ s : J, ChartedSpace X (Leaf J u s)] [∀ s : J, IsManifold S ∞ (Leaf J u s)]
    [∀ s : J', ChartedSpace X (Leaf J' w s)] [∀ s : J', IsManifold S ∞ (Leaf J' w s)]

theorem MatchedData.terminal_margin (m : MatchedData p I₄ G J u X₀ γ I₄ G' J' w)
    (hs : p.σ = -1) (hl : p.ℓ ≤ p.c) (hsmall : p.κ + p.η ≤ p.ε₀) :
    Nonempty (TerminalMargin m) := by
  obtain ⟨A,a,⟨B⟩⟩ := m.terminal_start hs
  exact TerminalSetting.terminal_margin B hl hsmall

end Curvature.Registration
