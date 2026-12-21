import Curvature.Registration.TerminalInfimum.Graph
import Curvature.Registration.BoostImprovement

/-!
# A working branch reaches the requested time

Lemma 32.28 (`st:fd034-2:terminal-infimum`). The graph is continued
to the whole requested time interval. No uniformity of the width
in the crossing theorem is used.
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

attribute [local instance] Change.charts Change.manifold

variable {d} {A : TerminalSetting d} {a b : ℝ} {z : Model}

theorem Branch.improvement (B : Branch A a) (hs : p.κ + p.η ≤ p.ε₀) :
    Infimum.Improved B := by
  refine ⟨fun z hz => ?_,B.improved_bounds hs⟩
  obtain ⟨hl,hu,ht,hh,hv⟩ := B.improve hs hz
  refine ⟨⟨hl,hu⟩,ht,?_,hv⟩
  rwa [B.value hz,Einstein.point_time]

theorem terminal_infimum (B : Branch A a) (hl : p.ℓ ≤ p.c) (hs : p.κ + p.η ≤ p.ε₀) :
    Nonempty (ClosedBranch A) :=
  Infimum.closed B hl (fun C D => C.agreement D) (fun _ C => C.improvement hs)

end TerminalSetting
end Curvature.Registration
