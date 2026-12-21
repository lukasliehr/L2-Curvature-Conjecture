import Curvature.Registration.TerminalStart.Branch

/-!
# A working terminal setting and its first branch

Lemma 32.18 (st:fd034-2:terminal-start). Both given spacetimes
use the ordinary four-dimensional half-space model for the same-side
vacuum matching theorem. The remaining construction works with
arbitrary manifold models equipped with the matched data.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A₄" => 𝓘(ℝ,Model)

open Einstein.Cap (Half Face Compatible)
local notation "I" => (𝓡∂ 4)

variable {M N M' : Type*}
    [TopologicalSpace M] [ChartedSpace Half M]
    [TopologicalSpace M'] [ChartedSpace Half M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} [IsManifold I ∞ M']
    {g' : BilinearField I M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I g' J' τ)

namespace MatchedData
attribute [local instance] Change.charts Change.manifold

theorem terminal_start (hs : p.σ = -1) :
    ∃ (A : TerminalSetting d) (a : ℝ), Nonempty (A.Branch a) := by
  obtain ⟨m⟩ := d.terminal_match hs
  obtain ⟨A,hr⟩ := m.setting hs
  exact ⟨A,A.first_branch hr⟩

end MatchedData
end Curvature.Registration
