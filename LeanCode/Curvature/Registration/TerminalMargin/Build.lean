import Curvature.Registration.TerminalMargin.Basic
import Curvature.Registration.TerminalInfimum.Graph

/-!
# Recovering the original reference map and the two cap identities

For `st:registration:comparison-margin:terminal`, use the relative
inverse on the extended graph. Pull back by the inverse of the
original chart. The ambient extension only supplies the registration
equation and isometry on the coordinate side.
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

namespace ClosedBranch

def comparison_margin (B : ClosedBranch A) : TerminalMargin d where
  terminal := A.terminal
  short := B.short
  P := B.P
  h := B.h
  Φ := A.comparison
  Y := A.Y
  regular := A.registered.solution.smooth
  sectionOn := B.sectionOn
  smooth := B.local_graph.smooth
  inverse_chart := B.local_graph.inverse
  columns := ⟨B.local_graph.height_smooth,B.local_graph.uniqueDiff,
    B.local_graph.height_germ,B.terminal,fun _ hz => (B.geometry hz).vertical_bounds⟩
  open_image := B.local_graph.open_image
  isometry := B.local_graph.isometry
  future := B.local_graph.future
  chart := B.local_graph.image
  coordinates := by
    rintro _ ⟨z,hz,rfl⟩
    exact A.comparison_eq (B.image hz)
  cap := B.comparison_cap
  cap_inverse := B.cap
  height := fun _ => B.height
  boost := by
    intro z hz
    rw [B.local_graph.boost_eq _ (mem_image_of_mem _ hz)]
    exact (B.tilt hz).2.trans ((B.margin _ hz).2.1.trans (by norm_num))
  estimates := fun _ => B.geometry
  speed := fun _ => B.speed

end ClosedBranch
end TerminalSetting
end Curvature.Registration
