import Curvature.Introduction.Development.Atlas
import Curvature.Introduction.Development.Controlled
import Curvature.Geometry.BorelNorm

/-!
# Physical window input

Definition 125.2 (`st:fm188-1:physical-window`). The window is a compact
interval of positive length. Admissibility concerns the whole development,
whereas the alternative second-form bound is required only on the window.
The initial tests refer to the labelled datum even when the window omits zero.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

structure PhysicalWindow (K v : ℝ) (U : Set J) : Prop where
  end_data : D.AsymptoticallyFlat
  initial : D.P 0 < ⊤
  volume : 0 < volumeRadius D.metric 1
  compact : IsCompact U
  interval : U.OrdConnected
  proper : ∃ a ∈ U, ∃ b ∈ U, a < b
  curvature : d.Provisional K v U
  exterior : d.Admissible ∨ ∀ s ∈ U, eLpNorm (d.secondLength s) 2 (d.volume s) < ⊤

namespace PhysicalWindow

variable {d : Development D I J g t ι F} {K v : ℝ} {U V : Set J}
    (w : d.PhysicalWindow K v U)

include w in
theorem endpoints : ∃ a b : J, a < b ∧ U = Icc a b := by
  obtain ⟨x,hx,y,hy,hxy⟩ := w.proper
  obtain ⟨a,ha⟩ := w.compact.exists_isLeast ⟨x,hx⟩
  obtain ⟨b,hb⟩ := w.compact.exists_isGreatest ⟨x,hx⟩
  exact ⟨a,b,(ha.2 hx).trans_lt (hxy.trans_le (hb.2 hy)),
    Subset.antisymm (fun _ hz => ⟨ha.2 hz,hb.2 hz⟩) (w.interval.out ha.1 hb.1)⟩

include w in
/-- Smoothness on each leaf supplies measurability for the alternative
finite second-form bound, with no spacetime regularity assumption on k. -/
theorem alternatives :
    d.Admissible ∨ ∀ s ∈ U, MemLp (d.secondLength s) 2 (d.volume s) := by
  refine w.exterior.imp_right fun h s hs => ⟨?_,h s hs⟩
  have hc : Continuous (d.secondLength s) :=
    (d.space.slab.slice_metric s).continuous_tensorNorm_regular
      ((d.space.spacelike s).k_regular Initial.basis)
  exact hc.aestronglyMeasurable

include w in
theorem restrict (hv : V ⊆ U) (hc : IsCompact V) (hi : V.OrdConnected)
    (hp : ∃ a ∈ V, ∃ b ∈ V, a < b) : d.PhysicalWindow K v V :=
  ⟨w.end_data,w.initial,w.volume,hc,hi,hp,w.curvature.restrict hv,
    w.exterior.imp_right fun h s hs => h s (hv hs)⟩

end PhysicalWindow
end Curvature.Development
