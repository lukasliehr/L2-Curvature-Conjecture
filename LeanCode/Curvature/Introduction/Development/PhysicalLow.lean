import Curvature.Introduction.Development.PhysicalLow.Assembly
import Curvature.Green.Acceleration

/-!
# Physical low bounds on a closed window

Lemma `st:a2-physical-low:packet`. Apply the lapse estimate on each
full leaf of the given development, using the same two quantitative
tests everywhere in the window. A singleton window is allowed.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
open Temporal (Leaf)
open Green.LogLapse (lapseCost one_le_lapseCost)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {U : Set J} {K v : ℝ}

attribute [local instance] Temporal.Space.leaf_countable

theorem physical_acceleration (he : D.AsymptoticallyFlat)
    (ha : d.Admissible ∨ ∀ s ∈ U, eLpNorm (d.secondLength s) 2 (d.volume s) < ⊤)
    (h : d.Provisional K v U) (s : J) (hs : s ∈ U) (p : Leaf J.toDomain t s) :
    d.logGradientLength s p ≤ lapseCost K h.positive := by
  letI : NoncompactSpace (Leaf J.toDomain t s) := d.leaf_noncompact he s
  letI : ConnectedSpace (Leaf J.toDomain t s) := (d.datum s).connected
  have hl := d.lowOrder_bound h s hs (d.second_finite ha s hs)
  rw [d.lowOrder_eq] at hl
  have hb := Green.acceleration (d.space.slab.slice_metric s) h.nonnegative h.positive
    (d.complete s) (h.bound s hs).2 ((d.maximal_vacuum s).k_smooth Initial.basis) hl
    (d.lapse_smooth s) (d.leafLapse_positive s) (d.leaf_laplacian s) (d.asymptotic s)
  rw [d.logGradientLength_eq]
  exact hb.2.1 p

theorem physical_low (he : D.AsymptoticallyFlat)
    (hn : U.Nonempty) (hc : IsCompact U) (hi : U.OrdConnected)
    (ha : d.Admissible ∨ ∀ s ∈ U, eLpNorm (d.secondLength s) 2 (d.volume s) < ⊤)
    (h : d.Provisional K v U) :
    d.Controlled K v (lapseCost K h.positive) U := by
  apply d.physical_low_of_gradient he hn hc hi ha h (zero_le_one.trans (one_le_lapseCost K h.positive))
  intro s hs p
  rw [← d.logGradientLength_eq]
  exact d.physical_acceleration he ha h s hs p

theorem PhysicalWindow.controlled {d : Development D I J g t ι F} (w : d.PhysicalWindow K v U) :
    d.Controlled K v (lapseCost K w.curvature.positive) U := by
  obtain ⟨a, ha, _⟩ := w.proper
  exact d.physical_low w.end_data ⟨a, ha⟩ w.compact w.interval w.exterior w.curvature

end Curvature.Development
