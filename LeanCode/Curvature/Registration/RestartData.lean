import Curvature.Registration.RestartData.Label

/-!
# One common datum at the restart time

Step 1 of `st:P0-match:causal:restart`. The two developments use
the same spatial labels but may have different original forms. At
the chosen cut their labelled forms agree. Either side may supply
the finite first-order size, with no bound assumed on the other.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (q : D.Forms)
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M']
    {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d' : Development q.data I' J' g' t' ι' F')

/-- The first side supplies the shared record. The two displayed
pullback equations for the second side are ready for `Development.shift`.
The corresponding first-side equations are `restart_metric` and
`restart_second`. -/
theorem common_restart (s : J) (s' : J')
    (hg : d.product.metric s.val = d'.product.metric s'.val)
    (hk : d.product.second d.space s.val = d'.product.second d'.space s'.val)
    (hP : (d.datum s).P 1 < ⊤ ∨ (d'.datum s').P 1 < ⊤) :
    (d.restartData s).P 1 < ⊤ ∧
    inducedField S S (d'.slice s') (inducedField S I' (Temporal.inclusion J'.toDomain t' s') g') =
      (d.restartData s).g ∧
    inducedField S S (d'.slice s') (d'.space.spacelike s').k = (d.restartData s).k := by
  have he := (d'.product.metric_pullback d'.space s').symm.trans hg.symm
  have hl := (d'.product.second_pullback d'.space s').symm.trans hk.symm
  refine ⟨?_, he, hl⟩
  rcases hP with h|h
  · exact (d.restartData_P s 1).trans_lt h
  · exact (IsometricPullback.initial_size (d.restartData s) (d'.datum s') (d'.slice s')
      he hl 1).trans_lt h

end Curvature.Development
