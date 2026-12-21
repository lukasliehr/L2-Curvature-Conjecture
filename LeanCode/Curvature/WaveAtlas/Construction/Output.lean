import Curvature.WaveAtlas.Construction.Derivatives
import Curvature.WaveAtlas.WaveChart.Basic
import Curvature.WaveAtlas.EndSize

/-!
# The collar supplied by the common construction

Use the same enlargement, wave solutions and normal maps in all
clauses of Theorem 132.29. The weighted end norm follows on the
actual image, where the translation is zero.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Construction

open Harmonic (X)
open Einstein (point spacetime spacePart)
local notation "S₃" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S₃ ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}

structure Output (Z : Plan L Λ M) (P : Input L A Λ M B) where
  W : Family Z.c P
  charts : ∀ α, WaveChart (p := Z.params) Z.D (W.product α)

namespace Output
variable (O : Output Z P) (α : A)

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem time_mem (s : Z.params.interval) : s.val ∈ Icc (-Z.c.aW) Z.c.aW := by
  have ht : s.val ∈ Ioo (-Z.c.a) Z.c.a := s.property
  exact Z.c.in_wave (Ioo_subset_Ioo (by linarith [Z.c.a_pos,Z.c.twice_lt])
    (by linarith [Z.c.a_pos,Z.c.twice_lt]) ht)

theorem end_size_bound (s : Z.params.interval) :
    (O.charts α).globalWave.endSize s.val ≤ ENNReal.ofReal Z.params.Λ := by
  have hp := O.W.packet α none
  refine (end_size (O.charts α).globalWave hp.table Z.c.positive hp.solves.smooth s
    (time_mem s) ?_).trans (ENNReal.ofReal_le_ofReal
      ((low_bound Z.c P α none).trans Z.c.C_end))
  intro y hy
  exact ((O.charts α).global_metric s y hy).trans (congrFun (Z.D.end_metric O.W.Q α) _)

def collar (O : Output Z P) (α : A) : Collar Z.params (P.datum α) where
  L := Z.E
  controlled := (Z.atlas P α).1
  mixed := (Z.atlas P α).2
  d := (O.charts α).d
  vacuum := (O.charts α).vacuum
  clock_wave := (O.charts α).clock_wave
  initial_lapse := (O.charts α).initial_lapse
  initial_metric := (O.charts α).initial_metric
  initial_second := (O.charts α).initial_second
  lapse := (O.charts α).lapse
  second := (O.charts α).second
  comparison := (O.charts α).comparison
  wave := (O.charts α).wave
  agrees := (O.charts α).agrees
  local_image := (O.charts α).local_image
  local_region := (O.charts α).local_region
  globalWave := (O.charts α).globalWave
  end_image := (O.charts α).end_image
  end_metric := O.end_size_bound α
  end_region := (O.charts α).end_region
  selection := Z.selection
  displacement := (O.charts α).displacement

theorem fixed_layout : (O.collar α).L = Z.E := rfl
theorem fixed_selection : (O.collar α).selection.chosen = Z.choice.chosen := rfl

theorem same_end (s : Z.params.interval) (y : X) (hy : y ∈ Weighted.exterior (2*Z.params.R')) :
    (O.collar α).globalWave.G (point s.val y) = O.W.Q.G α none (point s.val y) := by
  rw [← Z.D.end_metric O.W.Q α]
  exact (O.charts α).global_metric s y hy

theorem high_on_image (i : Z.params.Local) {p : ℕ} (hp : 1 ≤ p) {s : ℝ}
    (hs : s ∈ Ioo (-Z.c.a) Z.c.a) (x : X) (hx : point s x ∈ ((O.collar α).wave i).target) :
    ‖((O.collar α).wave i).ordered p (point s x)‖ ≤ Z.c.jet B p := by
  rw [JetBounds.ordered_eq ((O.collar α).wave i) ((O.charts α).local_metric i) p hx]
  exact O.W.high Z.D α (some i) hp hs x

end Output
end Curvature.WaveAtlas.Construction
