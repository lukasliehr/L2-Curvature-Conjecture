import Curvature.Graph.Intrinsic.Geometry.Solution
import Curvature.Graph.Intrinsic.Embedding
import Curvature.Graph.Intrinsic.Bounds
import Curvature.DivCurl.LeafRecovery

/-!
# The actual graph datum at a parameter value

Use the branch from the ordered theorem. It supplies smoothness,
the classical trace and one common graph map. Completeness and
the constraints are attached to this very metric.
-/

open Set Filter MeasureTheory IsManifold Manifold Module
open scoped ENNReal Manifold ContDiff Topology Curvature.NormalFoliation
open scoped Curvature.Weighted.Elliptic Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Ordered (Parameters Solution graphInterval T abs_lt_aG)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "o₀" => EuclideanSpace.basisFun (Fin 3) ℝ

universe u v
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [mY : MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {n : ℕ} {L : Layout Y r R n}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {A : Type u} {P : Input L A Λ M B}
    {p : Parameters Z} {O : Output Z P} {α : A} (s : Solution p O α)
    (t : graphInterval (T Z/4) p.ρ₁ (p.C.{u,v} B) p.cJ)


theorem solution_read (i : Strip.Index Z) :
    Intrinsic.read s.graph t (Labels.label Z.selection i) =
      SmoothMap.height Z.selection p.D p.range s.d i (Rectangle.pair t (s.data.branch t)) := by
  funext x
  exact Ordered.height_apply Z p.D p.range s.d s.data t ((Labels.label Z.selection i).symm x)

theorem maximal_solution :
    DivCurl.MaximalVacuum (E := X) (O.collar α).d.metric (graph s.graph t)
      (N s.clock.1 (O.collar α).d t) (O.collar α).d.orientation :=
  maximal_vacuum O α s.clock.1 s.clock.2 t (s.height_time t) (fun i _ => s.height_slope t i)
    (fun i => by rw [solution_read]; exact s.trace (abs_lt_aG t) i)

def datum : MaximalData.{v} :=
  (maximal_solution s t).inducedData (s.uniform_geometry t).1

theorem datum_metric : (datum s t).g =
    inducedField S A₄ (graph s.graph t) (O.collar α).d.metric := rfl

theorem datum_second : (datum s t).k =
    Hypersurface.secondForm S A₄ (O.collar α).d.smooth (graph s.graph t)
      (N s.clock.1 (O.collar α).d t) := rfl

theorem datum_P (q : ℕ) :
    let H := maximal_solution s t
    (datum s t).P q = H.spatial.intrinsicSize (H.k_smooth Initial.basis).coarea q := by
  have he : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  subst mY
  rfl

end Curvature.Graph.Intrinsic
