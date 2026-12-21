import Curvature.Graph.CoefficientFormula.Maps
import Curvature.Graph.SpatialFlow.Basic

/-!
# Coefficient fields in chart coordinates

For `st:fd030-3:coefficients`, take the full derivative of the
symmetric wave metric on the extended chart. The time and slope
arguments remain independent in the two coefficient fields.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.Graph.SpatialFlow
noncomputable section

namespace Curvature.Graph.CoefficientFormula

open Sobolev (axis)
open Einstein (point Sym)
open FirstJets (Jet E N V U gram)
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 512

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Einstein.Iteration (openSlab isOpen_openSlab point_mem_openSlab)
open Strip (metric matrix path key)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N₀ : ℕ} {L : Layout Y r R N₀}
    {ι : Type*} {b : ℕ → ℝ} {P : Input L ι Λ M b} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z) {t : ℝ}

def one (z : Param) : MSpace :=
  fderiv ℝ (matrix O α i) (path O α i z)

def leading (x : X) (w : ℝ × Slope) : Hess →L[ℝ] ℝ :=
  A (FirstJets.entry O α i (w.1,x) w.2)

def lower (x : X) (w : ℝ × Slope) : ℝ :=
  let c := FirstJets.entry O α i (w.1,x) w.2
  B c (SpatialFlow.R O α i (w.1,x)) + C c (one O α i (w.1,x))

end Curvature.Graph.CoefficientFormula
