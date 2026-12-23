import Curvature.Optical.Alignment.Actual
import Curvature.Strategy.FaceRecords.Basic
import Curvature.Strategy.Provisional.Ordinary.SharpBounds
import Curvature.Strategy.Provisional.Rows

/-!
# The alignment background of prefix inputs

For Lemma `st:fd152-4:alignment`. Prefix inputs with a comparison of the metric in the normal
coordinates are a background for the alignment estimates, with the original angle-independent frame
and the original phases. Its transported datum is the one of the inputs. The hypotheses on the
angular derivatives `W = d_ωV[v]` and `p = d_ωb[v]` use the slice length of `W` and the observer
length in both slots of `𝐃W`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (Aligned)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Alignment (Background)
open Optical.NormalData (Event Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S d Λ : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

namespace Inputs
variable (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ)

/-- The product of prefix inputs with its frame and its phases as an alignment background. -/
def alignmentBackground : Background Λ S where
  toFramed := I.toFramed
  time := I.time
  one_ratio := hc.one_le
  lapse _ hy := I.lapse_mem hy
  compared := hc
  vacuum := I.vacuum
  maximal := I.maximal
  phases := I.phases

theorem alignmentBackground_datum : (I.alignmentBackground hc).datum = I.transported := rfl

/-- The hypotheses of `st:fd152-4:alignment` on the angular derivatives at fixed spacetime points,
`‖W‖_∞ ≤ C_A` and `S_g(𝐃W) + ‖p‖_∞ ≤ C_A η` on every face for every round unit vector. -/
structure TurnBounds (L : LabelCharts (I.uniformDatum hc)) (C : ℝ) : Prop where
  normal : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 →
    pointSup I.transported σ θ c S (fun q => I.transported.slab.length q
      ((I.alignmentBackground hc).W σ θ v q)) ≤ ENNReal.ofReal C
  turn : ∀ (σ : Sign) (θ : Sphere) (c : ℝ) (v : planeAt θ), ‖v‖ = 1 →
    (L.graphChart σ θ).maxNorm c S ((I.alignmentBackground hc).lengthW σ θ v) +
      pointSup I.transported σ θ c S ((I.alignmentBackground hc).lapseRate σ θ v) ≤
        ENNReal.ofReal (C * z.η)

end Inputs
end Curvature.Strategy.Provisional
