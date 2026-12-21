import Curvature.Registration.Family.Caps.Region
import Curvature.Registration.Family.Caps.Transfer
import Curvature.Registration.Family.Curvature

/-!
# Observer lengths and parameter volumes at both caps

The ambient tensor uses every one of its 4 + k slots. Only the volume
density is formed using the three chart columns. The observer on the
graph is its future normal, which may differ from the slice normal.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Harmonic (X volumeMeasure)
open Temporal (Model)
open ScalarRegion (areaWeight)
open Family.Caps (induced)

variable {K v₀ : ℝ} (W : StripWindow K v₀)
attribute [local instance] Temporal.Space.leaf_countable

namespace StripWindow

def leafSq (s : W.J) (k : ℕ) (x : W.Original s) :=
  ‖(W.scaledLeaf s W.scale).WLength k x‖ₑ ^ 2

def leafVolume (s : W.J) := volumeMeasure (W.scaledLeaf s W.scale).spatial

theorem leafSq_measurable (s : W.J) (k : ℕ) : Measurable (W.leafSq s k) :=
  ((W.scaledLeaf s W.scale).continuous_WLength k).measurable.enorm.pow_const _

end StripWindow

namespace UnitSlab

/-- Zero extension outside the unit-observer locus. -/
def jetSq (R : UnitSlab true) (k : ℕ) (z u : Model) : ℝ≥0∞ :=
  if h : R.coordMetric z u u = -1 then
    ‖R.C.metric.observerNorm (show R.g (R.Y z) (R.frame z.1 z.2 u)
      (R.frame z.1 z.2 u) = -1 from h) (R.C.metric.jetTensor k (R.Y z))‖ₑ ^ 2
  else 0

def capSq (R : UnitSlab true) (k : ℕ) (x : X) := R.jetSq k (0,x) (R.coordT (0,x))

theorem capSq_eq (R : UnitSlab true) (k : ℕ) (x : X) :
    R.capSq k x = ‖R.C.metric.observerNorm (normal_unit (R.slab.timelike (R.Y (0,x))))
      (R.C.metric.jetTensor k (R.Y (0,x)))‖ₑ ^ 2 := by
  have hm : ((0:ℝ),x) ∈ SpatialCap.slab := ⟨by norm_num [SpatialCap.times],trivial⟩
  have he := R.coordT_push hm
  rw [capSq,jetSq,dif_pos (R.coordT_unit hm)]
  simp only [he]

end UnitSlab

namespace FamilyGeometry

variable {W} {F : FamilyConstants} {R : UnitSlab true} {ψ : StripCap W R}
    (G : FamilyGeometry W F R ψ)

def graphSq (k : ℕ) (x : X) := R.jetSq k (G.graph x) (G.T₀ x)

def inducedA : Measure X :=
  induced (ball 0 F.RV) fun x => areaWeight (R.coordMetric (G.graph x)) (fderiv ℝ G.h x)

def inducedB (_G : FamilyGeometry W F R ψ) : Measure X :=
  induced (ball 0 F.R₂) fun x => areaWeight (R.coordMetric (0,x)) 0

theorem leafSq_eq {z u : Model} (hz : z ∈ G.domain) (k : ℕ)
    (hu : R.coordMetric z u u = -1) (s : W.J) (x : W.Original s)
    (he : (G.Φ z).val = x.val)
    (hn : G.physicalD z u = W.r • Curvature.normal W.I W.g W.t x.val) :
    R.jetSq k z u = W.leafSq s k x := by
  rw [UnitSlab.jetSq,dif_pos hu,StripWindow.leafSq,G.observer_on_leaf hz k hu s x he hn]

end FamilyGeometry
end Curvature.Registration
