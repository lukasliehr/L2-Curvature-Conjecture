import Curvature.Exterior.Column.Physical.Cauchy
import Curvature.Exterior.Column.Ambient.Space
import Curvature.Geometry.TimeCut.Transport

/-!
# Clock and metric on a cut of the extended column

For `st:fd094-1:comparison`, all pullback identities use the same
cut atlas. Its inclusion has full differential even on the two caps.
The lapse and normal are transported before evaluating them on the
unextended physical data.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym)
open Einstein.BottomConstraints (Data NormalExtension ambient domain)
open TimeCut (restricted)
open Temporal (Leaf)

local notation "D₄" => 𝓘(ℝ,X)
local notation "S₃" => 𝓘(ℝ,SpatialVector)
local notation "R" => (𝓡∂ 4)

attribute [local instance] charts leafManifold

variable {S : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g)
    (ha : A.V = univ) (d : Data S univ n g)

def cut : TimeCut.Structure D₄ clock (interval d) :=
  TimeCut.restrict (space A ha) (K := interval d) (within d)

@[implicit_reducible] def cutLeafCharts :
    ∀ s : interval d, ChartedSpace SpatialVector (Leaf (interval d) (restricted clock (interval d)) s) :=
  TimeCut.leafCharts (t := clock) (K := interval d) (J := times) (within d)

theorem cutLeafManifold : letI := cutLeafCharts d
    ∀ s : interval d, IsManifold S₃ ∞ (Leaf (interval d) (restricted clock (interval d)) s) :=
  TimeCut.leafManifold (t := clock) (K := interval d) (J := times) (within d)

theorem physical_lapse_eq (x : Carrier d) :
    let C := cut A ha d
    letI := C.charts
    lapse R (C.metric (ambientMetric A)) (restricted clock (interval d)) x = n x.val := by
  intro C
  letI := C.charts
  rw [C.lapse (lorentzian A ha) (clock_smooth.of_le (by simp)),lapse_eq A ha,
    A.lapse_eq ⟨carrier_mem d x,ha.ge (mem_univ _)⟩]

theorem physical_lapse (hl : ∀ z ∈ domain S univ, n z ≤ 1) :
    let C := cut A ha d
    letI := C.charts
    ∀ x : Carrier d, lapse R (C.metric (ambientMetric A)) (restricted clock (interval d)) x ≤ 1 :=
  fun x => (physical_lapse_eq A ha d x).trans_le (hl _ (carrier_mem d x))

theorem physical_normal (x : Carrier d) :
    let C := cut A ha d
    letI := C.charts
    mfderiv R D₄ Subtype.val x
        (normal R (C.metric (ambientMetric A)) (restricted clock (interval d)) x) =
      Einstein.BottomConstraints.normal n x.val := by
  intro C
  letI := C.charts
  rw [C.normal (lorentzian A ha) (clock_smooth.of_le (by simp)),normal_eq A ha,
    Einstein.BottomConstraints.normal,A.lapse_eq ⟨carrier_mem d x,ha.ge (mem_univ _)⟩]
  rfl

theorem physical_metric_apply (x : Carrier d) :
    let C := cut A ha d
    letI := C.charts
    ∀ u v : TangentSpace R x,
      C.metric (ambientMetric A) x u v =
        ambient n g x.val (mfderiv R D₄ Subtype.val x u) (mfderiv R D₄ Subtype.val x v) := by
  intro C
  letI := C.charts
  intro u v
  rw [← A.agree ⟨carrier_mem d x,ha.ge (mem_univ _)⟩]
  exact C.metric_apply (ambientMetric A) x u v

end Curvature.Exterior.Column
