import Curvature.Exterior.Column.Physical.Cut
import Curvature.Exterior.Column.Identities
import Curvature.Registration.Physical
import Curvature.Geometry.TimeCut.LeafGeometry.Labels

/-!
# A physical slab on the full closed column

For `st:fd094-1:comparison`, the ambient temporal parametrization
is restricted to the positive interval. Vacuum is transported only
at points of the original closed slab. Both induced forms retain the
physical Cartesian labels and the original time orientation.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym point)
open Einstein.BottomConstraints (Data NormalExtension domain second)
open TimeCut (restricted)
open Registration (Physical)

local notation "D₄" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

attribute [local instance] charts leafManifold

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

variable {S Λ : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g)
    (ha : A.V = univ) (d : Data S univ n g)

def flow : ℝ × SpatialVector → Carrier d :=
  (param A ha).restrict (K := interval d) (within d)

theorem flow_val {t : ℝ} (ht : t ∈ Icc 0 S) (x : SpatialVector) :
    (flow A ha d (t,x)).val = point t x :=
  (param A ha).restrict_val (K := interval d) (within d) ht x

variable (hΛ : 1 ≤ Λ) (hl : ∀ z ∈ domain S univ, n z ≤ 1)
    (hlow : ∀ z ∈ domain S univ, ∀ v : SpatialVector, Λ⁻¹ * ‖v‖^2 ≤
      RicciCoordinates.form (g z).val v v)

include hΛ hl hlow

theorem physical :
    let C := cut A ha d
    letI := C.charts
    letI := C.manifold
    letI := cutLeafCharts d
    letI := cutLeafManifold d
    Physical R (C.metric (ambientMetric A)) (interval d) (restricted clock (interval d))
      (flow A ha d) 0 S (euclideanField SpatialVector) := by
  intro C
  letI := C.charts
  letI := C.manifold
  letI := cutLeafCharts d
  letI := cutLeafManifold d
  exact ⟨rfl,C.temporalSpace (space A ha) (within d),
    column_cauchy A ha d hΛ hl hlow (space A ha) C,
    C.parametrization (space A ha) (param A ha) (within d),label_metric,label_complete⟩

theorem physical_smooth :
    let C := cut A ha d
    letI := C.charts
    letI := C.manifold
    letI := cutLeafCharts d
    letI := cutLeafManifold d
    (physical A ha d hΛ hl hlow).Smooth := by
  intro C
  letI := C.charts
  letI := C.manifold
  letI := cutLeafCharts d
  letI := cutLeafManifold d
  exact (physical A ha d hΛ hl hlow).smooth_of_clock (C.smooth_clock clock_scalar)

theorem physical_vacuum :
    let C := cut A ha d
    letI := C.charts
    letI := C.manifold
    letI := cutLeafCharts d
    letI := cutLeafManifold d
    (physical A ha d hΛ hl hlow).Vacuum := by
  intro C
  letI := C.charts
  letI := C.manifold
  letI := cutLeafCharts d
  letI := cutLeafManifold d
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  have h := (C.metric_smooth (lorentzian A ha)).ricciJet_map
    (space A ha).slab.metric.toSmoothMetric (C.smooth.mdifferentiable (by simp))
    C.extensions rfl (C.metric_apply (ambientMetric A)) 0 x v
  rw [vacuum A ha d (carrier_mem d x)] at h
  exact h

theorem physical_metric {t : ℝ} (ht : t ∈ Icc 0 S) :
    let C := cut A ha d
    letI := C.charts
    letI := C.manifold
    letI := cutLeafCharts d
    letI := cutLeafManifold d
    (physical A ha d hΛ hl hlow).param.metric t =
      RicciCoordinates.field (fun x => (g (point t x)).val) := by
  intro C
  letI := C.charts
  letI := C.manifold
  letI := cutLeafCharts d
  letI := cutLeafManifold d
  let s : interval d := ⟨t,ht⟩
  exact (C.label_metric (space A ha) (param A ha) (within d) s).trans
    (metric_eq A ha d ht)

theorem physical_second {t : ℝ} (ht : t ∈ Icc 0 S) :
    let C := cut A ha d
    letI := C.charts
    letI := C.manifold
    letI := cutLeafCharts d
    letI := cutLeafManifold d
    let P := physical A ha d hΛ hl hlow
    P.param.second P.space t = RicciCoordinates.field
      (fun x => second (domain S univ) n g (point t x)) := by
  intro C
  letI := C.charts
  letI := C.manifold
  letI := cutLeafCharts d
  letI := cutLeafManifold d
  let s : interval d := ⟨t,ht⟩
  exact (C.label_second (space A ha) (param A ha) (within d) s).trans
    (second_eq A ha d ht)

end Curvature.Exterior.Column
