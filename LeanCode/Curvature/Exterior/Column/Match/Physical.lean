import Curvature.Exterior.Column.Physical
import Curvature.Exterior.Column.Reversed
import Curvature.Exterior.Input

/-!
# Small-graph matching on the Cartesian cut

Step 2 of `st:fd094-1:comparison`. The time cut has the original
clock and both original spatial forms in its labels. The acceleration
hypothesis uses the physical metric throughout the closed column.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector point)
open Einstein.BottomConstraints (Data NormalExtension)
open Registration
open RicciCoordinates (form)

attribute [local instance] charts leafManifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

variable {f : Fields} {Λ : ℝ} {G : X → Chart.Form X}

theorem match_of_data (A : NormalExtension f.S univ f.n f.g) (ha : A.V = univ)
    (d : Data f.S univ f.n f.g) (hΛ : 1 ≤ Λ)
    (hl : ∀ z ∈ f.D, f.n z ≤ 1)
    (hlow : ∀ z ∈ f.D, ∀ v : SpatialVector, Λ⁻¹ * ‖v‖^2 ≤ form (f.g z).val v v)
    (hacc : ∀ z ∈ f.D, Real.sqrt (f.spacetime z (accel A z) (accel A z)) ≤ 1)
    (ht : f.S ≤ SmallGraph.delta 1 (1/100) 1 1)
    (H : EndModel.Cylinder 1 1 G)
    (hb : EndModel.Base G (fun x => form (f.spatial 0 x)) (fun x => form (f.k 0 x))) :
    let C := cut A ha d
    letI := C.charts
    letI := C.manifold
    letI := cutLeafCharts d
    letI := cutLeafManifold d
    Nonempty (Reversed.Match (physical A ha d hΛ hl hlow) G) := by
  intro C
  letI := C.charts
  letI := C.manifold
  letI := cutLeafCharts d
  letI := cutLeafManifold d
  have ht₀ := left_mem_Icc.mpr d.duration.le
  refine Reversed.matching (h := physical A ha d hΛ hl hlow)
    (physical_smooth A ha d hΛ hl hlow) (physical_vacuum A ha d hΛ hl hlow)
    (physical_lapse A ha d hl) (physical_acceleration A ha d hΛ hl hlow hacc) ht H hb ?_ ?_
  · intro x _ v w
    rw [physical_metric A ha d hΛ hl hlow ht₀]
    rfl
  · intro x _ v w
    rw [physical_second A ha d hΛ hl hlow ht₀]
    rfl

end Curvature.Exterior.Column
