import Curvature.Exterior.Column.Physical.Slab
import Curvature.Registration.SmallGraph.Acceleration.Normal

/-!
# Physical normal acceleration on the closed column

Step 2 of `st:fd094-1:comparison`. The time cut preserves the
covariant derivative of the normal in the normal direction, including
both faces. Hence the Cartesian length bound for the rescaled normal
metric is precisely the one needed for the small graph theorem.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym)
open Einstein.BottomConstraints (Data NormalExtension ambient domain)
open TimeCut (restricted)
open Registration.SmallGraph (acceleration)

local notation "D₄" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

attribute [local instance] charts leafManifold

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

variable {S Λ : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g)
    (ha : A.V = univ) (d : Data S univ n g)
    (hΛ : 1 ≤ Λ) (hl : ∀ z ∈ domain S univ, n z ≤ 1)
    (hlow : ∀ z ∈ domain S univ, ∀ v : SpatialVector, Λ⁻¹ * ‖v‖^2 ≤
      RicciCoordinates.form (g z).val v v)

theorem physical_acceleration_eq :
    let C := cut A ha d
    letI := C.charts
    letI := C.manifold
    letI := cutLeafCharts d
    letI := cutLeafManifold d
    let P := physical A ha d hΛ hl hlow
    ∀ x : Carrier d, mfderiv R D₄ Subtype.val x (acceleration P x) = accel A x.val := by
  intro C
  letI := C.charts
  letI := C.manifold
  letI := cutLeafCharts d
  letI := cutLeafManifold d
  intro P x
  have H := space A ha
  have hn := C.normal H.slab.metric H.slab.clock
  have he := P.space.slab.metric.toSmoothMetric.vectorDerivative_map
    H.slab.metric.toSmoothMetric (C.smooth.mdifferentiable (by simp)) C.extensions rfl
    (C.metric_apply (ambientMetric A))
    (P.space.slab.metric.toSmoothMetric.smooth_normal
      (C.smooth_clock clock_scalar) P.space.slab.timelike)
    (H.slab.metric.toSmoothMetric.smooth_normal clock_scalar H.slab.timelike) hn x
    (normal R (C.metric (ambientMetric A)) (restricted clock (interval d)) x)
  refine he.trans ?_
  rw [hn x]
  exact acceleration_eq A ha d (carrier_mem d x)

theorem physical_acceleration
    (hb : ∀ z ∈ domain S univ, Real.sqrt (ambient n g z (accel A z) (accel A z)) ≤ 1) :
    let C := cut A ha d
    letI := C.charts
    letI := C.manifold
    letI := cutLeafCharts d
    letI := cutLeafManifold d
    let P := physical A ha d hΛ hl hlow
    ∀ x : Carrier d,
      Real.sqrt (C.metric (ambientMetric A) x (acceleration P x) (acceleration P x)) ≤ 1 := by
  intro C
  letI := C.charts
  letI := C.manifold
  letI := cutLeafCharts d
  letI := cutLeafManifold d
  intro P x
  have he := physical_acceleration_eq A ha d hΛ hl hlow x
  have hm := physical_metric_apply A ha d x (acceleration P x) (acceleration P x)
  rw [he] at hm
  rw [hm]
  exact hb _ (carrier_mem d x)

end Curvature.Exterior.Column
