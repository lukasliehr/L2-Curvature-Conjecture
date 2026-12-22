import Curvature.Exterior.Column.Cartesian.Germ
import Curvature.Exterior.Column.Physical.Slab
import Curvature.Exterior.Column.Reversed
import Curvature.Exterior.Column.Maps

/-!
# A Cartesian local isometry on the physical column

Step 2 of `st:fd094-1:comparison`. The time cut has invertible
inclusion differential at both faces. Transfer the metric identity
and the reflected normal estimate through this differential on the
entire closed vertical interval.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector point spacePart)
open Einstein.BottomConstraints (Data NormalExtension domain)
open TimeCut (restricted)

local notation "D₄" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

attribute [local instance] charts leafManifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

variable {f : Fields} {Λ : ℝ} {G : X → Chart.Form X}

theorem cartesian (A : NormalExtension f.S univ f.n f.g) (ha : A.V = univ)
    (d : Data f.S univ f.n f.g) (hΛ : 1 ≤ Λ)
    (hl : ∀ z ∈ f.D, f.n z ≤ 1) (hlow : ∀ z ∈ f.D, ∀ v : SpatialVector,
      Λ⁻¹ * ‖v‖^2 ≤ RicciCoordinates.form (f.g z).val v v) :
    let C := cut A ha d
    letI := C.charts
    letI := C.manifold
    letI := cutLeafCharts d
    letI := cutLeafManifold d
    Reversed.Match (physical A ha d hΛ hl hlow) G → ∃ F, UnitMap f G F := by
  intro C
  letI := C.charts
  letI := C.manifold
  letI := cutLeafCharts d
  letI := cutLeafManifold d
  intro M
  let F : X → X := fun z => M.Y (flow A ha d (z 0,spacePart z))
  have he (q : Carrier d) : F q.val = M.Y q := by
    exact congrArg M.Y (Subtype.ext ((flow_val A ha d (carrier_mem d q).1 _).trans
      (Einstein.point_spacePart q.val)))
  have hx := Cartesian.extension C he M.ext
  have hd (q : Carrier d) (hq : q.val ∈ domain f.S (ball 0 1)) :=
    Cartesian.derivative C he isOpen_ball q hq (hx q)
  have hc (q : Carrier d) (hq : q.val ∈ domain f.S (ball 0 1)) : q ∈ M.W := by
    have hh := M.core _ hq.1 _ hq.2
    rwa [show flow A ha d (q.val 0,spacePart q.val) = q from
      Subtype.ext ((flow_val A ha d hq.1 _).trans (Einstein.point_spacePart q.val))] at hh
  have ht (q : Carrier d) (hq : q.val ∈ domain f.S (ball 0 1)) :
      push f (ball 0 1) F q.val = mvfderiv R M.Y q
        (normal R (C.metric (ambientMetric A)) (restricted clock (interval d)) q) := by
    have h := hd q hq (normal R (C.metric (ambientMetric A)) (restricted clock (interval d)) q)
    rw [physical_normal A ha d q] at h
    exact h
  have h₀ : (0 : ℝ) ∈ Icc 0 f.S := left_mem_Icc.mpr d.duration.le
  refine ⟨F,⟨⟨?_,?_⟩,?_,?_,?_,?_⟩⟩
  · intro z hz
    obtain ⟨φ,V,ho,hm,hφ,ha⟩ := hx ⟨z,hz.1⟩
    refine ⟨φ,V,ho,hm,hφ,?_⟩
    intro y hy
    exact ha ⟨⟨hy.1.1,mem_univ _⟩,hy.2⟩
  · intro z hz v w
    let q : Carrier d := ⟨z,hz.1⟩
    obtain ⟨u,rfl⟩ := (C.invertible q).surjective v
    obtain ⟨u',rfl⟩ := (C.invertible q).surjective w
    have hh := M.metric q (hc q hz) u u'
    rw [physical_metric_apply A ha d q u u',← he q,← hd q hz u,← hd q hz u'] at hh
    exact hh
  · intro z hz
    exact M.into (M.core _ hz.1 _ hz.2)
  · intro x hx'
    rw [← flow_val A ha d h₀ x,he,flow_val A ha d h₀ x]
    exact M.initial x hx'
  · intro x hx'
    rw [← flow_val A ha d h₀ x,ht]
    · exact M.initial_normal x hx'
    rw [flow_val A ha d h₀ x]
    exact Einstein.BottomConstraints.mem_domain.mpr ⟨h₀,hx'⟩
  · intro z hz
    let q : Carrier d := ⟨z,hz.1⟩
    have hh := M.bound q (hc q hz)
    rw [← ht q hz] at hh
    exact hh

end Curvature.Exterior.Column
