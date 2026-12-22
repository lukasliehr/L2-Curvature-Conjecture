import Curvature.Einstein.CanonicalWave.Slice
import Curvature.Einstein.ConstraintFields
import Curvature.Einstein.Reduced.Metric
import Curvature.Measure.Coarea.Boundary

/-!
# A normal metric on a closed time interval

For `st:fd029-7:bottom-constraints` the spatial set is open and both
time faces are included. Smoothness means existence of ambient germs.
The time derivative defining the second form uses the actual domain.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.BottomConstraints

open Sobolev (axis)
open CanonicalData (sliceIn spatialOut)

def domain (s : ℝ) (U : Set SpatialVector) : Set X :=
  {z | z 0 ∈ Icc 0 s ∧ spacePart z ∈ U}

def inside (s : ℝ) (U : Set SpatialVector) : Set X :=
  {z | z 0 ∈ Ioo 0 s ∧ spacePart z ∈ U}

def coefficients (n : X → ℝ) (g : X → Sym 3) (z : X) : Sym 4 :=
  symmetric (block (-(n z)^2) 0 0 (g z).val)
    (by rw [Matrix.IsSymm,block_transpose,(symm (g z)).eq])

def ambient (n : X → ℝ) (g : X → Sym 3) : X → Chart.Form X :=
  metric (coefficients n g)

def normal (n : X → ℝ) (z : X) : X := (n z)⁻¹ • axis 0

def induced (g : X → Sym 3) (x : SpatialVector) : Mat 3 := (g (point 0 x)).val

def second (D : Set X) (n : X → ℝ) (g : X → Sym 3) (z : X) : Mat 3 :=
  (-(2 * n z)⁻¹) • (fderivWithin ℝ g D z (axis 0)).val

def initial (D : Set X) (n : X → ℝ) (g : X → Sym 3) (x : SpatialVector) : Mat 3 :=
  second D n g (point 0 x)

structure Data (s : ℝ) (U : Set SpatialVector) (n : X → ℝ) (g : X → Sym 3) : Prop where
  duration : 0 < s
  openSet : IsOpen U
  lapse : ∀ z ∈ domain s U, Coarea.ExtendsAt ∞ (domain s U) z n
  spatial : ∀ z ∈ domain s U, Coarea.ExtendsAt ∞ (domain s U) z g
  positive : ∀ z ∈ domain s U, 0 < n z
  definite : ∀ z ∈ domain s U, (g z).val.PosDef
  vacuum : ∀ z ∈ inside s U, Chart.ricci (ambient n g) z = 0

variable {s : ℝ} {U : Set SpatialVector} {n : X → ℝ} {g : X → Sym 3}

@[simp] theorem mem_domain {t : ℝ} {x : SpatialVector} :
    point t x ∈ domain s U ↔ t ∈ Icc 0 s ∧ x ∈ U := by simp [domain]

@[simp] theorem mem_inside {t : ℝ} {x : SpatialVector} :
    point t x ∈ inside s U ↔ t ∈ Ioo 0 s ∧ x ∈ U := by simp [inside]

theorem inside_subset : inside s U ⊆ domain s U :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1,hz.2⟩

theorem inside_open (s : ℝ) (ho : IsOpen U) : IsOpen (inside s U) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous).inter
    (ho.preimage spatialOut.continuous)

theorem domain_unique (hs : 0 < s) (ho : IsOpen U) : UniqueDiffOn ℝ (domain s U) := by
  let J : Time.Domain := ⟨⟨Icc 0 s,ordConnected_Icc⟩,0,left_mem_Icc.mpr hs.le,s,
    right_mem_Icc.mpr hs.le,hs⟩
  exact CanonicalData.patch_uniqueDiff J ho

namespace Data

variable (d : Data s U n g)
include d

theorem bottom : MapsTo sliceIn U (domain s U) :=
  fun _ hx => mem_domain.mpr ⟨left_mem_Icc.mpr d.duration.le,hx⟩

theorem unique : UniqueDiffOn ℝ (domain s U) := domain_unique d.duration d.openSet

end Data
end Curvature.Einstein.BottomConstraints
