import Curvature.Exterior.Column.Ambient.Basic
import Curvature.Geometry.EuclideanComparison
import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Measure.ChartDensity.Euclidean
import Curvature.Restart.GraphSlab.Cut

/-!
# Complete labels and the closed physical column

For `st:fd094-1:comparison`, the auxiliary Riemannian metric on
the labels is the Euclidean metric. Its length distance is ordinary
distance. The time cut is the full preimage of the closed interval
with its subspace topology.
-/

open Filter Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector Sym point spacePart spacetime)
open Einstein.BottomConstraints (Data domain NormalExtension ambient)
open TimeCut (Cut restricted)

local notation "S₃" => 𝓘(ℝ,SpatialVector)

theorem label_metric : IsRiemannian S₃ (euclideanField SpatialVector) := by
  refine ⟨euclideanField_smooth,?_⟩
  intro p v hv
  exact (show ∀ w : SpatialVector, w ≠ 0 → 0 < ⟪w,w⟫ from
    fun _ hw => real_inner_self_pos.mpr hw) v hv

theorem label_dist (x y : SpatialVector) : label_metric.dist x y = ‖x - y‖ := by
  have h (z v : SpatialVector) :
      1 * ‖v‖^2 ≤ euclideanField SpatialVector z v v ∧
        euclideanField SpatialVector z v v ≤ 1 * ‖v‖^2 := by
    change 1 * ‖v‖^2 ≤ ⟪v,v⟫ ∧ ⟪v,v⟫ ≤ 1 * ‖v‖^2
    rw [real_inner_self_eq_norm_sq,one_mul]
    exact ⟨le_rfl,le_rfl⟩
  have H := (label_metric.metric_comparison zero_lt_one le_rfl h).1 x y
  rw [Real.sqrt_one,one_mul] at H
  exact le_antisymm H.2 H.1

theorem label_complete : label_metric.LengthComplete := by
  intro u hu
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hu ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [dist_eq_norm,← label_dist,← ENNReal.ofReal_lt_ofReal_iff hε,label_metric.ofReal_dist]
  exact hN m hm n hn

variable {S : ℝ} {n : X → ℝ} {g : X → Sym 3}

/-- Cartesian representative of the normal acceleration. -/
def accel (A : NormalExtension S univ n g) (z : X) : X :=
  let T := Einstein.BottomConstraints.normal A.N
  fderiv ℝ T z (T z) + Chart.christoffel (ambient A.N A.G) z (T z) (T z)

variable (d : Data S univ n g)

def interval := Time.Domain.closedInterval d.duration

theorem within : (interval d).carrier ⊆ times.carrier := subset_univ _

abbrev Carrier := Cut clock (interval d)

theorem carrier_mem (x : Carrier d) : x.val ∈ domain S univ := ⟨x.property,mem_univ _⟩

def product : Icc (0:ℝ) S × SpatialVector ≃ₜ Carrier d where
  toFun z := ⟨point z.1.val z.2,z.1.property⟩
  invFun x := (⟨clock x.val,x.property⟩,spacePart x.val)
  left_inv _ := Prod.ext (Subtype.ext rfl) (Einstein.spacePart_point _ _)
  right_inv _ := Subtype.ext (Einstein.point_spacePart _)
  continuous_toFun := (spacetime.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  continuous_invFun :=
    ((clock_smooth.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (Einstein.CanonicalData.spatialOut.continuous.comp continuous_subtype_val)

theorem product_level (z : Icc (0:ℝ) S × SpatialVector) :
    restricted clock (interval d) (product d z) = z.1.val := rfl

end Curvature.Exterior.Column
