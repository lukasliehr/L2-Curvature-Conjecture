import Curvature.Exterior.Buffered
import Curvature.Exterior.GraphGeometry
import Curvature.Exterior.Velocity.Equation
import Curvature.Exterior.Trajectory

/-!
# Lapse and normal in graph coordinates

For `st:fd094-1:graph-lapse` and `st:fd094-1:pullback`, use the
same inverse on all slices of the comparison chart. The velocity
is the product of the graph lapse and the spatial part of the pushed
normal. Smoothness includes the two time faces.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Comparison

open Einstein (X SpatialVector point spacePart spacetime)
open Einstein.BottomConstraints (mem_domain)
open Einstein.CanonicalData (spatialOut)

variable {p : Parameters} {η τ M H : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C)

def graphLapse (_d : Comparison p η f j c τ M C) (Y : Trajectory.Field)
    (t : ℝ) (z : SpatialVector) := (f.scaled (radius j) c).n (point t (Y (t,z)))

def graphSpatial (Y : Trajectory.Field) (t : ℝ) (z : SpatialVector) :=
  spacePart (d.graphNormal Y t z)

def labelVelocity (Y : Trajectory.Field) (q : ℝ × SpatialVector) :=
  d.graphLapse Y q.1 q.2 • d.graphSpatial Y q.1 q.2

variable {Y : Trajectory.Field} (hi : GraphInverse (width f j) d.projection Y)
    {t : ℝ} {z : SpatialVector}

local notation "D" => Set.prod (Icc 0 (width f j)) (ball (0:SpatialVector) (3/8))

include hi

theorem lift_maps : MapsTo (fun q : ℝ × SpatialVector => point q.1 (Y q)) D (source f j) :=
  fun _ h => mem_domain.mpr ⟨h.1,hi.smooth.maps h⟩

theorem lift_smooth : ContDiffOn ℝ ∞ (fun q : ℝ × SpatialVector => point q.1 (Y q)) D :=
  spacetime.contDiff.comp_contDiffOn
    (contDiffOn_fst.prodMk (Registration.Scalar.smooth_of_germs hi.smooth.extendsAt))

theorem graphLapse_joint :
    ContDiffOn ℝ ∞ (fun q : ℝ × SpatialVector => d.graphLapse Y q.1 q.2) D :=
  (d.input.scaled_data (radius_pos j) c).lapse_smooth.comp (d.lift_smooth hi)
    fun _ h => ⟨(d.lift_maps hi h).1,mem_univ _⟩

theorem graphLapse_smooth (ht : t ∈ Icc 0 (width f j)) :
    ContDiffOn ℝ ∞ (d.graphLapse Y t) (ball (0:SpatialVector) (3/8)) :=
  Momentum.smooth_parameter (d.graphLapse_joint hi) ht

theorem graphSpatial_joint :
    ContDiffOn ℝ ∞ (fun q : ℝ × SpatialVector => d.graphSpatial Y q.1 q.2) D := by
  have hn := (d.input.scaled_data (radius_pos j) c).normal_smooth
  have hd := (Registration.Scalar.smooth_of_germs d.map.extendsAt).fderivWithin d.unique
    (m := ∞) (by simp)
  have hv : ContDiffOn ℝ ∞ d.V (source f j) :=
    hd.clm_apply (hn.mono fun _ h => ⟨h.1,mem_univ _⟩)
  exact spatialOut.contDiff.comp_contDiffOn (hv.comp (d.lift_smooth hi) (d.lift_maps hi))

theorem graphSpatial_smooth (ht : t ∈ Icc 0 (width f j)) :
    ContDiffOn ℝ ∞ (d.graphSpatial Y t) (ball (0:SpatialVector) (3/8)) :=
  Momentum.smooth_parameter (d.graphSpatial_joint hi) ht

theorem labelVelocity_smooth : ContDiffOn ℝ ∞ (d.labelVelocity Y) D :=
  (d.graphLapse_joint hi).smul (d.graphSpatial_joint hi)

end Curvature.Exterior.Comparison
