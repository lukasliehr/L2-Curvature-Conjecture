import Curvature.Exterior.GraphGeometry.Basic
import Curvature.Graph.WeakCoordinates.Basic

/-!
# Induced metric and normal of the buffered graph

For `st:fd094-1:graph-domain`, use the isometry at the lifted point
before taking any components. The same normal and tangent determine
both the positive metric and the first derivative of the height.
-/

open Matrix Metric Set
open scoped Matrix.Norms.L2Operator

namespace Curvature.Exterior.Comparison

open Einstein (X Mat SpatialVector point metric)
open Einstein.BottomConstraints (ambient_spatial)
open Sobolev (axis)

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector} {C : ℕ → ℝ}
    (d : Comparison p η f j c τ M C)

theorem graphMetric_apply (Y : ℝ × SpatialVector → SpatialVector) (t : ℝ)
    (z v w : SpatialVector) :
    RicciCoordinates.form (d.graphMetric Y t z) v w =
      metric d.G (d.graph Y t z) (d.graphTangent Y t z v) (d.graphTangent Y t z w) := by
  have he : RicciCoordinates.form (d.graphMetric Y t z) =
      (metric d.G (d.graph Y t z)).bilinearComp (d.graphTangent Y t z) (d.graphTangent Y t z) :=
    Graph.axis_ext fun i => Graph.axis_ext fun k => RicciCoordinates.form_axis _ i k
  rw [he]
  rfl

variable {Y : ℝ × SpatialVector → SpatialVector} (hi : GraphInverse (width f j) d.projection Y)
    {t : ℝ} (ht : t ∈ Icc 0 (width f j)) {z : SpatialVector} (hz : z ∈ ball (0 : SpatialVector) (3/8))

include hi ht hz

theorem graph_unit :
    metric d.G (d.graph Y t z) (d.graphNormal Y t z) (d.graphNormal Y t z) = -1 := by
  have h := d.graph_source hi ht hz
  rw [d.graph_eq hi ht hz,graphNormal,V,velocity,d.isometry _ h]
  exact Einstein.BottomConstraints.normal_unit (n := f.n ∘ placement (radius j) c)
    (z := point t (Y (t,z))) (f.g ∘ placement (radius j) c)
    (d.input.geometry.positive _ (physical (c := c) h))

theorem graph_orthogonal (v : SpatialVector) :
    metric d.G (d.graph Y t z) (d.graphNormal Y t z) (d.graphTangent Y t z v) = 0 := by
  rw [d.graph_eq hi ht hz,d.graph_pushforward hi ht hz,graphNormal,V,velocity,
    d.isometry _ (d.graph_source hi ht hz)]
  exact Einstein.BottomConstraints.normal_orthogonal (f.n ∘ placement (radius j) c)
    (f.g ∘ placement (radius j) c) (point t (Y (t,z))) _

theorem height_deriv (hne : metric d.G (d.graph Y t z) (d.graphNormal Y t z) (axis 0) ≠ 0)
    (v : SpatialVector) :
    fderiv ℝ (d.height Y t) z v =
      -metric d.G (d.graph Y t z) (d.graphNormal Y t z) (point 0 v) /
        metric d.G (d.graph Y t z) (d.graphNormal Y t z) (axis 0) := by
  have h := d.graph_orthogonal hi ht hz v
  rw [graphTangent_split,map_add,map_smul,smul_eq_mul] at h
  exact (eq_div_iff hne).mpr (eq_neg_of_add_eq_zero_right h)

theorem height_axis (hne : metric d.G (d.graph Y t z) (d.graphNormal Y t z) (axis 0) ≠ 0)
    (i : Fin 3) :
    fderiv ℝ (d.height Y t) z (axis i) =
      -metric d.G (d.graph Y t z) (d.graphNormal Y t z) (axis i.succ) /
        metric d.G (d.graph Y t z) (d.graphNormal Y t z) (axis 0) := by
  rw [d.height_deriv hi ht hz hne,← Einstein.CanonicalData.sliceIn_apply,
    Einstein.CanonicalData.sliceIn_axis]

theorem graph_metric_pullback (v w : SpatialVector) :
    RicciCoordinates.form (d.graphMetric Y t z) v w =
      RicciCoordinates.form (f.g (placement (radius j) c (point t (Y (t,z))))).val
        (fderiv ℝ (fun x => Y (t,x)) z v) (fderiv ℝ (fun x => Y (t,x)) z w) := by
  rw [graphMetric_apply,d.graph_eq hi ht hz,d.graph_pushforward hi ht hz,
    d.graph_pushforward hi ht hz,d.isometry _ (d.graph_source hi ht hz),scaledMetric,
    ambient_spatial]
  rfl

theorem graph_positive : (d.graphMetric Y t z).PosDef := by
  have hs : (d.graphMetric Y t z).IsSymm := Matrix.IsSymm.ext fun i k =>
    RicciCoordinates.form_symm (Einstein.symm (d.G (d.graph Y t z)))
      (d.graphTangent Y t z (axis k)) (d.graphTangent Y t z (axis i))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hs) ?_
  intro u hu
  let v : SpatialVector := WithLp.toLp 2 u
  have hv : fderiv ℝ (fun x => Y (t,x)) z v ≠ 0 :=
    (map_ne_zero_iff _ (d.inverse_invertible hi ht hz).injective).mpr
      (fun he => hu (congrArg WithLp.ofLp he))
  rw [star_trivial]
  change 0 < v.ofLp ⬝ᵥ d.graphMetric Y t z *ᵥ v.ofLp
  rw [← Parabolic.Graph.form_dot,graphMetric_apply,d.graph_eq hi ht hz,
    d.graph_pushforward hi ht hz,d.isometry _ (d.graph_source hi ht hz)]
  exact d.slice_positive (d.graph_source hi ht hz) hv

end Curvature.Exterior.Comparison
