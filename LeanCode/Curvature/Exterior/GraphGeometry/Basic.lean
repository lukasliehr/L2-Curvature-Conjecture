import Curvature.Exterior.Projection
import Curvature.Exterior.Rescale.Data

/-!
# Graph fields in a rescaled comparison chart

Definition 70.8 (`st:fd094-1:graph-input`) and Lemma 70.9
(`st:fd094-1:graph-domain`). The independent spatial variable is the
projection of the target point. The differential in each graph column
is taken at fixed source time, also on the two caps.
-/

open Metric Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Comparison

open Einstein (X Mat SpatialVector point spacePart spacetime metric)
open Einstein.BottomConstraints (mem_domain)
open Einstein.CanonicalData (sliceIn)
open Sobolev (axis)

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector} {C : ℕ → ℝ}
    (d : Comparison p η f j c τ M C)

section Fields

variable (Y : ℝ × SpatialVector → SpatialVector) (t : ℝ) (z : SpatialVector)

def height : ℝ := d.F (point t (Y (t,z))) 0

def graphNormal : X := d.V (point t (Y (t,z)))

def graph : X := point (d.height Y t z) z

def graphTangent : SpatialVector →L[ℝ] X :=
  spacetime.toContinuousLinearMap.comp
    ((fderiv ℝ (d.height Y t) z).prod (ContinuousLinearMap.id ℝ SpatialVector))

def graphMetric : Mat 3 := Matrix.of fun i k =>
  metric d.G (d.graph Y t z) (d.graphTangent Y t z (axis i)) (d.graphTangent Y t z (axis k))

def graphSecond : Mat 3 := Matrix.of fun i k =>
  -metric d.G (d.graph Y t z)
    (fderiv ℝ (d.graphNormal Y t) z (axis i) +
      Chart.christoffel (metric d.G) (d.graph Y t z)
        (d.graphTangent Y t z (axis i)) (d.graphNormal Y t z))
    (d.graphTangent Y t z (axis k))

theorem graphTangent_apply (v : SpatialVector) :
    d.graphTangent Y t z v = point (fderiv ℝ (d.height Y t) z v) v := rfl

theorem graphTangent_split (v : SpatialVector) :
    d.graphTangent Y t z v = point 0 v + fderiv ℝ (d.height Y t) z v • axis 0 := by
  rw [graphTangent_apply]
  ext i
  cases i using Fin.cases <;> simp [axis]

theorem graphTangent_axis (i : Fin 3) :
    d.graphTangent Y t z (axis i) =
      axis i.succ + fderiv ℝ (d.height Y t) z (axis i) • axis 0 := by
  rw [graphTangent_split,← Einstein.CanonicalData.sliceIn_apply,Einstein.CanonicalData.sliceIn_axis]

end Fields

variable {Y : ℝ × SpatialVector → SpatialVector} (hi : GraphInverse (width f j) d.projection Y)
    {t : ℝ} (ht : t ∈ Icc 0 (width f j)) {z : SpatialVector} (hz : z ∈ ball (0 : SpatialVector) (3/8))

include hi ht

theorem inverse_smooth :
    ContDiffOn ℝ ∞ (fun w => Y (t,w)) (ball (0 : SpatialVector) (3/8)) :=
  (Registration.Scalar.smooth_of_germs hi.smooth.extendsAt).comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hw => ⟨ht,hw⟩)

theorem graph_source : MapsTo (fun w => point t (Y (t,w))) (ball (0 : SpatialVector) (3/8))
    (source f j) :=
  fun _ hw => mem_domain.mpr ⟨ht,hi.smooth.maps ⟨ht,hw⟩⟩

theorem graph_source_smooth :
    ContDiffOn ℝ ∞ (fun w => point t (Y (t,w))) (ball (0 : SpatialVector) (3/8)) :=
  spacetime.contDiff.comp_contDiffOn (contDiffOn_const.prodMk (d.inverse_smooth hi ht))

theorem height_smooth : ContDiffOn ℝ ∞ (d.height Y t) (ball (0 : SpatialVector) (3/8)) :=
  (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).contDiff.comp_contDiffOn
    ((Registration.Scalar.smooth_of_germs d.map.extendsAt).comp (d.graph_source_smooth hi ht)
      (d.graph_source hi ht))

theorem graph_smooth : ContDiffOn ℝ ∞ (d.graph Y t) (ball (0 : SpatialVector) (3/8)) :=
  spacetime.contDiff.comp_contDiffOn ((d.height_smooth hi ht).prodMk contDiffOn_id)

theorem graphNormal_smooth :
    ContDiffOn ℝ ∞ (d.graphNormal Y t) (ball (0 : SpatialVector) (3/8)) := by
  have hN := (Rescale.data (radius_pos j) c d.input.geometry).normal_smooth
  have hd := (Registration.Scalar.smooth_of_germs d.map.extendsAt).fderivWithin d.unique
    (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)
  have hv : ContDiffOn ℝ ∞ d.V (source f j) :=
    hd.clm_apply (hN.mono fun _ h => ⟨h.1,mem_univ _⟩)
  exact hv.comp (d.graph_source_smooth hi ht) (d.graph_source hi ht)

include hz

theorem graph_eq : d.graph Y t z = d.F (point t (Y (t,z))) := by
  have he : spacePart (d.F (point t (Y (t,z)))) = z := hi.right t ht z hz
  simpa only [graph,height,he] using Einstein.point_spacePart (d.F (point t (Y (t,z))))

theorem graph_target : d.graph Y t z ∈ target τ :=
  (d.graph_eq hi ht hz).symm ▸ d.map.maps (d.graph_source hi ht hz)

theorem graph_hasFDerivAt : HasFDerivAt (d.graph Y t) (d.graphTangent Y t z) z :=
  spacetime.hasFDerivAt.comp z
    ((((d.height_smooth hi ht).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id z))

theorem graph_source_deriv :
    HasFDerivAt (fun w => point t (Y (t,w))) (sliceIn.comp (fderiv ℝ (fun w => Y (t,w)) z)) z := by
  have hp : HasFDerivAt (point t) sliceIn (Y (t,z)) :=
    spacetime.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (Y (t,z)))
  exact hp.comp z (((d.inverse_smooth hi ht).contDiffAt
    (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

/-- Every graph tangent is the image of the corresponding slice tangent. -/
theorem graph_pushforward (v : SpatialVector) :
    d.graphTangent Y t z v =
      fderivWithin ℝ d.F (source f j) (point t (Y (t,z)))
        (point 0 (fderiv ℝ (fun w => Y (t,w)) z v)) := by
  have hd := ((d.inverse_smooth hi ht).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
    (by simp)
  have hy : Y (t,z) ∈ ball (0 : SpatialVector) (1/2) := hi.smooth.maps ⟨ht,hz⟩
  have H := (d.slice_hasFDerivAt ht hy).comp z (f := fun w => Y (t,w)) hd.hasFDerivAt
  have he : d.graph Y t =ᶠ[𝓝 z] (fun y => d.F (point t y)) ∘ (fun w => Y (t,w)) :=
    (isOpen_ball.eventually_mem hz).mono fun _ hw => d.graph_eq hi ht hw
  rw [← (d.graph_hasFDerivAt hi ht hz).fderiv,he.fderiv_eq,H.fderiv]
  rfl

theorem inverse_invertible : (fderiv ℝ (fun w => Y (t,w)) z).IsInvertible := by
  suffices hi' : Function.Injective (fderiv ℝ (fun w => Y (t,w)) z) from
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (fun w => Y (t,w)) z).toLinearMap
      hi').toContinuousLinearEquiv,rfl⟩
  intro v w h
  have he : d.graphTangent Y t z v = d.graphTangent Y t z w := by
    rw [d.graph_pushforward hi ht hz,d.graph_pushforward hi ht hz,h]
  simpa only [graphTangent_apply,Einstein.spacePart_point] using congrArg spacePart he

end Curvature.Exterior.Comparison
