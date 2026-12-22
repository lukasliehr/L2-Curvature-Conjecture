import Curvature.Initial.DiagonalCaps.Patch

/-!
# Compatibility of finite-regularity level area densities

In `st:initial-dd:caps` (G1), the metric and local parametrizations
have enough regularity to compare any two induced Gram determinants.
The coordinate transition is the second linear projection composed
with the first parametrization.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.DiagonalCaps
open Parabolic.Graph (Ambient Plane)
open Double (Phase)
open Sobolev (axis)

variable {M : Double.Metric} {p : Phase M} {s : ℝ}

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Patch
variable (A B : Patch p s) {y : Plane}

def spatial (y : Plane) := (A.chart y).val

theorem chart_continuous : ContinuousOn A.chart A.domain :=
  Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr A.smooth.continuousOn

theorem diff (hy : y ∈ A.domain) : DifferentiableAt ℝ A.spatial y :=
  (A.smooth.contDiffAt (A.domain_open.mem_nhds hy)).differentiableAt one_ne_zero

theorem left_deriv (hy : y ∈ A.domain) (u : Plane) :
    A.coord (fderiv ℝ A.spatial y u) = u := by
  have he : A.coord ∘ A.spatial =ᶠ[𝓝 y] id :=
    (A.domain_open.eventually_mem hy).mono fun _ hz => A.left _ hz
  have hh := (A.coord.hasFDerivAt.comp y (A.diff hy).hasFDerivAt).fderiv
  rw [he.fderiv_eq,fderiv_id] at hh
  exact DFunLike.congr_fun hh.symm u

def metric (y : Plane) : Chart.Form Plane :=
  let L := fderiv ℝ A.spatial y
  (M.dot (A.spatial y)).bilinearComp L L

theorem metric_apply (y u v : Plane) :
    A.metric y u v = M.dot (A.spatial y) (fderiv ℝ A.spatial y u) (fderiv ℝ A.spatial y v) := rfl

theorem metric_pos (hy : y ∈ A.domain) (u : Plane) (hu : u ≠ 0) : 0 < A.metric y u u := by
  refine M.pos (A.chart y).property.1 ?_
  intro h
  change fderiv ℝ A.spatial y u = 0 at h
  apply hu
  rw [← A.left_deriv hy u,h,map_zero]

theorem metric_invertible (hy : y ∈ A.domain) : (A.metric y).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro u v he
  by_contra hn
  have h := A.metric_pos hy (u-v) (sub_ne_zero.mpr hn)
  rw [map_sub (A.metric y),he,sub_self,zero_apply] at h
  exact h.false

def density (y : Plane) := metricDensity (EuclideanSpace.basisFun (Fin 2) ℝ) (A.metric y)

theorem density_continuous : ContinuousOn A.density A.domain := by
  have hd : ContinuousOn (fderiv ℝ A.spatial) A.domain :=
    A.smooth.continuousOn_fderiv_of_isOpen A.domain_open le_rfl
  have hg : ContinuousOn (M.dot ∘ A.spatial) A.domain :=
    M.dot_regular.continuousOn.comp A.smooth.continuousOn (fun z _ => (A.chart z).property.1)
  have hh : ContinuousOn (fun y => Chart.gram (A.metric y)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) A.domain := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply continuous_matrix
    intro i j
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    simp only [Set.restrict_apply,Chart.gram_apply,metric_apply,OrthonormalBasis.coe_toBasis]
    exact ((hg.clm_apply (hd.clm_apply (continuousOn_const (c := b i)))).clm_apply
      (hd.clm_apply (continuousOn_const (c := b j)))).restrict
  exact continuousOn_iff_continuous_restrict.mpr hh.restrict.matrix_det.abs.sqrt

def weighted : DensityChart Plane (p.level s) where
  source := A.domain
  target := A.image
  toFun := A.chart
  invFun x := A.coord x.val
  map_source' _ hy := A.maps hy
  map_target' := A.maps_back
  left_inv' := A.left
  right_inv' := A.right
  source_measurable := A.domain_open.measurableSet
  target_open := A.image_open
  parametrization_cont := A.chart_continuous
  coordinates_cont := (A.coord.continuous.comp continuous_subtype_val).continuousOn
  weight := A.density
  weight_cont := A.density_continuous
  weight_pos _ hy := metricDensity_pos _ (A.metric_invertible hy)

theorem compatible : A.weighted.Compatible B.weighted ∅ := by
  intro y hy hb _
  let f := B.coord ∘ A.spatial
  let L := B.coord.comp (fderiv ℝ A.spatial y)
  have hc : HasFDerivAt f L y := B.coord.hasFDerivAt.comp y (A.diff hy).hasFDerivAt
  have hO : ∀ᶠ z in 𝓝 y, A.chart z ∈ B.image :=
    (A.chart_continuous.continuousAt (A.domain_open.mem_nhds hy)).eventually
      (B.image_open.eventually_mem hb)
  have he : B.spatial ∘ f =ᶠ[𝓝 y] A.spatial := hO.mono fun z hz =>
    congrArg Subtype.val (B.right _ hz)
  have ht := ((B.diff (B.maps_back _ hb)).hasFDerivAt.comp y hc).fderiv
  rw [he.fderiv_eq] at ht
  refine ⟨L,hc.hasFDerivWithinAt,?_⟩
  change A.density y = B.density (f y) * |L.det|
  apply metricDensity_transition
  intro u v
  rw [A.metric_apply,B.metric_apply,← show B.spatial (f y) = A.spatial y from he.eq_of_nhds,
    ht,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  rfl

end Patch
end Curvature.Initial.DiagonalCaps
