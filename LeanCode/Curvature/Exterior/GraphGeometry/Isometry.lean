import Curvature.Exterior.GraphGeometry.Metric

/-!
# Local metric representatives in the comparison chart

For `st:fd094-1:graph-domain`, restrict both representatives to a
common neighbourhood at the source. Their metric identity holds on
the original side. This suffices for transforming the connection on
the full tangent space even when the image of a cap is an interior cut.
-/

open Filter Metric Set
open scoped Matrix.Norms.L2Operator ContDiff Topology

namespace Curvature.Exterior.Comparison

open Einstein (X SpatialVector Sym point metric regular)
open Einstein.BottomConstraints (ambient NormalExtension coefficients_regular)

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector} {C : ℕ → ℝ}
    (d : Comparison p η f j c τ M C)

theorem regular_image {x : X} (hx : x ∈ source f j) : d.G (d.F x) ∈ regular := by
  have hd := d.invertible hx
  have hp := d.input.geometry.positive _ (physical (c := c) hx)
  have hg := d.input.geometry.definite _ (physical (c := c) hx)
  have hi : (scaledMetric f j c x).IsInvertible :=
    RicciCoordinates.form_invertible (Einstein.det_ne_zero (coefficients_regular hp hg))
  have hm : (metric d.G (d.F x)).IsInvertible := by
    apply Chart.Form.invertible_of_injective
    intro u v he
    obtain ⟨u,rfl⟩ := hd.surjective u
    obtain ⟨v,rfl⟩ := hd.surjective v
    apply congrArg
    apply hi.injective
    apply ContinuousLinearMap.ext
    intro w
    rw [← d.isometry _ hx,← d.isometry _ hx,he]
  change IsUnit (d.G (d.F x)).val
  rw [← Einstein.gram_metric,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact Chart.gram_det_ne_zero hm _

theorem graph_pullback_extension {x : X} (hx : x ∈ source f j)
    (A : NormalExtension (width f j) univ (f.n ∘ placement (radius j) c)
      (f.g ∘ placement (radius j) c)) (ha : x ∈ A.V) :
    ∃ (F : X → X) (U V : Set X), x ∈ U ∧ U ⊆ A.V ∧
      Chart.MetricPullbackOn F (ambient A.N A.G) (metric d.G) (source f j ∩ U) U V ∧
      EqOn F d.F (source f j ∩ U) ∧
      EqOn (fderiv ℝ F) (fderivWithin ℝ d.F (source f j)) (source f j ∩ U) := by
  let V := d.O ∩ d.G ⁻¹' regular
  have ho : IsOpen V := d.smooth.continuousOn.isOpen_inter_preimage d.opened Einstein.isOpen_regular
  have ht : Chart.IsMetricOn (metric d.G) V :=
    Einstein.isMetricOn ho (d.smooth.mono inter_subset_left) inter_subset_right
  obtain ⟨F,W,hw,hm,hF,he⟩ := d.map.extendsAt _ hx
  let U := W ∩ A.V
  have hu : IsOpen U := hw.inter A.openSet
  have he' : EqOn F d.F (source f j ∩ U) := fun _ h => he ⟨h.1,h.2.1⟩
  have hd : EqOn (fderiv ℝ F) (fderivWithin ℝ d.F (source f j)) (source f j ∩ U) := by
    intro y hy
    have h : F =ᶠ[𝓝[source f j] y] d.F := he'.eventuallyEq_of_mem
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hy.2)))
    rw [← h.fderivWithin_eq_of_mem hy.1]
    exact (fderivWithin_eq_fderiv (d.unique y hy.1)
      ((hF.contDiffAt (hw.mem_nhds hy.2.1)).differentiableAt (by simp))).symm
  refine ⟨F,U,V,⟨hm,ha⟩,inter_subset_right,⟨A.metric.mono hu inter_subset_right,ht,
    hF.mono inter_subset_left,d.unique.inter hu,inter_subset_right,?_,rfl,?_⟩,he',hd⟩
  · intro y hy
    rw [he' hy]
    exact ⟨d.contains (d.map.maps hy.1),d.regular_image hy.1⟩
  · intro y hy u v
    rw [he' hy,hd hy,d.isometry _ hy.1,A.agree ⟨⟨hy.1.1,mem_univ _⟩,hy.2.2⟩]
    rfl

/-- The derivative of the moving normal includes the Hessian of
the placement. This term combines with the target Christoffel term. -/
theorem pushed_second {F N : X → X} {g h : X → Chart.Form X} {D U V : Set X} {x : X}
    (P : Chart.MetricPullbackOn F g h D U V) (hx : x ∈ D)
    (hn : DifferentiableAt ℝ N x) (u v : X) :
    -h (F x) (fderiv ℝ (fun y => fderiv ℝ F y (N y)) x u +
        Chart.christoffel h (F x) (fderiv ℝ F x u) (fderiv ℝ F x (N x))) (fderiv ℝ F x v) =
      -g x (fderiv ℝ N x u + Chart.christoffel g x u (N x)) v := by
  have hd := ((P.contDiffAt_fderiv hx).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (fun y => fderiv ℝ F y (N y)) x u =
      fderiv ℝ F x (fderiv ℝ N x u) + fderiv ℝ (fderiv ℝ F) x u (N x) :=
    DFunLike.congr_fun (hd.clm_apply hn.hasFDerivAt).fderiv u
  rw [he,P.metric x hx,map_add (fderiv ℝ F x),P.christoffel_map hx,add_assoc]

end Curvature.Exterior.Comparison
