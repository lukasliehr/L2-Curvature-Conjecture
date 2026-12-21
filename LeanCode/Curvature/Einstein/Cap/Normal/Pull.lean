import Curvature.Einstein.Cap.Normal.Basic
import Curvature.Registration.GaugeUniqueness.Pull

/-!
# Pulling a metric representative back to a normal chart

The metric representative is given on an open set. Convert it to
symmetric arrays there and use the smooth inverse to obtain
nondegeneracy of the pullback on the entire open source.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Cap.Normal

open Sobolev (axis)
open Registration.Gauge (changed changed_apply metric_changed axis_ext)

def asArray (H : X → Chart.Form X) (x : X) : Sym 4 :=
  symmetric (Matrix.of fun i j =>
    (H x (axis i) (axis j) + H x (axis j) (axis i)) / 2)
    (Matrix.IsSymm.ext fun _ _ => by simp only [Matrix.of_apply,add_comm])

def pulled (H : X → Chart.Form X) (Z : OpenPartialHomeomorph X X) : X → Sym 4 :=
  changed (asArray H) Z.symm

variable {H : X → Chart.Form X} {Z : OpenPartialHomeomorph X X} {U : Set X} {x : X}
    (hH : Chart.IsMetricOn H U) (hz : ContDiffOn ℝ ∞ Z Z.source)
    (hi : ContDiffOn ℝ ∞ Z.symm Z.target) (hm : MapsTo Z Z.source U)

include hH in
theorem metric_asArray (hx : x ∈ U) : metric (asArray H) x = H x := by
  refine axis_ext fun i => axis_ext fun j => ?_
  rw [metric_axis]
  change (H x (axis i) (axis j) + H x (axis j) (axis i)) / 2 = H x (axis i) (axis j)
  rw [hH.symm x hx (axis j)]
  ring

include hH hm in
theorem metric_pulled (hx : x ∈ Z.source) (u v : X) :
    metric (pulled H Z) x u v = H (Z x) (fderiv ℝ Z x u) (fderiv ℝ Z x v) := by
  rw [pulled,metric_changed]
  change metric (asArray H) (Z x) (fderiv ℝ Z x u) (fderiv ℝ Z x v) = _
  rw [metric_asArray hH (hm hx)]

include hH hz hm in
theorem smooth_pulled : ContDiffOn ℝ ∞ (pulled H Z) Z.source := by
  have hd := hz.fderiv_of_isOpen Z.open_source (m := ∞) (by simp)
  apply symmetric_smooth
  intro i j
  apply (((hH.smooth.comp hz hm).clm_apply (hd.clm_apply
    (contDiffOn_const (c := axis i)))).clm_apply (hd.clm_apply
      (contDiffOn_const (c := axis j)))).congr
  intro x hx
  exact (metric_axis _ _ _ _).symm.trans (metric_pulled hH hm hx _ _)

include hz hi in
theorem derivative_bijective (hx : x ∈ Z.source) : Function.Bijective (fderiv ℝ Z x) := by
  have hf := (hz.contDiffAt (Z.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hg := (hi.contDiffAt (Z.open_target.mem_nhds (Z.map_source hx))).differentiableAt
    (by simp)
  have hh := (hg.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq ((Z.open_source.eventually_mem hx).mono
      (fun _ hy => Z.left_inv hy)))
  have hinj : Function.Injective (fderiv ℝ Z x) :=
    Function.LeftInverse.injective (g := fderiv ℝ Z.symm (Z x)) fun u => DFunLike.congr_fun hh u
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ Z x).toLinearMap) rfl).mp hinj⟩

include hH hz hi hm

theorem regular_pulled : MapsTo (pulled H Z) Z.source Einstein.regular := by
  intro x hx
  have h := derivative_bijective hz hi hx
  have hb : (metric (pulled H Z) x).IsInvertible := by
    apply Chart.Form.invertible_of_injective
    intro u v huv
    apply h.1
    apply (hH.invertible (Z x) (hm hx)).injective
    ext w
    obtain ⟨w,rfl⟩ := h.2 w
    rw [← metric_pulled hH hm hx,← metric_pulled hH hm hx,huv]
  change IsUnit (pulled H Z x).val
  rw [← gram_metric,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact Chart.gram_det_ne_zero hb _

theorem pullback :
    Chart.MetricPullbackOn Z (metric (pulled H Z)) H Z.source Z.source U :=
  ⟨isMetricOn Z.open_source (smooth_pulled hH hz hm) (regular_pulled hH hz hi hm),
    hH,hz,Z.open_source.uniqueDiffOn,Subset.rfl,hm,rfl,fun _ hx => metric_pulled hH hm hx⟩

end Curvature.Einstein.Cap.Normal
