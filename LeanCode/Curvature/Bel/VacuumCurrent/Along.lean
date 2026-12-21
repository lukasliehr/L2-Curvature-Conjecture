import Curvature.Bel.VacuumCurrent.Motion
import Curvature.Bel.VacuumCurrent.Triple

/-!
# The current in the parallel frame

Lemma 19.47 (`st:fd021-1:vacuum-current`). Work on the whole
extension neighbourhood. Only at the centre do we use the symmetries
of the Bel tensor. The extension of the covector uses the dual-free
polynomial on both sides.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Region.Current
open Chart Tensor Coarea.Connection VacuumDivergence

variable (e : Basis Slot ℝ ChartPoint) {G : Metric} {U : Set ChartPoint}
    {p : ChartPoint} (v : ChartPoint) (Y : ChartPoint → ChartPoint)

theorem frame_value (hg : IsMetricOn G U) (hp : p ∈ U) (i : Slot) :
    (fun t => covector e G Y (p + t • v) (moved G p v t (e i))) =ᶠ[𝓝 (0:ℝ)]
      fun t => triple (Qpath e G p v t) (coordinates e G p v Y t) i := by
  have hc : Continuous (fun t : ℝ => p + t • v) := by fun_prop
  filter_upwards [motion_invertible (christoffel G p v),
    hc.continuousAt.eventually (hg.isOpen.eventually_mem
      (show p + (0:ℝ) • v ∈ U by simpa))] with t ht hu
  let x := p + t • v
  let H := motion (christoffel G p v) t
  obtain ⟨B,hB⟩ := ht
  change B.toContinuousLinearMap = H at hB
  let b := e.map B.symm.toLinearEquiv
  have hb (j) : b j = moved G p v t (e j) := by
    change B.symm (e j) = H.inverse (e j)
    rw [← hB,ContinuousLinearMap.inverse_equiv]
    rfl
  have hi : (G x).toBilinForm.Nondegenerate :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
      (B := (G x).toBilinForm) e).mpr (gram_det_ne_zero (hg.invertible x hu) e)
  let L := (G x).toBilinForm.toDual hi
  let A := bilinear L (curvatureTensor G x) (curvatureTensor G x)
  have he (c : Basis Slot ℝ ChartPoint) : entries c A = array c G x := array_eq c hg hu L
    (fun _ _ => rfl)
  have hh : movedGram e G p v t = gram (G x) b := by
    ext j k
    rw [gram_apply,hb,hb]
    rfl
  have hr : Rpath e G p v t = curvatureArray b G x := by
    funext a r c d
    unfold Rpath curvatureArray
    rw [hb,hb,hb,hb]
    have eq : (fun j : Slot => moved G p v t (![e a,e r,e c,e d] j)) =
        ![moved G p v t (e a),moved G p v t (e r),moved G p v t (e c),moved G p v t (e d)] := by
      funext j; fin_cases j <;> rfl
    simp only [eq]
    rfl
  have hq : Qpath e G p v t = entries b A := by rw [he,Qpath,hh,hr]; rfl
  have hy : coordinates e G p v Y t = ⇑(b.repr (Y x)) := by
    funext j
    rw [show b = e.map B.symm.toLinearEquiv from rfl,Basis.map_repr]
    change e.repr (H (Y x)) j = e.repr (B (Y x)) j
    rw [← hB]; rfl
  rw [hq,hy,triple_apply,hb]
  exact covector_eq e G Y x A (he e) _

def vector (e : Basis Slot ℝ ChartPoint) (G : Metric) (Y : ChartPoint → ChartPoint)
    (x : ChartPoint) := -(G x).inverse (covector e G Y x)

theorem vector_smooth (hg : IsMetricOn G U) (hy : ContDiffOn ℝ ∞ Y U) :
    ContDiffOn ℝ ∞ (vector e G Y) U :=
  (hg.smooth_inverse.clm_apply (covector_smooth e hg hy)).neg

theorem vector_deriv (hg : IsMetricOn G U) (hp : p ∈ U) (hy : ContDiffOn ℝ ∞ Y U) (i : Slot) :
    let J := vector e G Y
    HasDerivAt (fun t => triple (Qpath e G p v t) (coordinates e G p v Y t) i)
      (-G p (fderiv ℝ J p v + christoffel G p v (J p)) (e i)) 0 := by
  let J := vector e G Y
  have hc : Continuous (fun t : ℝ => p + t • v) := by fun_prop
  have he : (fun t => triple (Qpath e G p v t) (coordinates e G p v Y t) i) =ᶠ[𝓝 (0:ℝ)]
      fun t => -G (p + t • v) (J (p + t • v)) (moved G p v t (e i)) := by
    filter_upwards [frame_value e v Y hg hp i,
      hc.continuousAt.eventually (hg.isOpen.eventually_mem
        (show p + (0:ℝ) • v ∈ U by simpa))] with t ht hu
    rw [← ht]
    unfold J
    simp only [vector,map_neg,neg_apply,(hg.invertible _ hu).self_apply_inverse,neg_neg]
  have hx := (hg.smooth.contDiffAt (hg.isOpen.mem_nhds hp)).differentiableAt (by simp)
  have hj : DifferentiableAt ℝ J p :=
    ((vector_smooth e Y hg hy).contDiffAt (hg.isOpen.mem_nhds hp)).differentiableAt (by simp)
  have hi := (motion_inverse_deriv (christoffel G p v)).clm_apply (hasDerivAt_const (0:ℝ) (e i))
  have hd := ((hx.hasFDerivAt.hasLineDerivAt v).clm_apply
    (hj.hasFDerivAt.hasLineDerivAt v)).clm_apply hi
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  simp only [motion_zero,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,
    zero_smul,add_zero,map_zero,neg_apply,add_apply,hg.compatible hp,map_neg] at hd
  convert! hd.neg using 1
  simp only [map_add,add_apply]
  ring

end Curvature.Bel.Region.Current
