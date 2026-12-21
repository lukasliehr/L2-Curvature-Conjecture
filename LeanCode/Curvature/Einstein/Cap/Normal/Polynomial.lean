import Curvature.Einstein.Cap.Normal.Basic
import Curvature.Geometry.HalfSpaceInverse

/-!
# The polynomial collar and its first two derivatives

For `st:einstein-b:cap-matching:same-side`, only the acceleration at
time zero must agree with the geodesic equation. All time derivatives
are taken on the open extension of the chart.
-/

open Filter Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Cap.Normal

open Sobolev (axis)
open CanonicalData (sliceIn spatialOut sliceIn_axis)

def poly (q v a : Space → X) (x : X) : X :=
  q (spacePart x) + x 0 • v (spacePart x) + (x 0 * x 0 / 2) • a (spacePart x)

variable {q v a : Space → X} {U : Set Space} {y : Space} {x : X}

theorem poly_smooth (hq : ContDiffOn ℝ ∞ q U) (hv : ContDiffOn ℝ ∞ v U)
    (ha : ContDiffOn ℝ ∞ a U) : ContDiffOn ℝ ∞ (poly q v a) (spacePart ⁻¹' U) := by
  have hs : ContDiffOn ℝ ∞ spacePart (spacePart ⁻¹' U) := spatialOut.contDiff.contDiffOn
  have ht : ContDiffOn ℝ ∞ (fun z : X => z 0) (spacePart ⁻¹' U) :=
    (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).contDiff.contDiffOn
  exact ((hq.comp hs (mapsTo_preimage _ _)).add (ht.smul (hv.comp hs (mapsTo_preimage _ _)))).add
    (((ht.mul ht).div_const 2).smul (ha.comp hs (mapsTo_preimage _ _)))

theorem poly_zero (q v a : Space → X) (hx : x 0 = 0) :
    poly q v a x = q (spacePart x) := by simp [poly,hx]

private theorem time_line (y : Space) (t : ℝ) :
    HasDerivAt (fun s => point s y) (axis 0) t := by
  rw [← spacetime_time]
  exact spacetime.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

theorem poly_velocity {t : ℝ} (hd : DifferentiableAt ℝ (poly q v a) (point t y)) :
    fderiv ℝ (poly q v a) (point t y) (axis 0) = v y + t • a y := by
  have hh := hd.hasFDerivAt.comp_hasDerivAt t (time_line y t)
  have ht : HasDerivAt (fun s : ℝ => s * s / 2) t t := by
    convert ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2 using 1
    all_goals first | rfl | ring
  apply hh.unique
  simpa only [Function.comp_def,poly,point_time,spacePart_point,one_smul] using!
    (((hasDerivAt_id' t).smul_const (v y)).const_add (q y)).add (ht.smul_const (a y))

theorem poly_normal (hd : DifferentiableAt ℝ (poly q v a) x) (hx : x 0 = 0) :
    fderiv ℝ (poly q v a) x (axis 0) = v (spacePart x) := by
  have h := poly_velocity (q := q) (v := v) (a := a) (t := x 0) (y := spacePart x)
      (by rw [point_spacePart]; exact hd)
  rwa [point_spacePart,hx,zero_smul,add_zero] at h

theorem slice_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {Q : Space → E} (hd : DifferentiableAt ℝ f x)
    (hx : x 0 = 0) (he : f ∘ sliceIn =ᶠ[𝓝 (spacePart x)] Q) (w : Space) :
    fderiv ℝ f x (point 0 w) = fderiv ℝ Q (spacePart x) w := by
  have hl : sliceIn (spacePart x) = x := by
    change point 0 (spacePart x) = x
    rw [← hx,point_spacePart]
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hl.symm ▸ hd) sliceIn.differentiableAt,sliceIn.fderiv,hl] at h
  exact DFunLike.congr_fun h w

theorem poly_space (hd : DifferentiableAt ℝ (poly q v a) x) (hx : x 0 = 0) (w : Space) :
    fderiv ℝ (poly q v a) x (point 0 w) = fderiv ℝ q (spacePart x) w :=
  slice_derivative hd hx (Eventually.of_forall (fun z => by
    simp [poly])) w

theorem poly_deriv (hd : DifferentiableAt ℝ (poly q v a) x) (hx : x 0 = 0) (w : X) :
    fderiv ℝ (poly q v a) x w = w 0 • v (spacePart x) + fderiv ℝ q (spacePart x) (spacePart w) := by
  have hw : w 0 • axis 0 + point 0 (spacePart w) = w := by
    ext i
    cases i using Fin.cases <;> simp [axis,spacePart]
  calc
    _ = fderiv ℝ (poly q v a) x (w 0 • axis 0 + point 0 (spacePart w)) := by rw [hw]
    _ = _ := by rw [map_add,map_smul,poly_normal hd hx,poly_space hd hx]

variable {O : Set X} (ho : IsOpen O) (hs : ContDiffOn ℝ ∞ (poly q v a) O)
    (hm : x ∈ O) (hx : x 0 = 0)

include ho hs hm hx in
theorem poly_acceleration :
    fderiv ℝ (fderiv ℝ (poly q v a)) x (axis 0) (axis 0) = a (spacePart x) := by
  let y := spacePart x
  have hy : point 0 y = x := by unfold y; rw [← hx,point_spacePart]
  have he : (fun t => fderiv ℝ (poly q v a) (point t y) (axis 0)) =ᶠ[𝓝 0]
      (fun t : ℝ => v y + t • a y) := by
    filter_upwards [(time_line y 0).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (hy.symm ▸ hm))] with t ht
    exact poly_velocity ((hs.contDiffAt (ho.mem_nhds ht)).differentiableAt (by simp))
  have hd := (((hs.fderiv_of_isOpen ho (m := ∞) (by simp)).contDiffAt
    (ho.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have ht := time_line y 0
  have hl := Chart.hasFDerivAt_eval hd (axis 0)
  rw [← hy] at hl
  have hr : HasDerivAt (fun t : ℝ => v y + t • a y) (a y) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (a y)).const_add (v y)
  have hr' := hr.congr_of_eventuallyEq he
  have hh := hl.comp_hasDerivAt 0 ht
  have h := hh.unique hr'
  rw [hy] at h
  exact h

include ho hs hm hx in
theorem poly_mixed (w : Space) :
    fderiv ℝ (fderiv ℝ (poly q v a)) x (point 0 w) (axis 0) =
      fderiv ℝ v (spacePart x) w := by
  have hy : sliceIn (spacePart x) = x := by
    change point 0 (spacePart x) = x
    rw [← hx,point_spacePart]
  have hd := (((hs.fderiv_of_isOpen ho (m := ∞) (by simp)).contDiffAt
    (ho.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have hl := Chart.hasFDerivAt_eval hd (axis 0)
  have he : (fun z => fderiv ℝ (poly q v a) z (axis 0)) ∘ sliceIn =ᶠ[𝓝 (spacePart x)] v := by
    filter_upwards [sliceIn.continuous.continuousAt.preimage_mem_nhds
      (ho.mem_nhds (hy.symm ▸ hm))] with y ht
    have hh := poly_normal ((hs.contDiffAt (ho.mem_nhds ht)).differentiableAt (by simp)) rfl
    simpa only [Function.comp_apply,CanonicalData.sliceIn_apply,spacePart_point] using hh
  have hh := slice_derivative hl.differentiableAt hx he w
  rw [hl.fderiv] at hh
  exact hh

end Curvature.Einstein.Cap.Normal
