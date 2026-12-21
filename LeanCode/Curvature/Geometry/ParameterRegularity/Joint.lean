import Curvature.Geometry.ParameterRegularity.Basic
import Curvature.Optical.Background.Partials
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Differentiability from the individual partial derivatives

For `st:fd010-1:parameter-calculus`, recover the full first spatial
differential from the continuous coordinate derivatives on each slice.
Combining the two partial differentials gives joint C¹ on the interior.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Parameter
open Sobolev (Domain axis)

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {U : Set (Domain d)} {f : ℝ × Domain d → E} {t : ℝ}

omit [NormedSpace ℝ E] in
theorem continuous_slice (h : ContinuousOn f (I ×ˢ U)) (ht : t ∈ I) :
    ContinuousOn (fun x => f (t,x)) U :=
  h.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)

/-- The coordinate criterion works on the full slice, even in dimension zero. -/
theorem smooth_slice (ho : IsOpen U)
    (hc : ∀ l, ContinuousOn (fun x => spatial l f (t,x)) U)
    (h : ∀ l i x, x ∈ U → HasLineDerivAt ℝ (fun y => spatial l f (t,y))
      (spatial (i :: l) f (t,x)) x (axis i)) :
    ContDiffOn ℝ ∞ (fun x => f (t,x)) U := by
  have ha (l) := Optical.coordinate_partials (f := fun x => spatial l f (t,x)) ho
    (fun i => hc (i :: l)) (h l)
  have he (k : ℕ) (l) : ContDiffOn ℝ k (fun x => spatial l f (t,x)) U := by
    induction k generalizing l with
    | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using hc l
    | succ k ih =>
      rw [Nat.cast_succ]
      refine contDiffOn_succ_of_fderiv_apply ((ha l).1.differentiableOn one_ne_zero)
        (by simp) fun v => ?_
      refine (ContDiffOn.sum (s := Finset.univ)
        (fun i _ => (ih (i :: l)).const_smul (v i))).congr ?_
      intro x hx
      rw [fderivWithin_of_isOpen ho hx]
      exact (ha l).2 x hx v
  exact contDiffOn_infty.mpr fun k => he k []

theorem Regular.spatial_smooth (h : Regular I U f) (ht : t ∈ I) :
    ContDiffOn ℝ ∞ (fun x => f (t,x)) U :=
  smooth_slice (f := f) (t := t) h.openSpace (fun l => continuous_slice (h.level l).continuous ht)
    (fun l i x hx => (h.level l).hasSpace i t ht x hx)

/-- The word convention agrees with ordered Fréchet derivatives whenever
a fixed-time slice is being used. -/
theorem Regular.spatial_eq (h : Regular I U f) (ht : t ∈ I) (l : List (Fin d)) :
    EqOn (fun x => spatial l f (t,x))
      (Sobolev.directional (l.map axis) (fun x => f (t,x))) U := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro x hx
    have hh := ((h.word l).spatial_smooth ht).contDiffAt (h.openSpace.mem_nhds hx)
    exact (hh.differentiableAt (by simp)).lineDeriv_eq_fderiv.trans
      (DFunLike.congr_fun (ih.eventuallyEq_of_mem (h.openSpace.mem_nhds hx)).fderiv_eq (axis i))

/-- The spatial differential has jointly continuous columns. -/
def spatialD (f : ℝ × Domain d → E) (z : ℝ × Domain d) : Domain d →L[ℝ] E :=
  ∑ i, (EuclideanSpace.proj i).smulRight (space i f z)

theorem Regular.hasSpatialD (h : Regular I U f) {z : ℝ × Domain d} (hz : z ∈ I ×ˢ U) :
    HasFDerivAt (fun x => f (z.1,x)) (spatialD f z) z.2 := by
  have hc := Optical.coordinate_partials (f := fun x => f (z.1,x)) h.openSpace
    (fun i => continuous_slice (h.level [i]).continuous hz.1)
    (fun i => h.base.hasSpace i _ hz.1)
  have he : fderiv ℝ (fun x => f (z.1,x)) z.2 = spatialD f z := by
    ext v
    rw [hc.2 _ hz.2,spatialD,sum_apply]
    rfl
  rw [← he]
  exact ((hc.1.differentiableOn one_ne_zero).differentiableAt (h.openSpace.mem_nhds hz.2)).hasFDerivAt

theorem Regular.spatialD_continuous (h : Regular I U f) :
    ContinuousOn (spatialD f) (I ×ˢ U) := by
  unfold spatialD
  exact continuousOn_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ (Domain d) E) (EuclideanSpace.proj i)).continuous.comp_continuousOn
      (h.level [i]).continuous

theorem Regular.joint (h : Regular I U f) : ContDiffOn ℝ 1 f (interior I ×ˢ U) := by
  have hi : interior I ×ˢ U ⊆ I ×ˢ U := prod_mono interior_subset Subset.rfl
  have ht : ContinuousOn (fun z => ContinuousLinearMap.toSpanSingleton ℝ (time I f z)) (I ×ˢ U) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ E) (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn
      h.base.continuousTime
  exact (Optical.continuous_partials (f := f) (isOpen_interior.prod h.openSpace)
    (ht.mono hi) (h.spatialD_continuous.mono hi) (fun z hz =>
      ((h.base.hasTime _ (interior_subset hz.1) _ hz.2).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hz.1)).hasFDerivAt)
    (fun _ hz => h.hasSpatialD (hi hz))).1

end Curvature.Parameter
