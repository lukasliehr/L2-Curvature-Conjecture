import Curvature.Exterior.Column.Maps
import Curvature.Registration.Scalar.Flow.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Motion along a physical vertical segment

For `st:fd094-1:comparison`, the lapse is positive and the image
normal is close to the forward time axis. Hence the output time
is strictly increasing. The full displacement estimate integrates
the velocity bound on the same closed interval.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Column.Unscale

open Einstein (X SpatialVector point spacePart)
open Einstein.BottomConstraints (domain Data mem_domain)
open Sobolev (axis)

theorem speed {v : X} (hv : ‖v - axis 0‖ ≤ 1/100) : 0 < v 0 ∧ ‖v‖ ≤ 2 := by
  have hh := (PiLp.norm_apply_le (v - axis 0) 0).trans hv
  simp only [PiLp.sub_apply,axis,PiLp.single_apply,ite_true,Real.norm_eq_abs,abs_le] at hh
  exact ⟨by linarith only [hh.1],(norm_le_norm_sub_add v (axis 0)).trans
    (by rw [Sobolev.norm_axis]; linarith only [hv])⟩

variable {f : Fields} {U : Set SpatialVector} {G : X → Chart.Form X} {F : X → X}
    {x : SpatialVector} {t : ℝ} (d : Data f.S univ f.n f.g)
    (h : Column.Isometry f U G F) (hx : x ∈ U)

include d h hx

theorem vertical (ht : t ∈ Icc 0 f.S) :
    HasDerivWithinAt (fun r => F (point r x))
      (f.n (point t x) • push f U F (point t x)) (Icc 0 f.S) t := by
  have hm : MapsTo (fun r => point r x) (Icc 0 f.S) (domain f.S U) :=
    fun _ hr => mem_domain.mpr ⟨hr,hx⟩
  have hg : HasDerivAt (fun r => point r x) (axis 0) t := by
    rw [← Einstein.spacetime_time]
    exact Einstein.spacetime.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hd := ((Registration.Scalar.smooth_of_germs h.extendsAt).differentiableOn
    (by simp) _ (hm ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hg.hasDerivWithinAt hm
  have hn := d.positive (point t x) (mem_domain.mpr ⟨ht,mem_univ _⟩)
  have he : (axis 0 : X) = f.n (point t x) • f.T (point t x) :=
    (smul_inv_smul₀ hn.ne' _).symm
  rw [he,map_smul] at hd
  exact hd

variable (hv : ∀ z ∈ domain f.S U, ‖push f U F z - axis 0‖ ≤ 1/100)
include hv

theorem strict_time : StrictMonoOn (fun r => F (point r x) 0) (Icc 0 f.S) := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd (r) (hr : r ∈ Icc 0 f.S) :
      HasDerivWithinAt (fun v => F (point v x) 0)
        (f.n (point r x) * push f U F (point r x) 0) (Icc 0 f.S) r :=
    L.hasFDerivAt.comp_hasDerivWithinAt r (vertical d h hx hr)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 f.S)
    (fun r hr => (hd r hr).continuousWithinAt) fun r hr => ?_
  have ht := interior_subset hr
  rw [((hd r ht).hasDerivAt (mem_interior_iff_mem_nhds.mp hr)).deriv]
  exact mul_pos (d.positive _ (mem_domain.mpr ⟨ht,mem_univ _⟩))
    (speed (hv _ (mem_domain.mpr ⟨ht,hx⟩))).1

theorem move (hl : ∀ z ∈ domain f.S univ, f.n z ≤ 1)
    (h₀ : F (point 0 x) = point 0 x) (ht : t ∈ Icc 0 f.S) :
    ‖F (point t x) - point 0 x‖ ≤ 2 * t := by
  have hb (r) (hr : r ∈ Icc 0 f.S) : ‖f.n (point r x) • push f U F (point r x)‖ ≤ 2 := by
    have hu : point r x ∈ domain f.S univ := mem_domain.mpr ⟨hr,mem_univ _⟩
    rw [norm_smul,Real.norm_of_nonneg (d.positive _ hu).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hl _ hu)).trans
      (speed (hv _ (mem_domain.mpr ⟨hr,hx⟩))).2
  have hh := (convex_Icc (0:ℝ) f.S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => vertical d h hx hr) hb (left_mem_Icc.mpr d.duration.le) ht
  simpa only [h₀,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] using hh

end Curvature.Exterior.Column.Unscale
