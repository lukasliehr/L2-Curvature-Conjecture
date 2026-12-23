import Curvature.Optical.FixedFace.Traces.Closed
import Curvature.Geometry.NormalFoliation.Basic

/-!
# Derivatives on the closed cylinder

For `st:fd109-3:face`. The time derivative and the derivative along the sections use the closed
cylinder, so they are one-sided at the caps and keep smoothness up to both caps.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Traces

open Sharp (X)
open RaySup (strip)
open NormalFoliation (spaceL)

variable {S : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The time derivative on the closed cylinder. -/
def dtime (S : ℝ) (f : ℝ × X → V) (z : ℝ × X) : V := fderivWithin ℝ f (strip S) z (1,0)

/-- The derivative along the sections on the closed cylinder. -/
def dsect (S : ℝ) (u : ℝ × X → ℝ) (z : ℝ × X) : X →L[ℝ] ℝ :=
  (fderivWithin ℝ u (strip S) z).comp (spaceL X)

theorem dtime_smooth (hS : 0 < S) {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f (strip S)) :
    ContDiffOn ℝ ∞ (dtime S f) (strip S) :=
  (hf.fderivWithin (strip_unique hS) (by simp)).clm_apply contDiffOn_const

theorem dsect_smooth (hS : 0 < S) {u : ℝ × X → ℝ} (hu : ContDiffOn ℝ ∞ u (strip S)) :
    ContDiffOn ℝ ∞ (dsect S u) (strip S) :=
  (hu.fderivWithin (strip_unique hS) (by simp)).clm_comp contDiffOn_const

theorem ray_time {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f (strip S)) {z : ℝ × X}
    (hz : z ∈ strip S) :
    HasDerivWithinAt (fun t => f (t,z.2)) (dtime S f z) (Icc 0 S) z.1 := by
  have hd := ((hf z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hm : MapsTo (fun t : ℝ => ((t,z.2) : ℝ × X)) (Icc 0 S) (strip S) :=
    fun _ ht => mk_mem_prod ht (mem_univ _)
  exact hd.comp_hasDerivWithinAt z.1 ((hasDerivWithinAt_id _ _).prodMk
    (hasDerivWithinAt_const _ _ _)) hm

theorem dt_eq (hS : 0 < S) {u : ℝ × X → ℝ} (hu : ContDiffOn ℝ ∞ u (strip S)) {z : ℝ × X}
    (hz : z ∈ strip S) : RaySup.dt S u z = dtime S u z :=
  (ray_time hu hz).derivWithin (uniqueDiffOn_Icc hS z.1 hz.1)

end Curvature.Optical.FixedFace.Traces
