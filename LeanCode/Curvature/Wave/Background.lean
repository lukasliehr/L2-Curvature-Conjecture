import Curvature.Wave.Background.Integration
import Curvature.Wave.Background.Norms
import Curvature.Wave.Background.Interval
import Curvature.Analysis.CompactParameter
import Curvature.Analysis.MixedProduct

/-!
# Wave background

Part 4, Remark 18.1 (`st:wave:background`), part04.tex lines 25–248.

* `Background.Integration` gives Fubini, substitution and convergence.
* `Background.Norms` gives compactness, Cauchy–Schwarz, Hilbert norms and
  completeness.
* `Background.Interval` treats the oriented interval and endpoint derivatives,
  continuous primitives, the bound by the speed integral and Leibniz's rule.
* Calculus (b) and matrix inversion in (f) are precisely
  `Curvature.contDiffOn_setIntegral_compact` and `Curvature.contDiffOn_matrix_inv`.
* The product identities in (b) of the last item are exactly
  `Curvature.Mixed.matrix_vector_open`, `Curvature.Mixed.matrix_matrix_open`,
  `Curvature.Mixed.matrix_vector_slab` and `Curvature.Mixed.matrix_matrix_slab`.

Here we prove the remaining statement of calculus (f). At a face we assume
only continuity of the two indicated mixed derivatives up to the face and
C² regularity on the interior.
-/

open Filter Set
open scoped ContDiff Topology

namespace Curvature.Wave

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Commutation on an open set, including real or complex targets
considered as real normed spaces. -/
theorem mixed_commute_open {U : Set V} {f : V → E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (v w : V) :
    EqOn (Sobolev.directional [v,w] f) (Sobolev.directional [w,v] f) U :=
  Sobolev.directional_perm (j := 2) hU hf (by simp) (List.Perm.swap _ _ _)

/-- First take the derivative in direction `w`, then in direction `v`,
both within the original domain. -/
noncomputable def mixedWithin (U : Set V) (f : V → E) (v w : V) (x : V) : E :=
  fderivWithin ℝ (fun y ↦ fderivWithin ℝ f U y w) U x v

theorem mixedWithin_interior {U : Set V} {x : V} (hx : x ∈ interior U)
    (f : V → E) (v w : V) :
    mixedWithin U f v w x = Sobolev.directional [v,w] f x := by
  have he : (fun y ↦ fderivWithin ℝ f U y w) =ᶠ[𝓝 x] (fun y ↦ fderiv ℝ f y w) := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)]
  unfold mixedWithin
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx), he.fderiv_eq]
  rfl

/-- Continuity of the two mixed partials suffices to pass from the
interior to both time faces, even on a relatively open patch. -/
theorem mixed_commute_slab {a b : ℝ} {Ω : Set V} {W : Set (ℝ × V)}
    {f : ℝ × V → E} (hab : a < b) (hΩ : IsOpen Ω) (hW : IsOpen W)
    (v w : ℝ × V) (hf : ContDiffOn ℝ 2 f (interior (Mixed.slab a b Ω W)))
    (hvw : ContinuousOn (mixedWithin (Mixed.slab a b Ω W) f v w) (Mixed.slab a b Ω W))
    (hwv : ContinuousOn (mixedWithin (Mixed.slab a b Ω W) f w v) (Mixed.slab a b Ω W)) :
    EqOn (mixedWithin (Mixed.slab a b Ω W) f v w)
      (mixedWithin (Mixed.slab a b Ω W) f w v) (Mixed.slab a b Ω W) := by
  intro x hx
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (Mixed.slab_subset_closure_interior hab hΩ hW hx)
  refine tendsto_nhds_unique_of_eventuallyEq ((hvw x hx).mono interior_subset)
    ((hwv x hx).mono interior_subset) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [mixedWithin_interior hy, mixedWithin_interior hy]
  exact mixed_commute_open isOpen_interior hf v w hy

end Curvature.Wave
