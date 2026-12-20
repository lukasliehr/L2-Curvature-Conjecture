import Curvature.Extension.Classical.Annuli
import Curvature.Extension.Radial.Profiles

/-!
# The paired kernel and the integral on a shell

The kernel values in `st:classical-extension:annulus-higher` carry the
symmetry and the second-slot trace identity at every point.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

def pairedKernel (a : Radial.Dir) (z : X) : SourceValue →L[ℝ] CorrectionValue := by
  let L : SourceValue →ₗ[ℝ] Sym := (entries.symm.toLinearMap.comp
    ((Radial.K₂ a z).comp (WithLp.fstL 2 ℝ ℝ X).toLinearMap)).codRestrict Sym
      fun u => (mem_Sym _).mpr (by
        change (entries (entries.symm (Radial.K₂ a z u.fst))).IsSymm
        rw [LinearEquiv.apply_symm_apply]
        exact Radial.K₂_symm _ _ _)
  let R : SourceValue →ₗ[ℝ] Sym0 := (entries.symm.toLinearMap.comp
    ((Radial.K₁ a z).comp (WithLp.sndL 2 ℝ ℝ X).toLinearMap)).codRestrict Sym0
      fun u => (mem_Sym0 _).mpr (by
        change (entries (entries.symm (Radial.K₁ a z u.snd))).IsSymm ∧
          (entries (entries.symm (Radial.K₁ a z u.snd))).trace = 0
        rw [LinearEquiv.apply_symm_apply]
        exact ⟨Radial.K₁_symm _ _ _, Radial.K₁_trace _ _ _⟩)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ Sym Sym0).symm.toContinuousLinearMap.comp
    (L.prod R).toContinuousLinearMap

theorem pairedKernel_fst (a : Radial.Dir) (z : X) (u : SourceValue) :
    entries (pairedKernel a z u).fst.val = Radial.K₂ a z u.fst := rfl

theorem pairedKernel_snd (a : Radial.Dir) (z : X) (u : SourceValue) :
    entries (pairedKernel a z u).snd.val = Radial.K₁ a z u.snd := rfl

def shellConvolve (w : Radial.Dir → X → SourceValue) (x : X) : CorrectionValue :=
  ∑ a, ∫ y, pairedKernel a (x - y) (w a y)

end Curvature.Extension.Classical.Interior
