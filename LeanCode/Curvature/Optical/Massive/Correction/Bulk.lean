import Curvature.Optical.Massive.Besov
import Curvature.Optical.Massive.Arrays.Time.Map

/-!
# Joint classes in the last step of the corrected time estimate

The Fourier sum is an extended quantity. Subtraction is estimated
block by block. A constant contraction commutes with the spatial
slices of a joint L² class.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction

open Sharp (X time slab Cutoff)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae)
open Besov (Bulk mem_admissible)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

variable {s : ℝ} {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]

omit [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W] in
theorem slice_sub (f g : Bulk s W) :
    slice volume (f - g : Bulk s W) =ᵐ[intervalMeasure s]
      fun t => slice volume f t - slice volume g t := by
  filter_upwards [Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_sub f g),
    (mem_admissible (Lp.memLp f)).two rfl,(mem_admissible (Lp.memLp g)).two rfl]
    with t ht hf hg
  exact slice_of_ae (ht.trans ((hf.sub hg).symm.trans (Lp.coeFn_sub _ _).symm))

theorem fourier_sub (χ : Cutoff) (f g : Bulk s W) :
    Xq χ .two (f - g : Bulk s W) ≤ Xq χ .two f + Xq χ .two g := by
  rw [Besov.Xq_complex χ (mem_admissible (Lp.memLp _)),
    Besov.Xq_complex χ (mem_admissible (Lp.memLp f)),
    Besov.Xq_complex χ (mem_admissible (Lp.memLp g)),
    complexX,complexX,complexX,Z,Z,Z,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [T_two,T_two,T_two,eLpNorm_enorm,eLpNorm_enorm,eLpNorm_enorm]
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_sub_le
    ((Besov.measurable χ f).2 i).aestronglyMeasurable
    ((Besov.measurable χ g).2 i).aestronglyMeasurable (by norm_num))
  filter_upwards [slice_sub f g] with t ht
  simp only [ht,map_sub,Pi.sub_apply]

abbrev contract (A : W →L[ℂ] V) (u : Bulk s W) : Bulk s V := A.compLpL 2 _ u

omit [CompleteSpace W] [CompleteSpace V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] in
theorem slice_contract (A : W →L[ℂ] V) (u : Bulk s W) :
    slice volume (contract A u) =ᵐ[intervalMeasure s] fun t => A.compLpL 2 volume (slice volume u t) := by
  filter_upwards [Measure.ae_ae_eq_curry_of_prod (A.coeFn_compLpL u),
    (mem_admissible (Lp.memLp u)).two rfl] with t ht hu
  exact slice_of_ae (ht.trans ((hu.symm.fun_comp A).trans (A.coeFn_compLpL _).symm))

omit [CompleteSpace W] [CompleteSpace V] in
theorem fourier_contract (χ : Cutoff) (A : W →L[ℂ] V) (u : Bulk s W) :
    Xq χ .two (contract A u) ≤ ‖A‖ₑ * Xq χ .two u := by
  rw [Xq_eq χ (mem_admissible (Lp.memLp (contract A u))),
    Xq_eq χ (mem_admissible (Lp.memLp u)),realX_congr χ (slice_contract A u)]
  exact Arrays.realX_map χ (A.restrictScalars ℝ) (slice volume u)

end Curvature.Optical.Massive.Correction
