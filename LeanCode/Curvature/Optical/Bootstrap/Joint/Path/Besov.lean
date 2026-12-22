import Curvature.Optical.Bootstrap.Joint.Path.Bounds

/-!
# Real Fourier sums on continuous paths

For `st:fd112-2:mass`, take the essential time supremum after
applying each constant real projection. Linearity holds on every
specified spatial class, so no countable time selection is needed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint.Path

open Sharp (X Cutoff slab time realProject)
open Planar.Bands (realFourier measurable_realFourier)
open Fourier.ProductL2 (slice slice_of_ae)

variable {s : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u v : PlaneEvent → E}

theorem besov_add (hu : Path s u) (C : Cutoff) (hv : Path s v) :
    realFourier C ⊤ s (u+v) ≤ realFourier C ⊤ s u + realFourier C ⊤ s v := by
  rw [realFourier,realFourier,realFourier,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_add_le
    (measurable_realFourier C hu.mem.1 i) (measurable_realFourier C hv.mem.1 i) le_top)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have he : slice volume (u+v) t = slice volume u t + slice volume v t :=
    slice_of_ae (((slice_ae hu.continuous ht).add (slice_ae hv.continuous ht)).symm.trans
      (Lp.coeFn_add _ _).symm)
  simp only [he,map_add,Pi.add_apply]

theorem besov_neg (hu : Path s u) (C : Cutoff) :
    realFourier C ⊤ s (-u) = realFourier C ⊤ s u := by
  refine tsum_congr fun j => ?_
  refine Eq.trans (eLpNorm_congr_ae ?_) (eLpNorm_neg
    (fun t => realProject C j (slice volume u t)) ⊤ (time s))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have he : slice volume (-u) t = -slice volume u t :=
    slice_of_ae ((slice_ae hu.continuous ht).neg.symm.trans (Lp.coeFn_neg _).symm)
  simp only [he,map_neg,Pi.neg_apply]

theorem besov_sub (hu : Path s u) (C : Cutoff) (hv : Path s v) :
    realFourier C ⊤ s (u-v) ≤ realFourier C ⊤ s u + realFourier C ⊤ s v := by
  rw [sub_eq_add_neg]
  simpa only [hv.besov_neg C] using hu.besov_add C hv.neg

theorem besov_smul (hu : Path s u) (C : Cutoff) (a : ℝ) :
    realFourier C ⊤ s (a • u) = ENNReal.ofReal |a| * realFourier C ⊤ s u := by
  rw [realFourier,realFourier,← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [← Real.norm_eq_abs,ofReal_norm,← eLpNorm_const_smul]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have he : slice volume (a • u) t = a • slice volume u t :=
    slice_of_ae (((slice_ae hu.continuous ht).const_smul a).symm.trans (Lp.coeFn_smul a _).symm)
  simp only [he,map_smul,Pi.smul_apply]

end Curvature.Optical.Bootstrap.Joint.Path
