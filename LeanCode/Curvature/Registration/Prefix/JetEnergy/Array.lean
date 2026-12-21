import Curvature.Registration.Family
import Curvature.Registration.Family.Scalar.Comparison
import Curvature.Registration.Prefix.Jets.Norms
import Curvature.Registration.Prefix.Budgets.NormalVolume

/-!
# Scalar curvature arrays at the two ends of the window

For `jet:energy`, pull each component through the same representative
of the normal development, and differentiate the packed array on the
full cylinder before making any restriction to its closed slices.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Bel (ChartPoint ChartSmooth)
open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) (q : ℕ)

def jetArray (p : ChartPoint) : EuclideanSpace ℝ (Fin (4+q) → Slot) :=
  WithLp.toLp 2 fun J => I.cap.R.w q J (I.cap.R.Y p)

theorem array_length (p : ChartPoint) :
    ‖I.jetArray q p‖ = Regional.length I.cap.R (I.cap.R.W q) (I.cap.R.Y p) := by
  rw [← I.cap.R.w_length,← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  rfl

theorem array_smooth :
    ChartSmooth (I.G.capParameters I.size).K (I.jetArray q) := by
  intro p hp
  have hm := (I.G.capParameters I.size).subset hp
  choose f U ho hu hf he using fun J => I.cap.R.scalar_germ hm
    (I.cap.R.w_smooth q J (I.cap.R.Y p))
  refine ⟨fun y => WithLp.toLp 2 fun J => f J y, ⋂ J, U J,
    isOpen_iInter_of_finite ho,mem_iInter.mpr hu,(contDiffOn_piLp 2).mpr fun J =>
      (hf J).mono (iInter_subset _ J),fun y hy => ?_⟩
  exact PiLp.ext fun J => he J ⟨(I.G.capParameters I.size).subset hy.1,mem_iInter.mp hy.2 J⟩

theorem array_d (p : ChartPoint) (hp : p ∈ I.cut.Ω)
    (a : Slot) (J : Fin (4+q) → Slot) :
    I.coord.along a (I.jetArray q) p J =
      (I.field (I.cap.R.w q) (I.jet_smooth q)).d J p (I.frame.e p a) := by
  have hd := (I.array_smooth q).smoothOn.differentiableOn (by simp) p (I.comparison_inside hp.1)
  have he := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (I.jetArray q p) J).comp_hasFDerivWithinAt
    p hd.hasFDerivWithinAt
  have hh := he.mono (show I.cut.O ⊆ (I.G.capParameters I.size).K from fun _ h => I.comparison_inside h)
  exact (DFunLike.congr_fun (hh.fderivWithin (I.cut.unique p hp.1)) (I.frame.e p a)).symm

theorem array_spatial_le (p : ChartPoint) (hp : p ∈ I.cut.Ω) (i : Spatial) :
    ‖I.coord.d i (I.jetArray q) p‖ ≤
      √(I.frame.partialSq (I.field (I.cap.R.w q) (I.jet_smooth q)) p) := by
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun J _ => ?_)
  rw [SpatialCap.Cylinder.d,I.array_d q p hp]
  exact le_add_of_nonneg_of_le (sq_nonneg _)
    (Finset.single_le_sum (f := fun k : Spatial =>
      ((I.field (I.cap.R.w q) (I.jet_smooth q)).d J p (I.frame.e p k.succ)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem array_value_le (t : ℝ) (ht : t ∈ I.cut.J) :
    eLpNorm (fun x => I.jetArray q (t,x)) 2 (I.cut.sliceMeasure t) ≤
      I.valueSize (I.cap.R.w q) := by
  rw [valueSize,I.sup_eLpNorm,← eLpNorm_norm]
  refine le_iSup_of_le (⟨t,ht⟩ : I.cut.J) (eLpNorm_congr_ae ?_).le
  filter_upwards with x
  exact (I.array_length q (t,x)).trans (I.cap.R.w_length q _).symm

theorem array_spatial_norm (t : ℝ) (ht : t ∈ I.cut.J) (i : Spatial) :
    eLpNorm (fun x => I.coord.d i (I.jetArray q) (t,x)) 2 (I.cut.sliceMeasure t) ≤
      I.energySize (I.cap.R.w q) := by
  rw [energySize,I.energy_eq _ (I.jet_smooth q),ScalarRegion.Frame.E,ScalarRegion.CutData.supSize]
  refine le_iSup_of_le (⟨t,ht⟩ : I.cut.J) (eLpNorm_mono_ae ?_)
  filter_upwards [I.cut.ae_slice t] with x hx
  exact (I.array_spatial_le q (t,x) hx i).trans (Real.le_norm_self _)

variable (C : I.Configuration)

theorem comparison_slice (t : ℝ) :
    (I.coord.μ t).restrict (C.setting.region.cut t) = I.cut.sliceMeasure t := by
  rw [I.slice_eq]
  unfold SpatialCap.Region.cut
  rw [← I.comparison_Ω C]

theorem cutH1_le (t : ℝ) (ht : t ∈ I.cut.J) :
    C.setting.region.cutH1 t (I.jetArray q) ≤
      I.valueSize (I.cap.R.w q) + 3 * I.energySize (I.cap.R.w q) := by
  change eLpNorm (fun x => I.jetArray q (t,x)) 2
      ((I.coord.μ t).restrict (C.setting.region.cut t)) +
    (∑ i : Spatial, eLpNorm (fun x => I.coord.d i (I.jetArray q) (t,x)) 2
      ((I.coord.μ t).restrict (C.setting.region.cut t))) ≤ _
  rw [I.comparison_slice C]
  refine add_le_add (I.array_value_le q t ht) ?_
  simpa [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => I.array_spatial_norm q t ht i)

end Curvature.Registration.Family.Base
