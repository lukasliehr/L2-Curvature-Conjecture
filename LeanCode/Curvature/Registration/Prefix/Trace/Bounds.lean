import Curvature.Registration.Prefix.Trace.Box
import Curvature.Registration.Prefix.Trace.Derivative
import Curvature.Registration.Prefix.Budgets.NormalVolume
import Curvature.Registration.Family.Scalar.Basic

/-!
# Slice and mixed estimates below the graph

For `jet:trace`, use the whole unit slab in the original coordinates.
Only the time derivative of the temporal coefficient requires a
mixed-norm estimate. Its higher spatial exponent permits restriction
to a fixed ball with a finite volume factor.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Model)
open SpatialCap (times)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)
namespace UnitSlab
attribute [local instance] Cartan.ReferenceSlab.leafCountable

variable {R : UnitSlab true} {ph : Fin 2 → UnitPhase R} {M η : ℝ}
    (h : R.SignedBounds ph M η)

include h in
theorem SignedBounds.fullA_four (s : R.J) : R.arraySize R.C.A s 4 ≤ ENNReal.ofReal (M * η) := by
  refine le_trans ?_ ((le_iSup R.sliceBudget s).trans h.slice)
  unfold sliceBudget
  iterate 12 apply le_add_right
  exact le_add_left (le_add_right le_rfl)

include h in
theorem SignedBounds.dt_spatial (s : R.J) :
    R.arraySize (R.dt R.C.spatialA) s 2 ≤ ENNReal.ofReal (M * η) := by
  refine le_trans ?_ ((le_iSup R.sliceBudget s).trans h.slice)
  unfold sliceBudget
  iterate 6 apply le_add_right
  exact le_add_left le_rfl

variable (R)

def timeSize (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (R.arrayLength (R.dt R.A₀)) (42/13) (R.cartan.slab.slice
    (EuclideanSpace.basisFun (Fin 3) ℝ) t)

theorem timeSize_eq (t : R.J) :
    R.timeSize t.val = R.arraySize (R.dt R.A₀) t (42/13) := by
  have he : MeasurableEmbedding (R.j t) := MeasurableEmbedding.subtype_coe
    (measurableSet_eq_fun R.slab.clock.mdifferentiable.continuous.measurable measurable_const)
  rw [timeSize,R.cartan.slab.slice_eq _ t,he.eLpNorm_map_measure]
  rfl

variable {R}
include h in
theorem SignedBounds.dt_temporal :
    eLpNorm R.timeSize 2 JetTrace.timeMeasure ≤ ENNReal.ofReal (M * η) := by
  simpa only [mixedPair,arrayMixed,Cartan.Mixed.Size.eval,arrayLength,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _),timeSize] using!
    (show R.arrayMixed (R.dt R.A₀) 2 (.lp (42/13)) ≤ ENNReal.ofReal (M * η)
      from le_add_self.trans h.mixedPair_le)

end UnitSlab

namespace JetTrace

def spatial (F : FamilyConstants) := F.Λ ^ (3/4:ℝ)
def temporal (F : FamilyConstants) :=
  F.Λ ^ (13/28:ℝ) * (volume (ball (0:X) F.RU)).toReal ^ (4/21:ℝ)
def budget (F : FamilyConstants) (M : ℝ) :=
  (F.Λ ^ (1/4:ℝ) + F.Λ ^ (3/8:ℝ) + (spatial F + temporal F)) * M

variable (F : FamilyConstants) {M : ℝ}

theorem spatial_pos : 0 < spatial F := Real.rpow_pos_of_pos F.Λ_pos _

theorem temporal_nonneg : 0 ≤ temporal F :=
  mul_nonneg (Real.rpow_nonneg F.Λ_pos.le _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)

theorem budget_pos (hm : 1 ≤ M) : 0 < budget F M := by
  have := F.Λ_pos
  have := spatial_pos F
  have := temporal_nonneg F
  have := zero_lt_one.trans_le hm
  unfold budget
  positivity

end JetTrace

namespace Family.Base
open JetTrace

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Family.Base W F A)

theorem graph_velocity_bound :
    eLpNorm (I.labelLength (I.cap.R.dt I.cap.R.A₀)) 2 (boxMeasure F.RU) ≤
      ENNReal.ofReal (temporal F * (M*η)) := by
  let R := I.cap.R
  let U := R.dt R.A₀
  have hu : ContinuousOn (I.labelLength U) SpatialCap.slab :=
    (R.continuous_time_length R.A₀ (fun _ => R.C.smooth_A 0)).comp_continuousOn R.Y_continuous
  have hh : AEStronglyMeasurable (I.labelLength U) (boxMeasure F.RU) := by
    rw [boxMeasure,timeMeasure,ballMeasure,Measure.prod_restrict]
    exact (hu.mono (prod_mono Subset.rfl (subset_univ _))).aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_ball)
  rw [ENNReal.ofReal_mul (temporal_nonneg F)]
  refine (mixed_two hh ENNReal.ofReal_ne_top (g := R.timeSize) ?_).trans
    (mul_le_mul_right I.cap.B.bounds.dt_temporal _)
  intro t ht
  let a : R.J := ⟨t,ht⟩
  have hc : Continuous (fun x => I.labelLength U (t,x)) :=
    hu.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := ballMeasure F.RU) (by rw [ENNReal.le_div_iff_mul_le] <;> norm_num : (2:ℝ≥0∞) ≤ 42/13) hc.aestronglyMeasurable
  have hk : eLpNorm (fun x => I.labelLength U (t,x)) (42/13) (ballMeasure F.RU) ≤
      ENNReal.ofReal (F.Λ ^ (13/28:ℝ)) * R.timeSize t := by
    rw [show R.timeSize t = _ from R.timeSize_eq a]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (I.euclidean_q a U)
  have hp := F.Λ_pos
  refine (he.trans (mul_le_mul_left hk _)).trans_eq ?_
  rw [temporal,ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_rpow_of_nonneg
    ENNReal.toReal_nonneg (by norm_num),ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ballMeasure,Measure.restrict_apply_univ]
  norm_num [ENNReal.toReal_div]
  ac_rfl

end Family.Base
end Curvature.Registration
