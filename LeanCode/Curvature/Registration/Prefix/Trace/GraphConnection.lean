import Curvature.Registration.Prefix.Trace.Fourth
import Curvature.Registration.Prefix.Trace.Bounds
import Curvature.Registration.Family.Energy.Input

/-!
# The fourth norm of the full connection on the earlier graph

For `jet:trace`, restrictions to the ball are made in the original
chart. The Euclidean fourth norm is transferred by the upper graph
density bound and uses no rank-dependent smallness.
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
namespace JetTrace

def graphFactor (F : FamilyConstants) (M : ℝ) :=
  F.Λ ^ (3/8:ℝ) * (2 * budget F M)

theorem graphFactor_pos (F : FamilyConstants) {M : ℝ} (hm : 1 ≤ M) :
    0 < graphFactor F M :=
  mul_pos (Real.rpow_pos_of_pos F.Λ_pos _) (mul_pos (by norm_num) (budget_pos F hm))

end JetTrace

namespace Family.Base

open JetTrace
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Family.Base W F A)

theorem graph_volume_le :
    I.cut.graphVolume ≤ ENNReal.ofReal (F.Λ ^ (3/2:ℝ)) • ballMeasure F.RU := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact ENNReal.ofReal_le_ofReal
    ((Family.region I.cap.B I.G I.size).density_bounds (x := x)
      (ball_subset_ball F.outer.le hx)).2

theorem graph_label_four :
    eLpNorm (fun x => I.cap.R.arrayLength I.cap.R.C.A (I.graphPoint x)) 4 (ballMeasure F.RU) ≤
      ENNReal.ofReal (2*(budget F M * η)) := by
  let R := I.cap.R
  let q := I.labelLength R.C.A
  let w := I.labelLength (R.dt R.C.A)
  let B := budget F M * η
  let U := times ×ˢ closedBall (0:X) F.RU
  have hM := zero_lt_one.trans_le A.comparison
  have hη := A.size.1
  have hΛ := F.Λ_pos
  have h₀ := spatial_pos F
  have h₁ := temporal_nonneg F
  have hB : 0 ≤ B := (mul_pos (budget_pos F A.comparison) hη).le
  have h6 : F.Λ ^ (1/4:ℝ) * (M*η) ≤ B := by
    unfold B budget
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  have h4 : F.Λ ^ (3/8:ℝ) * (M*η) ≤ B := by
    unfold B budget
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  have h2 : JetTrace.spatial F * (M*η) + temporal F * (M*η) ≤ B := by
    unfold B budget
    rw [mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hu : ContinuousOn R.Y U :=
    R.Y_continuous.mono (prod_mono Subset.rfl (subset_univ _))
  have hq : ContinuousOn q U :=
    (R.continuous_length R.C.A fun i j k =>
      (R.C.smooth_A i j k).mdifferentiable.continuous).comp_continuousOn hu
  have hw : ContinuousOn w U :=
    (R.continuous_time_length R.C.A R.C.smooth_A).comp_continuousOn hu
  have he : eLpNorm (fun x => q (0,x)) 4 (ballMeasure F.RU) ≤ ENNReal.ofReal B := by
    let a := UnitTime.zero true
    have hh := I.euclidean_norm a R.C.A 4
    norm_num [ENNReal.toReal_div] at hh
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hh.trans ((mul_le_mul_right (I.cap.B.bounds.fullA_four a) _).trans ?_))
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h4
  have hq6 : eLpNorm q 6 (boxMeasure F.RU) ≤ ENNReal.ofReal B := by
    have hh (t) (ht : t ∈ times) :
        eLpNorm (fun x => q (t,x)) 6 (ballMeasure F.RU) ≤ ENNReal.ofReal B := by
      let a : R.J := ⟨t,ht⟩
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((I.euclidean_six a R.C.A).trans
          ((mul_le_mul_right (I.cap.B.bounds.fullA_six a) _).trans ?_))
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h6
    exact_mod_cast uniform_slice (box_mem hq 6).1 (by decide : (6:ℕ) ≠ 0) (B := ENNReal.ofReal B)
      (by norm_num; exact hh)
  have hw2 : eLpNorm w 2 (boxMeasure F.RU) ≤ ENNReal.ofReal B := by
    let u := I.labelLength (R.dt R.C.spatialA)
    let v := I.labelLength (R.dt R.A₀)
    have huc : ContinuousOn u U :=
      (R.continuous_time_length R.C.spatialA (fun i => R.C.smooth_A i.succ)).comp_continuousOn hu
    have hvc : ContinuousOn v U :=
      (R.continuous_time_length R.A₀ (fun _ => R.C.smooth_A 0)).comp_continuousOn hu
    have hsp : eLpNorm u 2 (boxMeasure F.RU) ≤ ENNReal.ofReal (JetTrace.spatial F * (M*η)) := by
      rw [ENNReal.ofReal_mul h₀.le]
      have hh := uniform_slice (box_mem huc 2).1 (by decide : (2:ℕ) ≠ 0)
        (B := ENNReal.ofReal (JetTrace.spatial F) * ENNReal.ofReal (M * η))
      norm_num only [Nat.cast_ofNat] at hh
      refine hh ?_
      intro t ht
      let a : R.J := ⟨t,ht⟩
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((I.euclidean_two a _).trans (mul_le_mul_right (I.cap.B.bounds.dt_spatial a) _))
    have hle : eLpNorm w 2 (boxMeasure F.RU) ≤ eLpNorm (u+v) 2 (boxMeasure F.RU) := by
      apply eLpNorm_mono_real
      intro z
      rw [Real.norm_of_nonneg (show 0 ≤ w z from Real.sqrt_nonneg _)]
      exact R.derivative_split _
    refine hle.trans ((eLpNorm_add_le (box_mem huc 2).1 (box_mem hvc 2).1 (by norm_num)).trans
      ((add_le_add hsp I.graph_velocity_bound).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  have hh : ContinuousOn I.G.h (closedBall 0 F.RU) :=
    I.G.height_smooth.continuousOn.mono (closedBall_subset_ball (F.outer.trans F.margin))
  refine graph_fourth hB hq hw (fun _ => ⟨Real.sqrt_nonneg _,Real.sqrt_nonneg _⟩) he hq6 hw2
    (fun x _ _ ht => R.derivative_length ht x) hh ?_
  intro x hx
  have hx' : ‖x‖ < F.R₂ :=
    (mem_closedBall_zero_iff.mp hx).trans_lt (F.outer.trans F.margin)
  exact (I.G.domain_sub (I.G.graph_mem hx')).1

theorem graph_connection_four :
    eLpNorm (fun x => I.cap.R.arrayLength I.cap.R.C.A (I.graphPoint x)) 4 I.cut.graphVolume ≤
      ENNReal.ofReal (graphFactor F M * (F.C' * η)) := by
  have hΛ := F.Λ_pos
  have hη := A.size.1
  have hB := budget_pos F A.comparison
  have hm := eLpNorm_mono_measure
    (p := 4) (fun x => I.cap.R.arrayLength I.cap.R.C.A (I.graphPoint x)) I.graph_volume_le
  refine hm.trans ((eLpNorm_smul_measure_le _ _ _ _).trans
    ((mul_le_mul_right I.graph_label_four _).trans ?_))
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
    ← Real.rpow_mul hΛ.le,← ENNReal.ofReal_mul (by positivity)]
  norm_num [ENNReal.toReal_div]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : η ≤ F.C' * η := le_mul_of_one_le_left hη.le F.C'_ge
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (graphFactor_pos F A.comparison).le)
  unfold graphFactor
  ring

end Family.Base
end Curvature.Registration
