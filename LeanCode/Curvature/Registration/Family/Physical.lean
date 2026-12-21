import Curvature.Registration.Family.Physical.Clock
import Curvature.Registration.Family.Physical.Vacuum

/-!
# Physical estimates for the registered family

Definition 125.5 and Theorem 125.13 (`st:fm188-1:family`,
`st:a2-registered-family:windows`). The strip bounds use the full
rescaled time cut. The terminal estimate uses the original inclusion
rescaled at r/4, with all four observer slots and the completed volume.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.StripWindow
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {K v₀ η : ℝ} (W : StripWindow K v₀)

theorem second_scale (u : W.times) :
    W.slab.kL4 u = ENNReal.ofReal (W.r^(1/4:ℝ)) *
      eLpNorm (W.dev.secondLength (W.oldTime u)) 4 (W.dev.volume (W.oldTime u)) := by
  let i := (W.unscaled.index W.b.val W.scale).symm u
  have H := (W.dev.slab_sizes W.smooth (show W.a.val < W.b.val from W.lt)
    W.within_domain i).2.2.1
  exact (W.unscaled.kL4_scale W.b.val W.scale u).trans (congrArg (_ * ·) H)

theorem second_bound (s : W.J) (hs : s ∈ W.U) :
    eLpNorm (W.dev.secondLength s) 4 (W.dev.volume s) ≤ ENNReal.ofReal (√(11*K)) := by
  let a := eLpNorm (W.dev.secondLength s) 4 (W.dev.volume s)
  have ha : a^2 ≤ ENNReal.ofReal (11*K) := by
    have H := W.window.controlled.intrinsic s hs
    rw [W.dev.lowOrder_eq] at H
    exact (le_add_right (le_add_left le_rfl)).trans H
  have he : a = (a^2)^(1/2:ℝ) := by
    simpa using (ENNReal.pow_rpow_inv_natCast (show (2:ℕ) ≠ 0 by decide) a).symm
  refine he.trans_le ((ENNReal.rpow_le_rpow ha (by norm_num)).trans_eq ?_)
  rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg (by norm_num) W.window.curvature.nonnegative) (by norm_num)]

theorem shiftedBounds (hη : 0 < η) (hr : W.r ≤ Family.physicalRadius K
    W.window.curvature.positive η) : W.ShiftedBounds η := by
  obtain ⟨hl,ha⟩ := W.clock_bounds hη hr
  refine ⟨hl,?_,ha⟩
  intro u
  rw [W.second_scale]
  refine (mul_le_mul_right (W.second_bound _ (W.oldTime_mem u)) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg W.scale.le _)]
  exact ENNReal.ofReal_le_ofReal (Family.physical_bounds W.window.curvature.nonnegative
    W.window.curvature.positive hη W.scale hr).1

attribute [local instance] Temporal.Space.leaf_countable

/-- Curvature norm at the harmonic scale, before restriction. -/
theorem harmonic_curvature :
    W.harmonicCap.WSize b₀ 0 2 = ENNReal.ofReal (√W.harmonicScale) * W.dev.curvatureSize W.b := by
  let h := W.dev.space.spacelike W.b
  have H := (Scaling.curvature_norms h b₀ W.harmonicScale_pos 0 univ).1
  rw [Measure.restrict_univ,Measure.restrict_univ,IsLorentzian.observerL2_eq_eLpNorm,
    IsLorentzian.observerL2_eq_eLpNorm,Nat.cast_zero,zero_add,← Real.sqrt_eq_rpow] at H
  rw [DivCurl.MaximalVacuum.WSize,IsRiemannian.scalarLp_univ]
  exact (eLpNorm_completion_eq (μ := volumeMeasure W.harmonicCap.spatial)
    (W.harmonicCap.continuous_WLength 0).aestronglyMeasurable 2).trans H

theorem ambientSize_le (hη : 0 < η) (hr : W.r ≤ Family.physicalRadius K
    W.window.curvature.positive η) (χ : OpenPartialHomeomorph (W.Original W.b) X) (u : ℝ) :
    Terminal.ambientSize W.harmonicCap χ 0 u ≤ ENNReal.ofReal (η/2) := by
  have hb : Terminal.ambientSize W.harmonicCap χ 0 u ≤ W.harmonicCap.WSize b₀ 0 2 := by
    rw [DivCurl.MaximalVacuum.WSize,IsRiemannian.scalarLp_univ]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  refine hb.trans (W.harmonic_curvature.trans_le ?_)
  refine (mul_le_mul_right (W.window.curvature.bound _ W.right).1 _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Family.physical_bounds W.window.curvature.nonnegative
    W.window.curvature.positive hη W.scale hr).2.2

end Curvature.Registration.StripWindow
