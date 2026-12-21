import Curvature.Parabolic.EnergySpace.Basic

/-!
# Uniqueness of both L² fields from the continuous path

Lift equality follows from the injection at the upper two orders.
The velocity follows by differentiating the primitive almost
everywhere in the open interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Parabolic.Energy

variable {T : ℝ} {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (hT : 0 < T) (i : Y →L[𝕜] X) (j : Z →L[𝕜] Y)

omit [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
theorem l1_bound (v : Square T X) (hT : 0 < T) :
    eLpNorm v 1 (μ T) ≤ ENNReal.ofReal (√T) * ‖v‖ₑ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (Lp.memLp v).1
  have hm : μ T univ = ENNReal.ofReal T := by
    rw [μ,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
  rwa [← Lp.enorm_def,hm,ENNReal.toReal_one,ENNReal.toReal_ofNat,
    show (1/1-1/2:ℝ) = 1/2 by norm_num,ENNReal.ofReal_rpow_of_pos hT,
    ← Real.sqrt_eq_rpow,mul_comm] at h

variable {hT i j} {u w : space hT i j}

theorem lift_eq (hj : Function.Injective j) (he : path u = path w) : lift u = lift w := by
  apply Lp.ext
  filter_upwards [compatibility u,compatibility w,ae_restrict_mem measurableSet_Ioo]
    with r hu hw hr
  apply hj
  rw [hu (Ioo_subset_Icc_self hr),hw (Ioo_subset_Icc_self hr),he]

theorem velocity_eq [CompleteSpace X] (he : path u = path w) : velocity u = velocity w := by
  have h (z : space hT i j) : IntervalIntegrable (velocity z) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (integrable _)
  have heq : EqOn (fun t => ∫ r in (0:ℝ)..t, velocity u r)
      (fun t => ∫ r in (0:ℝ)..t, velocity w r) (Ioo 0 T) := by
    intro t ht
    let a : Times T := ⟨t,Ioo_subset_Icc_self ht⟩
    have hu := identity u a
    rw [initial,he] at hu
    exact add_left_cancel (hu.symm.trans (identity w a))
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae (primitive_ae (h u)),
    ae_restrict_of_ae (primitive_ae (h w)),ae_restrict_mem measurableSet_Ioo] with t hu hw ht
  have hm : t ∈ uIcc (0:ℝ) T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht
  exact ((hu hm 0 left_mem_uIcc).congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).symm).unique (hw hm 0 left_mem_uIcc)

theorem path_injective [CompleteSpace X] (hj : Function.Injective j) :
    Function.Injective (path (hT := hT) (i := i) (j := j)) := by
  intro u w he
  exact Subtype.ext (WithLp.ofLp_injective 1
    (Prod.ext he (WithLp.ofLp_injective 1 (Prod.ext (lift_eq hj he) (velocity_eq he)))))

end Curvature.Parabolic.Energy
