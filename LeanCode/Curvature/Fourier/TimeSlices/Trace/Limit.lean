import Curvature.Sobolev.Interpolation
import Curvature.Fourier.TimeSlices.Trace.Form

/-!
# Monotone passage to the initial half derivative

Boundedness of the truncated quadratic forms gives the weighted
square-integrability directly on a single Fourier representative.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Distributions Real RealInnerProductSpace
noncomputable section

namespace Curvature.Fourier.TimeSlices.Trace
open Sobolev (L2Class Hs Domain weight weight_pos)
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance 50] InnerProductSpace.complexToReal

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false


theorem trunc_limit (v : L2Class d E) :
    eLpNorm (fun ξ => weight ξ ^ (1/2:ℝ) • (𝓕 v : L2Class d E) ξ) 2 volume ^ 2 =
      ⨆ m, ENNReal.ofReal (form m v v) := by
  let f := (𝓕 v : L2Class d E)
  let A (m : ℕ) (ξ : Domain d) := ENNReal.ofReal (trunc m ξ * ‖f ξ‖^2)
  have he (ξ : Domain d) :
      ‖weight ξ ^ (1/2:ℝ) • f ξ‖ₑ ^ 2 = ⨆ m, A m ξ := by
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,← Real.sqrt_eq_rpow,Real.sq_sqrt (weight_pos ξ).le]
    apply le_antisymm
    · obtain ⟨m,hm⟩ := exists_nat_ge (weight ξ)
      exact le_iSup_of_le m (by unfold A; rw [trunc,min_eq_right hm])
    · exact iSup_le fun m => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_right _ _) (sq_nonneg _))
  have hm (m : ℕ) : Measurable (A m) :=
    (((show Continuous (trunc (d := d) m) from continuous_const.min Sobolev.continuous_weight).measurable.mul
      ((Lp.stronglyMeasurable f).norm.measurable.pow_const 2))).ennreal_ofReal
  have ha : Monotone A := fun m n hmn ξ =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min (Nat.cast_le.mpr hmn) le_rfl) (sq_nonneg _))
  rw [Fourier.ProductL2.slice_square]
  refine Eq.trans (lintegral_congr he) ?_
  rw [lintegral_iSup hm ha]
  refine iSup_congr fun m => ?_
  rw [diagonal,ofReal_integral_eq_lintegral_ofReal (diagonal_integrable m v)
    (.of_forall fun _ => mul_nonneg (trunc_nonneg ..) (sq_nonneg _))]

theorem member {C : ℝ} (v : L2Class d E) (hc : 0 ≤ C) (h : ∀ m, form m v v ≤ C) :
    ∃ z : Hs (1/2) d E, Hs.physical (by norm_num) z = v ∧ ‖z‖^2 ≤ C := by
  let f := fun ξ => weight ξ ^ (1/2:ℝ) • (𝓕 v : L2Class d E) ξ
  have hb : eLpNorm f 2 volume ^ 2 ≤ ENNReal.ofReal C :=
    (trunc_limit v).trans_le (iSup_le fun m => ENNReal.ofReal_le_ofReal (h m))
  have hn : eLpNorm f 2 volume < ⊤ := by
    by_contra! h'
    rw [top_unique h',ENNReal.top_pow (by decide : (2:ℕ) ≠ 0)] at hb
    exact ENNReal.ofReal_ne_top (top_unique hb)
  have hm : MemLp f 2 volume :=
    ⟨Sobolev.weighted_measurable _ (Lp.memLp (𝓕 v : L2Class d E)).1,hn⟩
  obtain ⟨z,hz⟩ := (Hs.mem_range_physical_iff (by norm_num : (0:ℝ) ≤ 1/2) v).mpr hm
  refine ⟨z,hz,?_⟩
  have he : f =ᵐ[volume] z.stored := by
    filter_upwards [Hs.fourier_physical (by norm_num : (0:ℝ) ≤ 1/2) z] with ξ hξ
    rw [hz] at hξ
    unfold f
    rw [hξ,z.recover]
  rw [eLpNorm_congr_ae he] at hb
  change ‖z.stored‖^2 ≤ C
  rw [Lp.norm_def,← ENNReal.toReal_pow]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hc)

end Curvature.Fourier.TimeSlices.Trace
