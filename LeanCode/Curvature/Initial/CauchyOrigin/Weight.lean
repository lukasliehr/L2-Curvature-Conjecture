import Curvature.Initial.CauchyRows.Core
import Curvature.Measure.Coarea.Polar

/-!
# The inverse radius at the frequency origin

For `st:fd091-1:energy`, the polar Jacobian exactly cancels
the square of the inverse radius. This gives the sharp L¹ bound
on a ball without requiring unweighted L² membership.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CauchyOrigin
open Angular (Sphere Space)
open CauchyRows (X X₂ scale rep annular annular₂)
open FIO.Spectral (Energy)
open Inversion (Inputs Seed Sign Amplitude)
open Parabolic.Graph (Field)
open Optical.NormalData (plus minus)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Coarea.Polar (weight radial polar_nonneg)

def inverse (R : ℝ) : Space → ℝ :=
  (closedBall (0:Space) R).indicator (fun ξ => ‖ξ‖⁻¹)

theorem inverse_measurable (R : ℝ) : Measurable (inverse R) :=
  measurable_norm.inv.indicator measurableSet_closedBall

theorem inverse_square (R : ℝ) :
    eLpNorm (inverse R) 2 volume ^ 2 = ENNReal.ofReal (4*π*R) := by
  let F := fun ξ => ‖inverse R ξ‖ₑ ^ 2
  have hm : Measurable F := (inverse_measurable R).enorm.pow_const 2
  have he (w : Sphere) : (∫⁻ r, weight F (r,w) ∂radial) = ENNReal.ofReal R := by
    have hh : (∫⁻ r, weight F (r,w) ∂radial) = ∫⁻ r, (Ioc 0 R).indicator (1 : ℝ → ℝ≥0∞) r ∂radial := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      have h : 0 < r := hr
      have hn : ‖r • w.val‖ = r := by
        rw [norm_smul,Real.norm_of_nonneg h.le,norm_eq_of_mem_sphere,mul_one]
      by_cases ht : r ≤ R
      · have hb : r • w.val ∈ closedBall (0:Space) R := mem_closedBall_zero_iff.mpr (hn.trans_le ht)
        rw [weight,indicator_of_mem (show r ∈ Ioc 0 R from ⟨h,ht⟩)]
        change ENNReal.ofReal (r^2) * ‖inverse R (r • w.val)‖ₑ^2 = 1
        rw [inverse,indicator_of_mem hb,hn,Real.enorm_of_nonneg (inv_nonneg.mpr h.le),
          ← ENNReal.ofReal_pow (inv_nonneg.mpr h.le),← ENNReal.ofReal_mul (sq_nonneg _),
          ← mul_pow,mul_inv_cancel₀ h.ne',one_pow,ENNReal.ofReal_one]
      have hb : r • w.val ∉ closedBall (0:Space) R := fun hh =>
        ht (hn.symm.trans_le (mem_closedBall_zero_iff.mp hh))
      rw [weight,indicator_of_notMem (show r ∉ Ioc 0 R from fun hh => ht hh.2)]
      simp only [F,inverse,indicator_of_notMem hb,enorm_zero,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,mul_zero]
    rw [hh,lintegral_indicator_one measurableSet_Ioc,radial,
      Measure.restrict_apply measurableSet_Ioc,inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      Real.volume_Ioc,sub_zero]
  have hs : eLpNorm (inverse R) 2 volume ^ 2 = ∫⁻ ξ, F ξ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := inverse R) (μ := volume) (p := 2) two_ne_zero
  rw [hs,(polar_nonneg hm).2.1]
  simp_rw [he]
  rw [lintegral_const,Angular.sphere_mass_ennreal,mul_comm,← ENNReal.ofReal_mul (by positivity)]

theorem inverse_norm {R : ℝ} (hR : 0 < R) :
    eLpNorm (inverse R) 2 volume = ENNReal.ofReal (√(4*π*R)) := by
  have he : eLpNorm (inverse R) 2 volume ^ 2 = ENNReal.ofReal (√(4*π*R)) ^ 2 := by
    rw [inverse_square,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  exact le_antisymm ((ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp he.le)
    ((ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp he.ge)

theorem inverse_mem {R : ℝ} (hR : 0 < R) : MemLp (inverse R) 2 volume :=
  ⟨(inverse_measurable R).aestronglyMeasurable,by rw [inverse_norm hR]; exact ENNReal.ofReal_lt_top⟩

end Curvature.Initial.CauchyOrigin
