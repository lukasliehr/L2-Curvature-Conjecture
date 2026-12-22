import Curvature.Initial.ScalarPackets.Basic
import Curvature.Initial.NarrowCap.Estimate
import Curvature.Analysis.GlobalInverse

/-!
# Jacobian bounds for the common chart

For `st:scalar-assembly:freeze`, the determinant estimate is
pointwise. The chart diffeomorphism and the bound on its derivative
are exactly the two inputs in (A3). The actual perturbation size
is retained, even if it is zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Φ)
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {R₀ ε B Λ : ℝ} {a : Phase g u R₀}
    {Q : Parameters} {P : Partitions} {L : ℕ} {ν : Sphere} {f : D}

def frozen (u : Seed) (ν : Sphere) (f : D) : Space → ℂ := inverse f ∘ Φ u ν

def chartJac (u : Seed) (ν : Sphere) (x : Space) := |(fderiv ℝ (Φ u ν) x).det|

namespace Comparison
variable (hc : Comparison Q ε R₀ u)
include hc

theorem kappa_le : (kappa u).toReal ≤ Q.Cκ * ε := by
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc.charts.2.1
  rwa [ENNReal.toReal_ofReal (mul_nonneg Q.kappa_nonneg hc.size.1.le)] at he

theorem derivative_le (ν : Sphere) (x : Space) :
    ‖fderiv ℝ (Φ u ν) x - ContinuousLinearMap.id ℝ Space‖ ≤ (kappa u).toReal := by
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono (hc.charts.2.1.trans_lt ENNReal.ofReal_lt_top).ne
    (le_iSup_of_le x (le_iSup_of_le ν le_rfl))

theorem determinant (ν : Sphere) (x : Space) :
    (1-(kappa u).toReal)^3 ≤ chartJac u ν x ∧
      chartJac u ν x ≤ (1+(kappa u).toReal)^3 := by
  have hk := hc.kappa_le.trans hc.charts.2.2
  refine euclidean_det_bounds (fderiv ℝ (Φ u ν) x) (by linarith)
    (by linarith [ENNReal.toReal_nonneg (a := kappa u)]) fun v => ?_
  have h := perturbation_norm (((fderiv ℝ (Φ u ν) x - ContinuousLinearMap.id ℝ Space).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hc.derivative_le ν x) (norm_nonneg _)))
  simpa only [sub_apply,ContinuousLinearMap.id_apply,add_sub_cancel] using h

theorem jac_lower (ν : Sphere) (x : Space) : 27/64 ≤ chartJac u ν x := by
  have hk := hc.kappa_le.trans hc.charts.2.2
  exact (show (27:ℝ)/64 = (3/4:ℝ)^3 by norm_num).trans_le
    ((pow_le_pow_left₀ (by norm_num) (by linarith : 3/4 ≤ 1 - (kappa u).toReal) 3).trans
      (hc.determinant ν x).1)

theorem jac_close (ν : Sphere) (x : Space) :
    |1 - chartJac u ν x| ≤ 4 * (kappa u).toReal := by
  have hk := hc.kappa_le.trans hc.charts.2.2
  have hp := ENNReal.toReal_nonneg (a := kappa u)
  have he : 3 + 3*(kappa u).toReal + (kappa u).toReal ^ 2 ≤ 4 := by nlinarith
  obtain ⟨hl,hu⟩ := hc.determinant ν x
  rw [abs_le]
  constructor
  · linarith only [hu,mul_le_mul_of_nonneg_right he hp]
  · linarith only [hl,mul_le_mul_of_nonneg_right he hp,sq_nonneg (kappa u).toReal]

theorem center (ν : Sphere) : NarrowCap.Center u ν (27/64) :=
  ⟨hc.charts.1 ν,hc.jac_lower ν⟩

theorem frozen_continuous (ν : Sphere) (f : D) : Continuous (frozen u ν f) :=
  (inverse_spec f).1.comp (hc.center ν).smooth.continuous

theorem frozen_bound (ν : Sphere) (f : D) :
    extended (frozen u ν f) ≤ ENNReal.ofReal (√(27/64:ℝ))⁻¹ * ‖f.val‖ₑ := by
  refine (NarrowCap.pullback_two (hc.center ν) (by norm_num) (inverse f)).trans_eq ?_
  rw [← eLpNorm_congr_ae (inverse_spec f).2,← Lp.enorm_def,← ofReal_norm,
    FIO.frequency.symm.norm_map,ofReal_norm]

theorem frozen_mem (ν : Sphere) (f : D) : MemLp (frozen u ν f) 2 volume :=
  ⟨(hc.frozen_continuous ν f).aestronglyMeasurable,(hc.frozen_bound ν f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr enorm_ne_top))⟩

theorem frozen_norm (ν : Sphere) (f : D) :
    lpNorm (frozen u ν f) 2 volume ≤ (√(27/64:ℝ))⁻¹ * ‖f.val‖ := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)
    (hc.frozen_bound ν f)
  rwa [extended,toReal_eLpNorm (hc.frozen_mem ν f).1,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),toReal_enorm] at h

theorem frozen_two (ν : Sphere) (f : D) :
    lpNorm (frozen u ν f) 2 volume ≤ 2 * ‖f.val‖ := by
  refine (hc.frozen_norm ν f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 27/64),Real.sqrt_nonneg (27/64:ℝ)]

end Comparison
end Curvature.Initial.ScalarAssembly
