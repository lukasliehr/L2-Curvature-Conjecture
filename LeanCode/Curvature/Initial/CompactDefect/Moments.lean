import Curvature.Initial.ScalarPackets.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sharp moment bounds on a three-dimensional frequency ball

Polar integration and Cauchy–Schwarz for `st:fd085-1:compact-defect`.
The orders zero and one give the denominators √3 and √5.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.CompactDefect
open Angular (Sphere Space σ sphere_mass)
open ScalarAssembly (BallSupport)
open Bounds (D)
open Differentiate (unit unit_apply unit_measurable)

variable {R : ℝ}

theorem ae_directions {p : Sphere → Prop} (hp : MeasurableSet {w | p w})
    (h : ∀ᵐ w ∂σ, p w) : ∀ᵐ ξ ∂volume, p (unit ξ) := by
  have hm := measurePreserving_polar_three
  rw [← hm.map_eq,ae_map_iff (p := fun ξ => p (unit ξ)) hm.measurable.aemeasurable (hp.preimage unit_measurable)]
  have he (r : Ioi (0:ℝ)) (w : Sphere) : unit (r.val • w.val) = w := by
    have hn : ‖r.val • w.val‖ = r.val := by
      rw [norm_smul,Real.norm_of_nonneg r.property.le,norm_eq_of_mem_sphere,mul_one]
    have hz : r.val • w.val ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne r.property.ne')
    apply Subtype.ext
    rw [unit_apply hz,hn,inv_smul_smul₀ r.property.ne']
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hz
  rw [he]
  exact hz

def weight (R : ℝ) (j : ℕ) := (closedBall (0:Space) R).indicator (fun ξ => ‖ξ‖^j)

theorem weight_mem (R : ℝ) (j : ℕ) : MemLp (weight R j) 2 volume := by
  rw [weight,memLp_indicator_iff_restrict measurableSet_closedBall]
  have hc : Continuous (fun ξ : Space => ‖ξ‖^j) := continuous_norm.pow _
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    ((hc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))

theorem moment (hR : 0 < R) (j : ℕ) :
    (∫ ξ, weight R j ξ ^ 2) = 4*π * (R^(2 + j*2 + 1) / (↑(2 + j*2 + 1 : ℕ) : ℝ)) := by
  have hi := (memLp_two_iff_integrable_sq (weight_mem R j).1).mp (weight_mem R j)
  have he : (fun r : ℝ => r ^ 2 • ∫ w : Sphere, weight R j (r • w.val) ^ 2 ∂σ)
      =ᵐ[volume.restrict (Ioi 0)] (Ioc 0 R).indicator (fun r => 4*π * r^(2+j*2)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    have hp : 0 < r := hr
    have hn (w : Sphere) : ‖r • w.val‖ = r := by
      rw [norm_smul,Real.norm_of_nonneg hp.le,norm_eq_of_mem_sphere,mul_one]
    by_cases h : r ≤ R
    · have hh (w : Sphere) : weight R j (r • w.val) = r^j := by
        rw [weight,indicator_of_mem (mem_closedBall_zero_iff.mpr ((hn w).trans_le h)),hn]
      simp only [hh,indicator_of_mem (show r ∈ Ioc 0 R from ⟨hp,h⟩),
        integral_const,sphere_mass,smul_eq_mul,pow_add,pow_mul]
      ring
    have hh (w : Sphere) : weight R j (r • w.val) = 0 := by
      rw [weight,indicator_of_notMem]
      rw [mem_closedBall_zero_iff,hn]
      exact h
    simp [hh,indicator_of_notMem (show r ∉ Ioc 0 R from fun hz => h hz.2)]
  rw [integral_polar_three hi,integral_congr_ae he,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,integral_const_mul,
    ← intervalIntegral.integral_of_le hR.le,integral_pow]
  simp

theorem weight_integrable (R : ℝ) (j : ℕ) (f : D) :
    Integrable (fun ξ => weight R j ξ * ‖f.val ξ‖) volume :=
  (weight_mem R j).integrable_mul (Lp.memLp f.val).norm

theorem cauchy (hR : 0 < R) (j : ℕ) (f : D) :
    (∫ ξ, weight R j ξ * ‖f.val ξ‖) ≤
      √(4*π * (R^(2 + j*2 + 1) / (↑(2 + j*2 + 1 : ℕ) : ℝ))) * ‖f.val‖ := by
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume)
    (f := weight R j) (g := fun ξ => ‖f.val ξ‖) Real.HolderConjugate.two_two
    (.of_forall fun ξ => indicator_nonneg (fun _ _ => by positivity) ξ)
    (.of_forall fun _ => norm_nonneg _) (by simpa using weight_mem R j)
    (by simpa using (Lp.memLp f.val).norm)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,moment hR,
    ← Sobolev.l2_norm_sq f.val,Real.sqrt_sq (norm_nonneg _)] using hh

end Curvature.Initial.CompactDefect
