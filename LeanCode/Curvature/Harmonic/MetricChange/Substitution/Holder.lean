import Curvature.Harmonic.MetricChange.Substitution.Jacobian

/-!
# Integrating the derivatives of the Jacobian

For `st:fd019-3:metric-change`, restrict the L⁴ bound by the volume
of the enclosing ball. Squaring the first derivative norm gives an
exact L² size, with no loss from comparing the ordered entries.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange

variable {L K m : ℝ} {U : Set X}

/-- Real power of the volume of the enclosing ball. -/
def ballPower (L q : ℝ) : ℝ := (volume (ball (0 : X) L) ^ q).toReal

theorem ballPower_nonneg (L q : ℝ) : 0 ≤ ballPower L q := ENNReal.toReal_nonneg

theorem measure_power {q : ℝ} (hU : U ⊆ ball 0 L) (hq : 0 ≤ q) :
    (volume.restrict U) univ ^ q ≤ ENNReal.ofReal (ballPower L q) := by
  rw [Measure.restrict_apply_univ, ballPower,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hq measure_ball_lt_top.ne)]
  exact ENNReal.rpow_le_rpow (measure_mono hU) hq

def derivativeFactor (L K : ℝ) := K * ballPower L (1/4) + K^2 + K

theorem derivativeFactor_nonneg (L : ℝ) (hK : 0 ≤ K) : 0 ≤ derivativeFactor L K := by
  have := ballPower_nonneg L (1/4)
  unfold derivativeFactor
  positivity

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {v : X → E} {t : X → F}

theorem four_two (hK : 0 ≤ K) (hU : U ⊆ ball 0 L)
    (hv : AEStronglyMeasurable v (volume.restrict U))
    (h₄ : eLpNorm v 4 (volume.restrict U) ≤ ENNReal.ofReal K) :
    eLpNorm v 2 (volume.restrict U) ≤ ENNReal.ofReal (K * ballPower L (1/4)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2:ℝ≥0∞) ≤ 4) hv
  rw [show 1 / (2:ℝ≥0∞).toReal - 1 / (4:ℝ≥0∞).toReal = 1/4 by norm_num] at h
  rw [ENNReal.ofReal_mul hK]
  exact h.trans (mul_le_mul' h₄ (measure_power hU (by norm_num)))

theorem square_four (v : X → E) (U : Set X) :
    eLpNorm (fun x => ‖v x‖ ^ 2) 2 (volume.restrict U) =
      eLpNorm v 4 (volume.restrict U) ^ 2 := by
  simpa only [Real.rpow_two, ENNReal.rpow_two, ENNReal.ofReal_ofNat,
    show (2:ℝ≥0∞) * 2 = 4 by norm_num] using
      eLpNorm_norm_rpow (μ := volume.restrict U) (p := 2) v (by norm_num : (0:ℝ) < 2)

theorem coefficient_terms (hK : 0 ≤ K) (hU : U ⊆ ball 0 L)
    (hv : AEStronglyMeasurable v (volume.restrict U))
    (ht : AEStronglyMeasurable t (volume.restrict U))
    (h₄ : eLpNorm v 4 (volume.restrict U) ≤ ENNReal.ofReal K)
    (h₂ : eLpNorm t 2 (volume.restrict U) ≤ ENNReal.ofReal K) :
    eLpNorm (fun x => ‖v x‖ + ‖v x‖^2 + ‖t x‖) 2 (volume.restrict U) ≤
      ENNReal.ofReal (derivativeFactor L K) := by
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hs : AEStronglyMeasurable (fun x => ‖v x‖^2) (volume.restrict U) := hv.norm.pow 2
  refine (eLpNorm_add_le (hv.norm.add hs) ht.norm hp).trans
    ((add_le_add (eLpNorm_add_le hv.norm hs hp) le_rfl).trans ?_)
  have ha := mul_nonneg hK (ballPower_nonneg L (1/4))
  rw [derivativeFactor, ENNReal.ofReal_add (add_nonneg ha (sq_nonneg _)) hK,
    ENNReal.ofReal_add ha (sq_nonneg _), ENNReal.ofReal_pow hK, eLpNorm_norm, eLpNorm_norm,
    square_four]
  exact add_le_add (add_le_add (four_two hK hU hv h₄) (pow_le_pow_left₀ zero_le h₄ _)) h₂

theorem constant_two {D : Set X} (hD : D ⊆ ball 0 L)
    (hv : ∀ x ∈ D, ‖v x‖ ≤ m) (hm : MeasurableSet D) :
    eLpNorm v 2 (volume.restrict D) ≤ ENNReal.ofReal (ballPower L (1/2)) * ENNReal.ofReal m := by
  have h := eLpNorm_le_of_ae_bound (p := 2) ((ae_restrict_mem (μ := volume) hm).mono hv)
  rw [ENNReal.toReal_ofNat, ← one_div] at h
  exact h.trans (mul_le_mul_left (measure_power hD (by norm_num)) _)

end Curvature.Harmonic.MetricChange
