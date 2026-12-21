import Curvature.Weighted.Basic
import Curvature.Measure.BallVolume
import Curvature.Fourier.Background.MeasureRules
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Averaging the fourth powers of local estimates

For Lemma 16.30, integrate over all centres. The multiplicity of
each point in this integral is exactly the volume of a ball. No
finiteness of the global norm being estimated is assumed.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

namespace Curvature.Weighted.Elliptic.GraphRecovery

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {u : X → E} {v : X → F} {w : X → G} {r : ℝ} {a b : ℝ≥0∞}

def fourth (u : X → E) (r : ℝ) (y : X) :=
  eLpNorm u 4 (volume.restrict (Metric.ball y r)) ^ 4

theorem fourth_power (u : X → E) (μ : Measure X) :
    eLpNorm u 4 μ ^ 4 = ∫⁻ x, ‖u x‖ₑ ^ 4 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := μ) (p := 4) (by norm_num)

theorem fourth_average (hu : AEStronglyMeasurable u volume) (r : ℝ) :
    AEMeasurable (fourth u r) volume ∧
    (∫⁻ y, fourth u r y) = volume (Metric.ball (0:X) r) * eLpNorm u 4 volume ^ 4 := by
  let T := {p : X × X | dist p.2 p.1 < r}
  let H := T.indicator (fun p : X × X => ‖u p.2‖ₑ ^ 4)
  have ht : MeasurableSet T :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hm : AEMeasurable H (volume.prod volume) :=
    ((hu.enorm.pow_const (4:ℕ)).comp_snd).indicator ht
  have he : fourth u r = (fun y => ∫⁻ x, H (y,x)) := by
    funext y
    rw [fourth,fourth_power,← lintegral_indicator measurableSet_ball]
    rfl
  rw [he]
  refine ⟨hm.lintegral_prod_right',?_⟩
  rw [lintegral_lintegral_swap (f := fun y x => H (y,x)) hm,fourth_power,
    ← lintegral_const_mul'' _ (hu.enorm.pow_const (4:ℕ))]
  apply lintegral_congr
  intro x
  have hh : (fun y => H (y,x)) = (Metric.ball x r).indicator (fun _ => ‖u x‖ₑ ^ 4) := by
    funext y
    simp only [H,T,indicator,mem_setOf_eq,Metric.mem_ball,dist_comm x y]
  rw [hh,lintegral_indicator measurableSet_ball,setLIntegral_const,
    (ball_volume_two_three (Or.inr rfl) x r).1,
    (ball_volume_two_three (Or.inr rfl) (0:X) r).1,mul_comm]

theorem volume_double (hr : 0 < r) :
    volume (Metric.ball (0:X) (2*r)) = 8 * volume (Metric.ball (0:X) r) := by
  rw [(ball_volume_two_three (Or.inr rfl) (0:X) _).1,
    (ball_volume_two_three (Or.inr rfl) (0:X) _).1,max_eq_left hr.le,
    max_eq_left (by positivity),show unitBallVolume 3 * (2*r)^3 = 8*(unitBallVolume 3*r^3)
      by ring,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]

theorem fourth_add (x y : ℝ≥0∞) : (x+y)^4 ≤ 8*(x^4+y^4) ∧ x^4+y^4 ≤ (x+y)^4 := by
  have h₁ := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (by norm_num : (1:ℝ) ≤ 4)
  have h₂ := ENNReal.add_rpow_le_rpow_add x y (by norm_num : (1:ℝ) ≤ 4)
  rw [show (4:ℝ)-1=3 by norm_num] at h₁
  norm_num [ENNReal.rpow_ofNat] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem average {K : Set X} (hr : 0 < r) (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume) (hw : AEStronglyMeasurable w volume)
    (_hk : IsClosed K) (hz : u =ᵐ[volume.restrict Kᶜ] 0)
    (h : ∀ y : X, (Metric.ball y r ∩ K).Nonempty →
      eLpNorm u 4 (volume.restrict (Metric.ball y r)) ≤
        a * eLpNorm v 4 (volume.restrict (Metric.ball y (2*r))) +
        b * eLpNorm w 4 (volume.restrict (Metric.ball y (2*r)))) :
    eLpNorm u 4 volume ≤ 8 * (a * eLpNorm v 4 volume + b * eLpNorm w 4 volume) := by
  have hh (y : X) : fourth u r y ≤
      8 * (a^4 * fourth v (2*r) y + b^4 * fourth w (2*r) y) := by
    by_cases hm : (Metric.ball y r ∩ K).Nonempty
    · refine (pow_le_pow_left₀ zero_le (h y hm) 4).trans ((fourth_add _ _).1.trans_eq ?_)
      rw [mul_pow,mul_pow]
      rfl
    · have he : Metric.ball y r ⊆ Kᶜ := fun x hx hx' => hm ⟨x,hx,hx'⟩
      have ha := hz.filter_mono (ae_mono (Measure.restrict_mono_set _ he))
      simp [fourth,eLpNorm_congr_ae ha]
  obtain ⟨hv',ev⟩ := fourth_average hv (2*r)
  obtain ⟨hw',ew⟩ := fourth_average hw (2*r)
  have hi := lintegral_mono (μ := volume) hh
  rw [(fourth_average hu r).2,lintegral_const_mul' 8 _ (by norm_num),lintegral_add_left' (hv'.const_mul _),
    lintegral_const_mul'' _ hv',lintegral_const_mul'' _ hw',ev,ew,volume_double hr] at hi
  apply (ENNReal.pow_le_pow_left_iff (by decide : (4:ℕ) ≠ 0)).mp
  apply (ENNReal.mul_le_mul_iff_right (measure_ball_pos volume (0:X) hr).ne'
    measure_ball_lt_top.ne).mp
  refine hi.trans ?_
  calc
    _ = volume (Metric.ball (0:X) r) * (64 * ((a * eLpNorm v 4 volume)^4 +
      (b * eLpNorm w 4 volume)^4)) := by ring
    _ ≤ _ := by
      rw [mul_pow 8]
      exact mul_le_mul_right (mul_le_mul' (by norm_num) (fourth_add _ _).2) _

end Curvature.Weighted.Elliptic.GraphRecovery
