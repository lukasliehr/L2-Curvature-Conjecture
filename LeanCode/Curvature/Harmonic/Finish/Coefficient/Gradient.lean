import Curvature.Harmonic.Finish.Coefficient.Norms
import Curvature.Harmonic.FixedChart.Ordered
import Curvature.Harmonic.MetricChange.Substitution.Envelope

/-!
# L⁶ and L⁴ estimates for the metric gradient

For `st:fd019-3:coefficient`, apply the ball endpoint estimate with
the intermediate radius 31/8. All terms on that ball are bounded by
the original ordered H² size. The L⁴ norm occurs squared.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish
open Extension.Ball.Density
open RicciCoordinates (Mat)

open Sobolev.Ball (region)
open MetricChange (ballPower ballPower_nonneg measure_power)

theorem D₁_sub_one (g : X → Mat 3) : D₁ (g - 1) = D₁ g := by
  funext x
  change first (fderiv ℝ (fun y => g y - 1) x) = _
  rw [fderiv_sub_const]
  rfl

theorem D₂_sub_one (g : X → Mat 3) : D₂ (g - 1) = D₂ g := by
  have he : fderiv ℝ (g - 1) = fderiv ℝ g := funext fun _ => fderiv_sub_const _
  funext x
  change second (fderiv ℝ (fderiv ℝ (g - 1)) x) = _
  rw [he]
  rfl

namespace Coefficient

def sixFactor := 3 * endpointConstant (31/8)
def fourFactor := sixFactor * ballPower (15/4) (1/12)

theorem sixFactor_pos : 0 < sixFactor :=
  mul_pos (by norm_num) (endpointConstant_pos (by norm_num))

theorem fourFactor_nonneg : 0 ≤ fourFactor :=
  mul_nonneg sixFactor_pos.le (ballPower_nonneg _ _)

variable {g : X → Mat 3}

theorem first_bounds {r : ℝ} (hr : r ≤ 4) (g : X → Mat 3) :
    let μ := volume.restrict (ball (0 : X) r)
    eLpNorm (g - 1) 2 μ ≤ beta g ∧ eLpNorm (D₁ g) 2 μ ≤ beta g ∧
    eLpNorm (D₂ g) 2 μ ≤ beta g := by
  have hμ := Measure.restrict_mono_set (volume : Measure X) (ball_subset_ball (x := 0) hr)
  have he : h2 (ball 0 4) (g - 1) ≤ beta g := le_add_right le_rfl
  have h₁ := (first_le_h2 _ _).trans he
  have h₂ := (second_le_h2 _ _).trans he
  rw [D₁_sub_one] at h₁
  rw [D₂_sub_one] at h₂
  exact ⟨(eLpNorm_mono_measure _ hμ).trans ((value_le_h2 _ _).trans he),
    (eLpNorm_mono_measure _ hμ).trans h₁,(eLpNorm_mono_measure _ hμ).trans h₂⟩

theorem gradient_six (hs : ContDiffOn ℝ ∞ g (ball 0 4)) :
    MemLp (D₁ g) 6 (volume.restrict (ball 0 (15/4))) ∧
    eLpNorm (D₁ g) 6 (volume.restrict (ball 0 (15/4))) ≤ ENNReal.ofReal sixFactor * beta g := by
  letI := InteriorHessian.frobeniusInner 3
  have hd := FixedChart.ordered_of_smooth (u := g - 1)
    (hs.sub contDiffOn_const) (by norm_num : (31/8:ℝ) < 4)
  obtain ⟨v,-,-,-,hm,hb⟩ := endpoint (by norm_num : (0:ℝ) < 15/4) (by norm_num) hd
  rw [D₁_sub_one] at hm
  rw [D₁_sub_one,D₂_sub_one] at hb
  obtain ⟨h₀,h₁,h₂⟩ := first_bounds (by norm_num : (31/8:ℝ) ≤ 4) g
  have ht : orderedSize (region 0 (31/8)) 2 2 (g - 1) (D₁ g) (D₂ g) ≤
      beta g + beta g + beta g := by
    simp only [orderedSize, if_pos (by decide : 1 ≤ 2), if_pos le_rfl]
    exact add_le_add (add_le_add h₀ h₁) h₂
  refine ⟨hm,((le_add_right (le_add_left le_rfl)).trans hb).trans
    ((mul_le_mul_right ht _).trans_eq ?_)⟩
  rw [sixFactor, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_ofNat]
  ring

private theorem four_of_six {E : Type*} [NormedAddCommGroup E] {v : X → E}
    (hm : MemLp v 6 (volume.restrict (ball 0 (15/4)))) :
    eLpNorm v 4 (volume.restrict (ball 0 (15/4))) ≤
      eLpNorm v 6 (volume.restrict (ball 0 (15/4))) * ENNReal.ofReal (ballPower (15/4) (1/12)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (4:ℝ≥0∞) ≤ 6) hm.1
  rw [show 1 / (4:ℝ≥0∞).toReal - 1 / (6:ℝ≥0∞).toReal = 1/12 by norm_num] at h
  exact h.trans (mul_le_mul_right (measure_power (Subset.refl _) (by norm_num)) _)

theorem gradient_square_four (hs : ContDiffOn ℝ ∞ g (ball 0 4))
    (hb : beta g ≤ ENNReal.ofReal (1 / 4)) :
    eLpNorm (fun x => ‖D₁ g x‖ ^ 2) 2 (volume.restrict (ball 0 (15/4))) ≤
      ENNReal.ofReal (fourFactor ^ 2) * beta g := by
  obtain ⟨hm,h₆⟩ := gradient_six hs
  have h₄ : eLpNorm (D₁ g) 4 (volume.restrict (ball 0 (15/4))) ≤
      ENNReal.ofReal fourFactor * beta g := by
    refine (four_of_six hm).trans ((mul_le_mul_left h₆ _).trans_eq ?_)
    rw [fourFactor, ENNReal.ofReal_mul sixFactor_pos.le, mul_right_comm]
  have hβ : beta g ≤ 1 := hb.trans (by norm_num)
  rw [MetricChange.square_four, ENNReal.ofReal_pow fourFactor_nonneg]
  refine (pow_le_pow_left₀ zero_le h₄ 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_right (by rw [sq]; exact mul_le_of_le_one_left zero_le hβ) _

end Coefficient
end Curvature.Harmonic.Finish
