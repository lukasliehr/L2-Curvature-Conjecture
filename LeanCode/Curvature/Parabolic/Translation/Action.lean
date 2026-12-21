import Curvature.Parabolic.Fourier.Operators
import Curvature.Parabolic.Fourier.Partial
import Curvature.Parabolic.Translation.Regular

/-!
# Isometric translations on the real Sobolev scale

Apply the unit-modulus multiplier directly to the weighted Fourier
class. Pointwise statements use the continuous inverse integral.
Continuity in the displacement follows by domination in frequency.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Parabolic.Translation
open Sobolev (Domain L2Class Hs MultiIndex axis weight kernel)

variable {s t : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lower_comm (hst : s ≤ t) (h : Domain d) (f : Hs.realSpace t d E) :
    realLower hst d E (realTranslate t h E f) = realTranslate s h E (realLower hst d E f) := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine ((realLower_frequency hst _).trans (realTranslate_frequency _ _ _)).trans
    (EventuallyEq.trans ?_ (realTranslate_frequency _ _ _).symm)
  filter_upwards [realLower_frequency hst f] with ξ hξ
  rw [hξ]

theorem partial_comm (α : MultiIndex d) (hst : s + ((∑ i, α i : ℕ) : ℝ) ≤ t)
    (h : Domain d) (f : Hs.realSpace t d E) :
    realPartialOf s t α E hst (realTranslate t h E f) =
      realTranslate s h E (realPartialOf s t α E hst f) := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine (realPartialOf_frequency α hst _).trans
    (EventuallyEq.trans ?_ (realTranslate_frequency _ _ _).symm)
  filter_upwards [realPartialOf_frequency α hst f,realTranslate_frequency t h f] with ξ he hh
  rw [Hs.derivativeFrequency,hh,he,Hs.derivativeFrequency,smul_comm]

theorem inverse (s : ℝ) (h : Domain d) (f : Hs.realSpace s d E) :
    realTranslate s (-h) E (realTranslate s h E f) = f := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine (realTranslate_frequency _ _ _).trans ?_
  filter_upwards [realTranslate_frequency s h f] with ξ hξ
  rw [hξ,smul_smul,offset,offset,kernel,kernel,← Complex.exp_add]
  simp [inner_neg_left]

def equiv (s : ℝ) (h : Domain d) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Hs.realSpace s d E ≃ₗᵢ[ℝ] Hs.realSpace s d E where
  toLinearMap := (realTranslate s h E).toLinearMap
  invFun := realTranslate s (-h) E
  left_inv := inverse s h
  right_inv y := by simpa only [neg_neg] using! inverse s (-h) y
  norm_map' := realTranslate_norm s h

theorem value [FiniteDimensional ℝ E] (hs : (d:ℝ)/2 < s) (h : Domain d)
    (f : Hs.realSpace s d E) (x : Domain d) :
    Hs.realRepresentative (realTranslate s h E f) x = Hs.realRepresentative f (x+h) := by
  apply Sobolev.Complexified.embed.injective
  rw [Hs.realRepresentative_integral hs,Hs.realRepresentative_integral hs]
  refine integral_congr_ae ?_
  filter_upwards [realTranslate_frequency s h f] with ξ hξ
  rw [hξ,smul_smul,offset,kernel,kernel,kernel,inner_add_right,
    real_inner_comm h ξ,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem stored (s : ℝ) (h : Domain d) (f : Hs.realSpace s d E) :
    ⇑(realTranslate s h E f).val.stored =ᵐ[volume] fun ξ => offset h ξ • f.val.stored ξ := by
  filter_upwards [realTranslate_frequency s h f] with ξ hξ
  rw [← Hs.recover,← Hs.recover f.val,hξ,smul_comm]

theorem continuous (s : ℝ) (f : Hs.realSpace s d E) :
    Continuous (fun h => realTranslate s h E f) := by
  refine continuous_iff_continuousAt.mpr fun h => ?_
  let F (a ξ : Domain d) := ‖offset a ξ - offset h ξ‖^2 * ‖f.val.stored ξ‖^2
  have he (a : Domain d) : ‖realTranslate s a E f - realTranslate s h E f‖^2 = ∫ ξ, F a ξ := by
    let u := (realTranslate s a E f).val.stored
    let v := (realTranslate s h E f).val.stored
    change ‖u-v‖^2 = _
    rw [@norm_sq_eq_re_inner ℂ,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u v,stored s a f,stored s h f] with ξ hu ha hh
    change u ξ = _ at ha
    change v ξ = _ at hh
    rw [← norm_sq_eq_re_inner,hu,Pi.sub_apply,ha,hh,← sub_smul,norm_smul,mul_pow]
  have hm := (memLp_two_iff_integrable_sq_norm (Lp.memLp f.val.stored).1).mp (Lp.memLp f.val.stored)
  have hc : Tendsto (fun a => ∫ ξ, F a ξ) (𝓝 h) (𝓝 (∫ _ : Domain d, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => 4 * ‖f.val.stored ξ‖^2) (.of_forall fun a => ?_)
      (.of_forall fun a => .of_forall fun ξ => ?_) (hm.const_mul 4) (.of_forall fun ξ => ?_)
    · exact (show Continuous (fun ξ => ‖offset a ξ - offset h ξ‖^2) from by
        unfold offset kernel; fun_prop).aestronglyMeasurable.mul hm.1
    · have h₀ : ‖offset a ξ - offset h ξ‖ ≤ 2 := by
        simpa [offset,one_add_one_eq_two] using norm_sub_le (offset a ξ) (offset h ξ)
      unfold F
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans_eq
        (by norm_num)) (sq_nonneg _)
    · have hc : Continuous (fun a => F a ξ) := by unfold F offset kernel; fun_prop
      simpa only [F,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
        using hc.continuousAt (x := h) |>.tendsto
  rw [integral_zero] at hc
  simp_rw [← he] at hc
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hc.sqrt

theorem joint (s : ℝ) :
    Continuous (fun z : Domain d × Hs.realSpace s d E => realTranslate s z.1 E z.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ := (continuous s z.2).comp (continuous_fst (Y := Hs.realSpace s d E))
  filter_upwards [(continuous_snd.continuousAt (x := z)).eventually
    (Metric.ball_mem_nhds z.2 (half_pos hε)),
    (h₁.continuousAt (x := z)).eventually (Metric.ball_mem_nhds _ (half_pos hε))] with y hy hh
  refine (dist_triangle _ (realTranslate s y.1 E z.2) _).trans_lt ?_
  rw [dist_eq_norm,← map_sub,realTranslate_norm,← dist_eq_norm]
  exact (add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hh)).trans_eq (add_halves ε)

end Curvature.Parabolic.Translation
