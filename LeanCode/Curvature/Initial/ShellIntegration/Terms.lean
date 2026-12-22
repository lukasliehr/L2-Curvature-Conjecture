import Curvature.Initial.ShellIntegration.Frozen
import Curvature.Initial.ShellIntegration.Parts
import Curvature.Initial.ShellIntegration.Angular

/-!
# Estimates of the three high-shell terms

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). The
division by the radius supplies the factor Λ⁻¹ in the first
term and turns the frozen bound into the negative quarter
power of Λh². The transverse bound directly uses the radius
multiple of the divided input.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.Initial.ShellIntegration
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport Phase A1 Width Fine Partitions extended pair)
open Inversion (Seed Sign Amplitude p)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Differentiate (unit unit_apply normalization partialX)
open ScalarSigns (timesRadius timesRadius_ae)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


open Sobolev (classicalGradient axis)

private theorem pairing_le {F v : Space → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hF : Measurable F) (hb : extended F ≤ ENNReal.ofReal B) (hv : MemLp v 2 volume) :
    ‖pair F v‖ ≤ B * lpNorm v 2 volume := by
  have hm : MemLp F 2 volume :=
    ⟨hF.aestronglyMeasurable,hb.trans_lt ENNReal.ofReal_lt_top⟩
  have he : ‖hm.toLp F‖ ≤ B := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hB)
  rw [ScalarAssembly.pair_eq hm hv,mul_comm,← toReal_eLpNorm hv.1,← Lp.norm_toLp _ hv]
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

theorem power {Λ : ℝ} (hp : 0 < Λ) (h : Width) :
    (Λ*h.val^2)^(-(1/4:ℝ)) = Λ^(3/4:ℝ) * Λ⁻¹ * (√h.val * h.val⁻¹) := by
  have hh := h.property.1
  rw [Real.mul_rpow hp.le (sq_nonneg _),← Real.rpow_natCast_mul hh.le,
    show (↑(2:ℕ):ℝ) * -(1/4:ℝ) = 1/2 - 1 by norm_num,
    show -(1/4:ℝ) = 3/4 - 1 by norm_num,
    Real.rpow_sub_one hp.ne',Real.rpow_sub_one hh.ne',← Real.sqrt_eq_rpow,
    div_eq_mul_inv _ Λ,div_eq_mul_inv _ h.val]

namespace Data

variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {σ : Sign}
    {b : Amplitude} {A V Λ : ℝ} {h : Width} {C : ℝ} (H : Data a σ b A V Λ)

variable {f : D} (hf : Shell Λ f)
include H hf

omit hf in
theorem frozen_measurable (Q : Fine C h) :
    Measurable (frozenOutput Q a σ (divergence a σ b) f) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (H.div_bound.measurable.comp (measurable_id.prodMk measurable_const)).mul
      (a.M_continuous σ (Q.eta.cut i f)).measurable

theorem frozen_bound (hC : 0 ≤ C) (Q : Fine C h) {Y : ℝ} (hy : ‖f.val‖ ≤ Λ⁻¹ * Y) :
    extended (frozenOutput Q a σ (divergence a σ b) f) ≤
      ENNReal.ofReal (frozenCost A C * V * Y * (Λ*h.val^2)^(-(1/4:ℝ))) := by
  have ha := H.A_pos
  have hv := H.pos
  have hl := H.Λ_pos
  have hp := h.property.1
  refine (H.frozen_norm hC Q hf).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy
    (by positivity : 0 ≤ 4/h.val)) (by positivity)).trans_eq ?_
  rw [power hl,frozenCost]
  ring

theorem components_bound {v : Space → ℂ} (hv : ContDiff ℝ 1 v)
    (hd : MemLp (classicalGradient v) 2 volume) {Y : ℝ} (hy : ‖f.val‖ ≤ Λ⁻¹ * Y) :
    ‖∑ i, pair (a.T σ (H.flux_bound i) f) (fun x => fderiv ℝ v x (axis i))‖ ≤
      3 * A * V * Y * (Λ⁻¹ * lpNorm (classicalGradient v) 2 volume) := by
  have ha := H.A_pos
  have hp := H.pos
  have hl := H.Λ_pos
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, A * V * (Λ⁻¹ * Y) * lpNorm (classicalGradient v) 2 volume := by
      apply Finset.sum_le_sum
      intro i _
      have ht (x : Space) : ‖fderiv ℝ v x (axis i)‖ ≤ ‖classicalGradient v x‖ :=
        PiLp.norm_apply_le (classicalGradient v x) i
      have hm : MemLp (fun x => fderiv ℝ v x (axis i)) 2 volume :=
        hd.mono ((hv.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).aestronglyMeasurable (.of_forall ht)
      have hh := H.components i f hf
      rw [← ofReal_norm,← ENNReal.ofReal_mul (by positivity)] at hh
      refine (pairing_le (by positivity) (H.flux_regular i f).continuous.measurable hh hm).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left hy (by positivity)) ?_ lpNorm_nonneg
        (mul_nonneg (by positivity) ((norm_nonneg _).trans hy))
      rw [← toReal_eLpNorm hm.1,← toReal_eLpNorm hd.1]
      exact ENNReal.toReal_mono hd.2.ne (eLpNorm_mono ht)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring

theorem divided_bound (hC : 0 ≤ C) (Q : Fine C h)
    {v : Space → ℂ} (hv : ContDiff ℝ 1 v) (hk : HasCompactSupport v)
    (hy : ‖f.val‖ ≤ Λ⁻¹ * ‖(timesRadius f).val‖) :
    ‖pair (a.T σ H.div_bound f) v‖ ≤
      angularCost A C * V * ‖(timesRadius f).val‖ *
        (h.val * √(lpNorm v 2 volume) * √(lpNorm (classicalGradient v) 2 volume)) +
      frozenCost A C * V * ‖(timesRadius f).val‖ * (Λ*h.val^2)^(-(1/4:ℝ)) * lpNorm v 2 volume := by
  let G := frozenOutput Q a σ (divergence a σ b) f
  let R := a.T σ (remainder_bounded Q H.div_bound) f
  have hm : MemLp v 2 volume := hv.continuous.memLp_of_hasCompactSupport hk
  have hd := Sobolev.classicalGradient_memLp hv hk 2
  have hc := H.frozen_measurable (f := f) Q
  have hb := H.frozen_bound hf hC Q hy
  have hg : MemLp G 2 volume := ⟨hc.aestronglyMeasurable,hb.trans_lt ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun x => ⟪v x,G x⟫_ℂ) volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hm.toLp _) (hg.toLp _)).congr ?_
    filter_upwards [hm.coeFn_toLp,hg.coeFn_toLp] with x h₁ h₂
    rw [h₁,h₂]
  have he : pair R v = pair (a.T σ H.div_bound f) v - pair G v := by
    rw [pair,pair,pair,← integral_sub (compact_pair (H.div_continuous f) hv.continuous hk) hi]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    dsimp only
    rw [split Q a σ H.div_bound f,inner_add_right,add_sub_cancel_right]
  have ha := frozenCost_nonneg H.A_pos.le C
  have hp := H.pos
  have hl := H.Λ_pos
  have hw := h.property.1
  rw [← sub_add_cancel (pair (a.T σ H.div_bound f) v) (pair G v),← he]
  exact (norm_add_le ..).trans (add_le_add (H.angular_bound hv hm hd hC Q f)
    (pairing_le (by positivity) hc hb hm))

end Data
end Curvature.Initial.ShellIntegration
