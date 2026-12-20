import Curvature.Measure.Polar
import Curvature.Measure.Dilation
import Curvature.Sobolev.Fourier
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pulling back Lebesgue classes to the shell of a ball

Part 1, Lemma 4.31 (`st:fourier:ball-extension`). Translation by the
center is incorporated directly in polar coordinates. The estimate
holds for each real reflection slope between one and two, in every
positive dimension, and includes arbitrary subsets of null sets.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d : ℕ} {c : Domain d} {R j : ℝ}

def shell (c : Domain d) (R : ℝ) : Set (Domain d) :=
  {x | R < ‖x - c‖ ∧ ‖x - c‖ < 5*R/4}

def P (j : ℝ) (c : Domain d) (R : ℝ) (x : Domain d) : Domain d :=
  c + (R - j * (‖x-c‖-R)) • (‖x-c‖⁻¹ • (x-c))

def distortion (d : ℕ) (p : ℝ≥0∞) := (5/2:ℝ) ^ (((d : ℝ)-1) / p.toReal)

theorem shell_measurable (c : Domain d) (R : ℝ) : MeasurableSet (shell c R) := by
  have hc : Continuous (fun x ↦ ‖x-c‖) := by fun_prop
  exact (isOpen_lt continuous_const hc).measurableSet.inter
    (isOpen_lt hc continuous_const).measurableSet

theorem P_measurable (j : ℝ) (c : Domain d) (R : ℝ) : Measurable (P j c R) := by
  unfold P
  fun_prop

theorem radius_bounds (_hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2) {r : ℝ}
    (hr : R < r ∧ r < 5*R/4) :
    R/2 < R - j * (r-R) ∧ R - j * (r-R) < R ∧
      r ≤ (5/2:ℝ) * (R - j * (r-R)) := by
  have ha := mul_le_mul_of_nonneg_right hj' (sub_nonneg.mpr hr.1.le)
  have hb := mul_pos (zero_lt_one.trans_le hj) (sub_pos.mpr hr.1)
  exact ⟨by linarith [hr.2], by linarith, by linarith [hr.2]⟩

theorem P_mem (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2)
    {x : Domain d} (hx : x ∈ shell c R) : P j c R x ∈ ball c R := by
  have h := radius_bounds hR hj hj' hx
  have hr := hR.trans hx.1
  rw [P, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
    Real.norm_of_nonneg (by linarith [h.1] : 0 ≤ R - j * (‖x-c‖-R)),
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne', mul_one]
  exact h.2.1

variable [NeZero d]

theorem sphere_null (c : Domain d) (r : ℝ) : volume (Metric.sphere c r) = 0 :=
  Measure.addHaar_sphere _ _ _

local notation "S" => Metric.sphere (0 : Domain d) 1
local notation "σ" => Measure.toSphere (volume : Measure (Domain d))

theorem polar_center (c : Domain d) {f : Domain d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y) = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
      ∫⁻ w : S, f (c + r • (w : Domain d)) ∂σ := by
  have hp := (measurePreserving_add_left volume c).comp (measurePreserving_polar (Domain d))
  have hm := hf.comp hp.measurable
  rw [← hp.lintegral_comp hf]
  have h := lintegral_prod (μ := Measure.volumeIoiPow (Module.finrank ℝ (Domain d) - 1))
    (ν := σ) _ hm.aemeasurable
  refine h.trans ?_
  have hi := hm.lintegral_prod_right' (ν := σ)
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hi,
    ← lintegral_subtype_comap measurableSet_Ioi, finrank_euclideanSpace_fin]
  rfl

private theorem radial_substitution (R : ℝ) (hj : 1 ≤ j) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (F : ℝ → ℝ≥0∞) :
    (∫⁻ r : ℝ, C * F (R - j * (r-R))) ≤ C * ∫⁻ s, F s := by
  have hj₀ := zero_lt_one.trans_le hj
  let e := dilationEquiv (-(j*R)) hj₀
  have he := (dilation_preserving volume (-(j*R)) hj₀).lintegral_comp_emb
    e.measurableEmbedding (fun t ↦ F (R-t))
  rw [lintegral_smul_measure, lintegral_sub_left_eq_self F] at he
  have hs : (fun r : ℝ ↦ F (R - j * (r-R))) = (fun r ↦ F (R - e r)) := by
    funext r
    change F _ = F (R - (-(j*R) + j * r))
    ring_nf
  rw [lintegral_const_mul' _ _ hC, hs, he, Module.finrank_self, pow_one, smul_eq_mul]
  have hle : ENNReal.ofReal j⁻¹ ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hj)
  exact mul_le_mul_right ((mul_le_mul_left hle _).trans_eq (one_mul _)) C

theorem P_lintegral (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2)
    {J : Domain d → ℝ≥0∞} (hJ : Measurable J) :
    (∫⁻ x in shell c R, J (P j c R x)) ≤ ENNReal.ofReal ((5 / 2 : ℝ) ^ (d - 1)) *
      ∫⁻ y in ball c R, J y := by
  let U := ball c R
  let G := J ∘ P j c R
  let F := (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ ENNReal.ofReal (s ^ (d-1)) *
    ∫⁻ w : S, U.indicator J (c + s • (w : Domain d)) ∂σ)
  have hG : Measurable G := hJ.comp (P_measurable _ _ _)
  have he : (∫⁻ s, F s) = ∫⁻ y in U, J y := by
    rw [← lintegral_indicator (show MeasurableSet U from measurableSet_ball),
      polar_center c (hJ.indicator measurableSet_ball)]
    exact lintegral_indicator measurableSet_Ioi _
  let C := ENNReal.ofReal ((5 / 2 : ℝ) ^ (d - 1))
  change (∫⁻ x in shell c R, G x) ≤ C * ∫⁻ y in U, J y
  rw [← he, ← lintegral_indicator (shell_measurable _ _),
    polar_center c (hG.indicator (shell_measurable _ _))]
  refine le_trans ?_ (radial_substitution R hj C ENNReal.ofReal_ne_top F)
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := Ioi (0 : ℝ))) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  have hn (w : S) : ‖c + r • (w : Domain d) - c‖ = r := by
    rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere w, Real.norm_of_nonneg hr'.le, mul_one]
  by_cases ha : R < r ∧ r < 5*R/4
  · obtain ⟨hs, hs', hbound⟩ := radius_bounds hR hj hj' ha
    let s := R - j * (r-R)
    have hs₀ : 0 < s := (half_pos hR).trans hs
    have hc (w : S) :
        (shell c R).indicator G (c + r • (w : Domain d)) =
          U.indicator J (c + s • (w : Domain d)) := by
      have hw : c + r • (w : Domain d) ∈ shell c R := by
        simpa only [shell, mem_setOf, hn] using ha
      have hu : c + s • (w : Domain d) ∈ U := by
        rw [show U = ball c R from rfl, mem_ball, dist_eq_norm, add_sub_cancel_left,
          norm_smul, norm_eq_of_mem_sphere w, Real.norm_of_nonneg hs₀.le, mul_one]
        exact hs'
      rw [indicator_of_mem hw, indicator_of_mem hu]
      dsimp only [G, Function.comp_apply, P, s]
      rw [hn, add_sub_cancel_left, inv_smul_smul₀ hr'.ne']
    change _ ≤ C * (Ioi (0 : ℝ)).indicator _ s
    rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs₀)]
    simp_rw [hc]
    rw [← mul_assoc]
    apply mul_le_mul_left
    change _ ≤ ENNReal.ofReal _ * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr'.le hbound _)
  · have hzero (w : S) : (shell c R).indicator G (c + r • (w : Domain d)) = 0 :=
      indicator_of_notMem (by simpa only [shell, mem_setOf, hn] using ha) _
    simp only [hzero, lintegral_zero, mul_zero, zero_le]

theorem P_mono (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2) :
    Measure.map (P j c R) (volume.restrict (shell c R)) ≤
      ENNReal.ofReal ((5 / 2 : ℝ) ^ (d - 1)) • volume.restrict (ball c R) := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs)
    (P_measurable _ _ _), Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hs]
  exact P_lintegral hR hj hj' (measurable_one.indicator hs)

theorem P_quasiMeasurePreserving (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2) :
    Measure.QuasiMeasurePreserving (P j c R) (volume.restrict (shell c R))
      (volume.restrict (ball c R)) :=
  ⟨P_measurable _ _ _, Measure.absolutelyContinuous_of_le_smul (P_mono hR hj hj')⟩

theorem P_preimage_null (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2)
    {N : Set (Domain d)} (hN : (volume.restrict (ball c R)).completion N = 0) :
    (volume.restrict (shell c R)).completion (P j c R ⁻¹' N) = 0 :=
  (P_quasiMeasurePreserving hR hj hj').preimage_null hN

theorem P_pullback {E : Type*} [NormedAddCommGroup E]
    (hR : 0 < R) (hj : 1 ≤ j) (hj' : j ≤ 2) {f : Domain d → E} {p : ℝ≥0∞}
    (_hp : 1 ≤ p) (_hpt : p < ⊤) (hf : AEStronglyMeasurable f (volume.restrict (ball c R))) :
    AEStronglyMeasurable (f ∘ P j c R) (volume.restrict (shell c R)) ∧
    eLpNorm (f ∘ P j c R) p (volume.restrict (shell c R)) ≤
      ENNReal.ofReal (distortion d p) * eLpNorm f p (volume.restrict (ball c R)) := by
  have hP := P_quasiMeasurePreserving (c := c) hR hj hj'
  refine ⟨hf.comp_quasiMeasurePreserving hP, ?_⟩
  rw [← eLpNorm_map_measure (hf.mono_ac hP.absolutelyContinuous) hP.measurable.aemeasurable]
  refine (eLpNorm_mono_measure _ (P_mono hR hj hj')).trans ?_
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity), smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.toReal_div, ENNReal.toReal_one,
    ← Real.rpow_natCast_mul (by norm_num), Nat.cast_sub NeZero.one_le, Nat.cast_one,
    ← mul_div_assoc, mul_one, distortion]

end Curvature.Extension.Ball.Density
