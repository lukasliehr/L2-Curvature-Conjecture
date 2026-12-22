import Curvature.FIO.CubeAverage.Sections

/-!
# A uniform lower bound by averaging translated cubes

Lemma `fio:cubes`. The cost of the restriction in the Gram identity is
controlled by the first moment of its majorant. Both the identity and
the local lower bounds need only hold on bounded-frequency data.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.FIO.CubeAverage
open Initial.Bounds (D)
open CubeKernel (integrand)

variable {G : X → X → ℂ} {H : X → ℝ} {M : D → ℝ} {L : ℝ}
    (hG : Measurable (Function.uncurry G)) (hm : Measurable H) (hn : ∀ v, 0 ≤ H v)
    (hI : Integrable H) (hI' : Integrable (fun v => ‖v‖ * H v))
    (hb : ∀ ξ ζ, ‖G ξ ζ‖ ≤ H (ξ - ζ))

include hG hm hn hI hI' hb

theorem error (hL : 0 < L) (f : D) :
    |(∫ p : X × X, overlap L (p.1-p.2) * (integrand G f.val p).re) - correction G f| ≤
      √3 / L * (∫ v, ‖v‖ * H v) * ‖f.val‖ ^ 2 := by
  let g := fun p : X × X => (integrand G f.val p).re
  have hi : Integrable g := (CubeKernel.schur hG hm hn hI hb f.val).1.re
  have he : correction G f = ∫ p, g p :=
    (integral_re (CubeKernel.schur hG hm hn hI hb f.val).1).symm
  have hp : Measurable (fun p : X × X => overlap L (p.1-p.2)) := by
    apply Continuous.measurable
    unfold overlap
    fun_prop
  have hpi : Integrable (fun p : X × X => overlap L (p.1-p.2) * g p) := by
    refine hi.norm.mono' (hp.aestronglyMeasurable.mul hi.1) (.of_forall fun p => ?_)
    rw [norm_mul,Real.norm_of_nonneg (overlap_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (overlap_le hL _)
  obtain ⟨hw,hb'⟩ := CubeKernel.weighted hG hm hn hI' hb f.val
  change |(∫ p : X × X, overlap L (p.1-p.2) * g p) - correction G f| ≤ _
  rw [he,← integral_sub hpi hi,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hw.const_mul (√3 / L)) (.of_forall fun p => ?_)).trans ?_
  · rw [← sub_one_mul,Real.norm_eq_abs,abs_mul,← mul_assoc]
    exact mul_le_mul (deficit hL _) (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)

variable (hM : ∀ f, M f = ‖f.val‖ ^ 2 + (∫ p : X × X, integrand G f.val p).re)
    (hL : 0 < L)
include hM hL

theorem average (f : D) :
    Integrable (fun z => M (cut L z f)) ∧
    |(L ^ 3)⁻¹ * (∫ z, M (cut L z f)) - M f| ≤
      √3 / L * (∫ v, ‖v‖ * H v) * ‖f.val‖ ^ 2 := by
  obtain ⟨hi,he⟩ := input hL f
  obtain ⟨hi',he'⟩ := kernel hL hG (fun a => (CubeKernel.schur hG hm hn hI hb a.val).1) f
  have hh (z : X) : M (cut L z f) = ‖(cut L z f).val‖ ^ 2 + correction G (cut L z f) := hM _
  simp_rw [hh]
  refine ⟨hi.add hi',?_⟩
  rw [integral_add hi hi',he,he',← mul_add,inv_mul_cancel_left₀ (by positivity),hM,
    add_sub_add_left_eq_sub]
  exact error hG hm hn hI hI' hb hL f

theorem lower (hsmall : √3 / L * (∫ v, ‖v‖ * H v) ≤ 1 / 16) (f : D)
    (hlocal : ∀ z, 1 / 2 * ‖(cut L z f).val‖ ^ 2 ≤ M (cut L z f)) :
    7 / 16 * ‖f.val‖ ^ 2 ≤ M f := by
  obtain ⟨hi,he⟩ := input hL f
  obtain ⟨hmi,herr⟩ := average hG hm hn hI hI' hb hM hL f
  have hh := mul_le_mul_of_nonneg_left
    (integral_mono (hi.const_mul (1/2)) hmi hlocal)
    (by positivity : 0 ≤ (L ^ 3)⁻¹)
  rw [integral_const_mul,he,mul_left_comm (1/2:ℝ),inv_mul_cancel_left₀ (by positivity)] at hh
  linarith only [hh,(abs_le.mp herr).2,mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖f.val‖)]

end Curvature.FIO.CubeAverage
